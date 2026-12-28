"""Do minibatch gradients of a trained network favour filtering?

A 64-128-128-10 ReLU network is trained on scikit-learn's digits with cross-entropy. At
several checkpoints the training-set gradient plays the true gradient `s`. For minibatch
gradients `g` we report the share of the best first-order gain, `<s, e> / (rho * |s|)`, of
the SAM step and of the ZSharp step.

Usage: python digits.py [seeds] [pooled]. With `pooled` the cutoff ranks all layers together.
"""

import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from sklearn.datasets import load_digits
from zsharp import sam_direction, unit, zscore_mask, zsharp_direction

SIZES = [(64, 128), (128, 128), (128, 10)]
LAYERS, SLICES, offset = [], [], 0
for n_in, n_out in SIZES:
    w, b = (offset, offset + n_in * n_out), (offset + n_in * n_out, offset + (n_in + 1) * n_out)
    LAYERS += [w, b]
    SLICES.append((w, b, n_in, n_out))
    offset = b[1]
DIM = offset
CHECKPOINTS = [0, 50, 200, 1000, 3000]
PERCENTILES = [0.5, 0.8, 0.9, 0.95, 0.99]
BATCHES = [8, 32, 128]


def forward(p, x):
    acts = [x]
    for i, (w, b, n_in, n_out) in enumerate(SLICES):
        z = acts[-1] @ p[w[0]:w[1]].reshape(n_in, n_out) + p[b[0]:b[1]]
        acts.append(np.maximum(z, 0) if i < 2 else z)
    return acts


def gradient(p, x, y):
    acts, g = forward(p, x), np.empty(DIM)
    z = acts[-1] - acts[-1].max(1, keepdims=True)
    q = np.exp(z)
    q /= q.sum(1, keepdims=True)
    loss = -np.mean(np.log(q[np.arange(len(y)), y] + 1e-300))
    q[np.arange(len(y)), y] -= 1
    delta = q / len(y)
    for i in (2, 1, 0):
        w, b, n_in, n_out = SLICES[i]
        g[w[0]:w[1]] = (acts[i].T @ delta).ravel()
        g[b[0]:b[1]] = delta.sum(0)
        if i:
            delta = (delta @ p[w[0]:w[1]].reshape(n_in, n_out).T) * (acts[i] > 0)
    return g, loss


def run(job):
    seed, method, pooled = job
    rng = np.random.default_rng(seed)
    data = load_digits()
    order = rng.permutation(len(data.target))
    x, y = data.data[order] / 16.0, data.target[order]
    x, y, x_test, y_test = x[:1437], y[:1437], x[1437:], y[1437:]
    p = np.zeros(DIM)
    for w, _, n_in, _ in SLICES:
        p[w[0]:w[1]] = rng.standard_normal(w[1] - w[0]) * np.sqrt(2 / n_in)
    rows = []
    for t in range(CHECKPOINTS[-1] + 1):
        if t in CHECKPOINTS:
            s, loss = gradient(p, x, y)
            best = np.linalg.norm(s)
            top = np.sort(s**2)[::-1]
            acc = np.mean(forward(p, x_test)[-1].argmax(1) == y_test)
            row = {"loss": loss, "acc": acc, "top5": top[: DIM // 20].sum() / top.sum(),
                   "kept5": np.sum(s[zscore_mask(s, LAYERS, 0.95, pooled)] ** 2) / top.sum()}
            for size in BATCHES:
                gains = []
                for _ in range(100):
                    idx = rng.choice(len(y), size, replace=False)
                    g, _ = gradient(p, x[idx], y[idx])
                    line = [s @ sam_direction(g)]
                    line += [s @ zsharp_direction(g, LAYERS, q, pooled) for q in PERCENTILES]
                    # Control: keep a random 5% of the coordinates.
                    line.append(s @ unit(g * (rng.random(DIM) < 0.05)))
                    gains.append(np.array(line) / best)
                row[size] = np.mean(gains, axis=0)
            rows.append(row)
        idx = rng.choice(len(y), 32, replace=False)
        g, _ = gradient(p, x[idx], y[idx])
        if method == "ZSharp":
            g, _ = gradient(p + 0.05 * zsharp_direction(g, LAYERS, 0.95, pooled), x[idx], y[idx])
        elif method == "SAM":
            g, _ = gradient(p + 0.05 * sam_direction(g), x[idx], y[idx])
        p = p - 0.1 * g
    return rows


def check_gradient():
    rng = np.random.default_rng(0)
    p, x, y = rng.standard_normal(DIM) * 0.1, rng.random((16, 64)), rng.integers(0, 10, 16)
    g, _ = gradient(p, x, y)
    v = rng.standard_normal(DIM)
    numeric = (gradient(p + 1e-6 * v, x, y)[1] - gradient(p - 1e-6 * v, x, y)[1]) / 2e-6
    assert abs(numeric - g @ v) < 1e-5 * max(1, abs(g @ v)), (numeric, g @ v)


if __name__ == "__main__":
    check_gradient()
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    pooled = "pooled" in sys.argv
    methods = ["SGD", "SAM", "ZSharp"]
    jobs = [(seed, m, pooled) for m in methods for seed in range(seeds)]
    with ProcessPoolExecutor(5) as pool:
        results = dict(zip(jobs, pool.map(run, jobs)))
    print(f"{DIM} parameters, {seeds} seeds, 100 minibatches per checkpoint")
    for m in methods:
        print(f"\nTrained with {m}. Share of the best gain, mean over seeds (sd of ZSharp 0.95 "
              "minus SAM)")
        print(" step   loss    acc  top5%  kept |batch    SAM " +
              " ".join(f"Q={q:<4}" for q in PERCENTILES) + "  rand5%   diff (sd)")
        for i, step in enumerate(CHECKPOINTS):
            rows = [results[seed, m, pooled][i] for seed in range(seeds)]
            head = [np.mean([r[k] for r in rows]) for k in ("loss", "acc", "top5", "kept5")]
            for size in BATCHES:
                vals = np.array([r[size] for r in rows])
                diff = vals[:, 4] - vals[:, 0]
                mean = vals.mean(0)
                print(f"{step:5d} {head[0]:6.3f} {head[1]:6.3f} {head[2]:6.3f} {head[3]:5.3f} |"
                      f"{size:5d} {mean[0]:6.3f} " + " ".join(f"{v:6.3f}" for v in mean[1:6]) +
                      f"  {mean[6]:6.3f}  {diff.mean():+.3f} ({diff.std(ddof=1):.3f})")
