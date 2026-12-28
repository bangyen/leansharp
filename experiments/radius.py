"""Does filtering or step length change test accuracy?

The digits network is trained on 200 images and tested on the other 1597. SAM and ZSharp
are compared at the same total step length: rho, sqrt(3) * rho and 7.5 * rho. The second is
about what per-layer scaling gives on this network with 3 weight tensors, the third what it
gives on ResNet-56. The `per layer` methods scale the step of each weight tensor to rho, as
the paper's code does for ZSharp. The comparisons were fixed before the first full run.

Usage: python radius.py [seeds]
"""

import sys
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from digits import DIM, LAYERS, SLICES, forward, gradient
from scipy.stats import t as student
from scipy.stats import ttest_rel
from sklearn.datasets import load_digits
from zsharp import sam_direction, unit, zscore_mask, zsharp_direction

RHO, LR, STEPS, BATCH, TRAIN = 0.05, 0.1, 2000, 32, 200
LENGTHS = {"1x": 1.0, "1.7x": np.sqrt(3), "7.5x": 7.5}
METHODS = (["SGD"] + [f"{m} {x}" for x in LENGTHS for m in ("SAM", "ZSharp")] +
           ["SAM per layer", "ZSharp per layer"])
COMPARISONS = ([("filtering at equal length", f"ZSharp {x}", f"SAM {x}") for x in LENGTHS] +
               [("filtering, per-layer scaling", "ZSharp per layer", "SAM per layer"),
                ("longer step", "SAM 1.7x", "SAM 1x"), ("longer step", "SAM 7.5x", "SAM 1x"),
                ("paper's code", "ZSharp per layer", "SAM 1x"), ("SAM at all", "SAM 1x", "SGD")])


def ascent(g, method):
    if method == "SGD":
        return 0.0
    name, scale = method.split(" ", 1)
    if scale != "per layer":
        step = sam_direction(g) if name == "SAM" else zsharp_direction(g, LAYERS, 0.95)
        return RHO * LENGTHS[scale] * step
    step = RHO * unit(g)
    kept = g * zscore_mask(g, LAYERS, 0.95) if name == "ZSharp" else g
    for (a, b), _, _, _ in SLICES:
        if np.any(kept[a:b]):
            step[a:b] = RHO * unit(kept[a:b])
    return step


def run(job):
    seed, method = job
    rng = np.random.default_rng(seed)
    data = load_digits()
    order = rng.permutation(len(data.target))
    x, y = data.data[order] / 16.0, data.target[order]
    x, y, x_test, y_test = x[:TRAIN], y[:TRAIN], x[TRAIN:], y[TRAIN:]
    p = np.zeros(DIM)
    for w, _, n_in, _ in SLICES:
        p[w[0]:w[1]] = rng.standard_normal(w[1] - w[0]) * np.sqrt(2 / n_in)
    for _ in range(STEPS):
        idx = rng.choice(TRAIN, BATCH, replace=False)
        g, _ = gradient(p, x[idx], y[idx])
        if method != "SGD":
            g, _ = gradient(p + ascent(g, method), x[idx], y[idx])
        p = p - LR * g
    return (100 * np.mean(forward(p, x_test)[-1].argmax(1) == y_test), gradient(p, x, y)[1])


if __name__ == "__main__":
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    start = time.time()
    jobs = [(seed, m) for m in METHODS for seed in range(seeds)]
    with ProcessPoolExecutor(6) as pool:
        out = np.array(list(pool.map(run, jobs))).reshape(len(METHODS), seeds, 2)
    acc = dict(zip(METHODS, out[:, :, 0]))
    print(f"{seeds} seeds, {time.time() - start:.0f} s\n\nmethod             test accuracy (sd)   "
          "train loss")
    for m, o in zip(METHODS, out):
        print(f"{m:18s} {o[:, 0].mean():6.2f} ({o[:, 0].std(ddof=1):.2f})      {o[:, 1].mean():.4f}")
    p_raw = np.array([ttest_rel(acc[a], acc[b]).pvalue for _, a, b in COMPARISONS])
    order = np.argsort(p_raw)
    steps = np.minimum(1, p_raw[order] * np.arange(len(order), 0, -1))
    p_holm = np.empty(len(order))
    p_holm[order] = np.maximum.accumulate(steps)
    print("\nPaired differences in points, with uncorrected 95% intervals and Holm-adjusted p")
    for (label, a, b), p_adj in zip(COMPARISONS, p_holm):
        d = acc[a] - acc[b]
        half = student.ppf(0.975, seeds - 1) * d.std(ddof=1) / np.sqrt(seeds)
        print(f"{label:29s} {a:17s} - {b:14s} {d.mean():+.2f} [{d.mean() - half:+.2f}, "
              f"{d.mean() + half:+.2f}]  higher in {np.sum(d > 0)}/{seeds}  p {p_adj:.2g}")
