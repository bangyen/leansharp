"""Why does filtering lose on digits? Replace the minibatch noise and see what changes.

At checkpoints of an SGD run, compare the real minibatch gradient `s + noise` with two
controls. `shuffled` permutes the noise entries inside each layer, which breaks their
alignment with the signal but keeps their sizes. `Gaussian` has the same expected energy in
each layer but no outliers.
"""

from concurrent.futures import ProcessPoolExecutor

import numpy as np
from digits import DIM, LAYERS, SLICES, gradient
from sklearn.datasets import load_digits
from zsharp import sam_direction, zsharp_direction

STEPS, BATCHES = [200, 1000], [8, 32, 128]


def run(seed):
    rng = np.random.default_rng(seed)
    data = load_digits()
    order = rng.permutation(len(data.target))[:1437]
    x, y = data.data[order] / 16.0, data.target[order]
    p = np.zeros(DIM)
    for w, _, n_in, _ in SLICES:
        p[w[0]:w[1]] = rng.standard_normal(w[1] - w[0]) * np.sqrt(2 / n_in)
    out = []
    for t in range(STEPS[-1] + 1):
        if t in STEPS:
            s, _ = gradient(p, x, y)
            best, top = np.linalg.norm(s), np.argsort(s**2)[-(DIM // 20):]
            for size in BATCHES:
                vals = []
                for _ in range(60):
                    idx = rng.choice(len(y), size, replace=False)
                    noise = gradient(p, x[idx], y[idx])[0] - s
                    mixed, gauss = noise.copy(), rng.standard_normal(DIM)
                    for a, b in LAYERS:
                        mixed[a:b] = rng.permutation(mixed[a:b])
                        gauss[a:b] *= np.sqrt(np.mean(noise[a:b] ** 2))
                    vals.append([np.sort(noise**2)[-(DIM // 20):].sum() / np.sum(noise**2),
                                 np.sum(noise[top] ** 2) / np.sum(noise**2)] +
                                [s @ f(s + n) / best for n in (noise, mixed, gauss) for f in (
                                    sam_direction, lambda g: zsharp_direction(g, LAYERS, 0.95))])
                out.append(np.mean(vals, axis=0))
        idx = rng.choice(len(y), 32, replace=False)
        p = p - 0.1 * gradient(p, x[idx], y[idx])[0]
    return out


if __name__ == "__main__":
    with ProcessPoolExecutor(5) as pool:
        res = np.array(list(pool.map(run, range(5))))
    print("top5%: noise energy in its own largest 5% of coordinates (Gaussian: about 0.28 if")
    print("all layers had equal variance). on signal: noise energy in the signal's top 5%.")
    print("Then share of the best gain, SAM / ZSharp, and seeds where ZSharp wins.")
    print(" step batch  top5%  on signal |  real noise        | shuffled          | Gaussian")
    for i, (t, b) in enumerate((t, b) for t in STEPS for b in BATCHES):
        v, m = res[:, i], res[:, i].mean(0)
        cells = [f"{m[k]:.3f} / {m[k + 1]:.3f} ({np.sum(v[:, k + 1] > v[:, k])}/5)"
                 for k in (2, 4, 6)]
        print(f"{t:5d} {b:5d} {m[0]:6.3f} {m[1]:10.3f} | " + " | ".join(cells))
