"""Check the predictions of WRITEUP.md on problems where the answer is known."""

import numpy as np
from zsharp import sam_direction, zsharp_direction

rng = np.random.default_rng(0)

print("A. Two spikes in +-1 noise: share of the best gain, mean of 50 draws")
print("      n     SAM  ZSharp   theorem: SAM <=, ZSharp >= 0.6")
for n in [10, 100, 1000, 10000, 100000]:
    s = np.zeros(n + 2)
    s[:2] = 5, -5
    best, layer, qp = np.linalg.norm(s), [(0, n + 2)], n / (n + 2)
    out = []
    for _ in range(50):
        g = s + rng.choice([-1.0, 1.0], n + 2)
        out.append((s @ sam_direction(g) / best, s @ zsharp_direction(g, layer, qp) / best))
    sam, zs = np.mean(out, axis=0)
    print(f"{n:7d}  {sam:6.3f}  {zs:6.3f}   {125 / (2 * np.sqrt(n)) / best:.3f}")

print("\nB. Gaussian noise, d = 10000, Qp = 0.95: share of the best gain, mean of 20 draws")
print("   Every signal entry is `snr` noise standard deviations; `density` is the share of")
print("   coordinates with signal.")
print("density    snr     SAM  ZSharp")
d = 10000
for density in [0.01, 0.05, 0.2, 1.0]:
    for snr in [1, 3, 10]:
        out = []
        for _ in range(20):
            s = np.zeros(d)
            k = int(density * d)
            s[rng.permutation(d)[:k]] = snr * rng.choice([-1.0, 1.0], k)
            g = s + rng.standard_normal(d)
            best = np.linalg.norm(s)
            out.append((s @ sam_direction(g) / best,
                        s @ zsharp_direction(g, [(0, d)], 0.95) / best))
        sam, zs = np.mean(out, axis=0)
        print(f"{density:7.2f} {snr:6d}  {sam:6.3f}  {zs:6.3f}")

print("\nC. Two quadratic samples, eta_t = 1/(t+10), 2000 independent runs from the optimum")
print("   Root mean squared distance to the optimum")
direction = np.array([1.0, -1.0, 0.0])


def run(radius, full_batch=False, steps=100000, runs=2000):
    """Iterates stay on multiples of `direction`, so only the coordinate is tracked."""
    gen, c, out = np.random.default_rng(1), np.zeros(runs), {}
    if full_batch:
        c = np.ones(1)
    for t in range(steps):
        r = radius(t) / np.sqrt(2)
        if full_batch:
            grad = 2 * (c + r * np.sign(c))
        else:
            first = gen.random(runs) < 0.5
            g = np.where(first, c - 1, 3 * c + 1)
            moved = c + r * np.sign(g)
            grad = np.where(first, moved - 1, 3 * moved + 1)
        c = c - grad / (t + 10)
        if t + 1 in (100, 1000, 10000, 100000):
            out[t + 1] = np.sqrt(np.mean(2 * c**2))
    return out


# The scalar recursion relies on the filter keeping multiples of `direction` unchanged.
for a in (-0.3, 2.0):
    line = a * direction
    assert np.allclose(zsharp_direction(line, [(0, 3)], 1 / 3), line / np.linalg.norm(line))

print(f"{'':34s}" + "".join(f"{t:>10d}" for t in (100, 1000, 10000, 100000)))
for name, radius, full in [
    ("minibatch, rho = 0", lambda t: 0.0, False),
    ("minibatch, rho = 0.1", lambda t: 0.1, False),
    ("minibatch, rho = 0.2", lambda t: 0.2, False),
    ("minibatch, rho_t = 0.2/sqrt(t+1)", lambda t: 0.2 / np.sqrt(t + 1), False),
    ("full batch, rho = 0.2", lambda t: 0.2, True),
]:
    out = run(radius, full)
    print(f"{name:34s}" + "".join(f"{v:10.4f}" for v in out.values()))
print("Predicted limit for a fixed radius: rho / 2")
