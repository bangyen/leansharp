"""SAM and ZSharp ascent steps, with the conventions of the Lean formalization."""

import numpy as np


def zscore_mask(g, layers, qp):
    """Keep coordinates with at least ceil(qp * n) strictly smaller |deviation| per layer."""
    mask = np.zeros(g.shape, dtype=bool)
    for a, b in layers:
        dev = np.abs(g[a:b] - g[a:b].mean())
        below = np.searchsorted(np.sort(dev), dev, side="left")
        mask[a:b] = below >= np.ceil(qp * (b - a) - 1e-9)
    return mask


def unit(v):
    norm = np.linalg.norm(v)
    return v / norm if norm > 0 else v


def sam_direction(g):
    return unit(g)


def zsharp_direction(g, layers, qp):
    kept = g * zscore_mask(g, layers, qp)
    return unit(kept) if np.any(kept) else unit(g)
