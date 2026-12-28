"""SAM and ZSharp ascent steps, with the conventions of the Lean formalization."""

import numpy as np


def _rank_mask(size, qp):
    below = np.searchsorted(np.sort(size), size, side="left")
    return below >= np.ceil(qp * len(size) - 1e-9)


def zscore_mask(g, layers, qp, pooled=False):
    """Keep coordinates with at least ceil(qp * n) strictly smaller |deviation| per layer.

    With `pooled`, rank the absolute Z-scores of all layers together instead.
    """
    if pooled:
        z = np.empty(g.shape)
        for a, b in layers:
            z[a:b] = (g[a:b] - g[a:b].mean()) / (g[a:b].std() + 1e-12)
        return _rank_mask(np.abs(z), qp)
    mask = np.zeros(g.shape, dtype=bool)
    for a, b in layers:
        mask[a:b] = _rank_mask(np.abs(g[a:b] - g[a:b].mean()), qp)
    return mask


def unit(v):
    norm = np.linalg.norm(v)
    return v / norm if norm > 0 else v


def sam_direction(g):
    return unit(g)


def zsharp_direction(g, layers, qp, pooled=False):
    kept = g * zscore_mask(g, layers, qp, pooled)
    return unit(kept) if np.any(kept) else unit(g)
