/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Stochastic.Minibatch.AlmostSure
import LeanSharp.Stochastic.Minibatch.Contraction
import LeanSharp.Stochastic.Minibatch.Descent
import LeanSharp.Stochastic.Minibatch.Diminishing
import LeanSharp.Stochastic.Minibatch.FloorNecessity
import LeanSharp.Stochastic.Minibatch.InfiniteVariance
import LeanSharp.Stochastic.Minibatch.Integrability
import LeanSharp.Stochastic.Minibatch.OpposedSamples
import LeanSharp.Stochastic.Minibatch.Rate
import LeanSharp.Stochastic.Minibatch.Step
import LeanSharp.Stochastic.Minibatch.StronglyConvex

/-!
# Minibatch ZSharp Aggregator

This module exists to gather the stochastic theory of the paper's own update, in which
the filter acts on the ascent step only.
-/
