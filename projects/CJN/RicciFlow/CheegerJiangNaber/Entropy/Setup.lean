/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Definitions

/-! A shared choice of actual kernel and cutoff for several sharp estimates.
This structure carries analytic data only; it assumes no entropy estimate,
Poisson solution or sharp splitting conclusion. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Shared analytic data at a scale, with the cutoff derivative constant and
the entropy correction constant kept separate. Existence remains a theorem. -/
structure LocalEntropySetup (g : SmoothRiemannianMetric I M) (p : M)
    (δ Ccut : ℝ) where
  kernel : PositiveHeatKernel g
  cutoff : EntropyCutoff g p δ Ccut

/-- The localized entropy associated to the chosen kernel and cutoff. -/
def LocalEntropySetup.entropy {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (Cerror : ℝ) (t : ℝ) (x : M) : ℝ :=
  localPointedEntropy g n A.kernel.density A.cutoff.value δ Cerror t x

end CheegerJiangNaber
