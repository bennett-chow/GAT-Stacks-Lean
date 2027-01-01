/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Setup
import RicciFlow.CheegerJiangNaber.Entropy.Pinching
import RicciFlow.CheegerJiangNaber.SmoothConfigurations

/-! The entropy-pinching infimum for the actual intrinsic Riemannian metric. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The observation radius remains a parameter until the omission in
Definition 4.23 is reconciled. The empty family has value infinity. -/
def LocalEntropySetup.pinching {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (Cerror : ℝ)
    (k : ℕ) (α r R : ℝ) (x : M) : ℝ≥0∞ :=
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  letI : MetricSpace M := .ofT0PseudoMetricSpace M
  independentEntropyPinching (A.entropy n Cerror) k α r R x

end CheegerJiangNaber
