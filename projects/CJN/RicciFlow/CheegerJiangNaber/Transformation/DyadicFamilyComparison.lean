/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CenteredFamilyGrowth

/-! Correctly ordered dyadic growth within one normalized splitting family. -/

noncomputable section
open Manifold Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Correctly ordered dyadic growth for one actual normalized family. Every
intermediate scale is proved to lie in the family's domain. -/
theorem PositiveNormalizedSplittingFamily.norm_dyadic_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hkn : k ≤ Module.finrank ℝ E) (N : ℕ) (hR : R ≤ 1)
    (hr : r ≤ R / 2 ^ N)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    ‖F.matrix (R / 2 ^ N) * (F.matrix R)⁻¹ - 1‖ ≤
      (1 + adjacentTransitionConstant (Module.finrank ℝ E) * ε) ^ N - 1 ∧
    ‖F.matrix R * (F.matrix (R / 2 ^ N))⁻¹ - 1‖ ≤
      (1 + adjacentTransitionConstant (Module.finrank ℝ E) * ε) ^ N - 1 := by
  exact F.norm_dyadic_transitions_of_center_buffer hg hκ hκ1 hRic h hkn N hR hr
    (by norm_num : (0 : ℝ) ≤ 0)
    (by rw [riemannianEDistOf_self]; exact zero_le)
    (by linarith) hsmall

end CheegerJiangNaber
