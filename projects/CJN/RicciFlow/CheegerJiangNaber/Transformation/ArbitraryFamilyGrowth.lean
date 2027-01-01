/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.ComparableTransitions
import RicciFlow.CheegerJiangNaber.Transformation.DyadicFamilyComparison
import RicciFlow.Analysis.Series.DyadicPowerGrowth

/-! Polynomial transition growth at arbitrary valid radii in one normalized family. -/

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

/-- Polynomial transition growth at arbitrary valid radii. The exponent is
linear in the family's splitting tolerance, with an explicit dimensional
coefficient, and both products retain the correct coordinate-action order. -/
theorem PositiveNormalizedSplittingFamily.norm_transitions_le_power
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ρ ε s R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p ρ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρs : ρ ≤ s) (hsR : s ≤ R) (hR : R ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    let a := adjacentTransitionConstant (Module.finrank ℝ E) * ε
    ‖F.matrix s * (F.matrix R)⁻¹‖ ≤ (1 + a) * (R / s) ^ (a / Real.log 2) ∧
      ‖F.matrix R * (F.matrix s)⁻¹‖ ≤ (1 + a) * (R / s) ^ (a / Real.log 2) := by
  exact F.norm_transitions_le_power_of_center_buffer hg hκ hκ1 hRic h hkn hρs hsR hR
    (by norm_num : (0 : ℝ) ≤ 0)
    (by rw [riemannianEDistOf_self]; exact zero_le)
    (by linarith) hsmall

end CheegerJiangNaber
