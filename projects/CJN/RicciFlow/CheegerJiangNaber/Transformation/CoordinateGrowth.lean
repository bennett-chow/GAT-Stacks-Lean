/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CoordinateAction
import RicciFlow.CheegerJiangNaber.Transformation.ArbitraryFamilyGrowth

/-! Polynomial growth of the actual normalized coordinate differential. -/

noncomputable section
open Manifold Matrix Bundle WithLp
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Polynomial growth of the actual smaller-scale normalized coordinates on
any larger valid ball, obtained from the correctly ordered transition matrix
and the full joint differential bound on that larger ball. -/
theorem PositiveNormalizedSplittingFamily.differential_le_power
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ρ ε s R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p ρ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρs : ρ ≤ s) (hsR : s ≤ R) (hR : R ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2)
    (x : M) (hx : x ∈ riemannianBallOf g p R) (w : TangentSpace I x) :
    let a := adjacentTransitionConstant (Module.finrank ℝ E) * ε
    ‖toLp 2 (fun b => mvfderiv I (transformCoordinates (F.matrix s) u b) x w)‖ ≤
      (k : ℝ) * ((1 + a) * (R / s) ^ (a / Real.log 2)) *
        (1 + ε) * Real.sqrt (g.inner x w w) := by
  dsimp only
  have hε : 0 < ε := F.tolerance_pos
  have hρR := hρs.trans hsR
  have hn := (F.splitting R hρR hR).differential_transform_le
    (F.matrix s * (F.matrix R)⁻¹) x hx w
  rw [transformCoordinates_transition _ _ _ (F.det_pos hρR hR).ne'] at hn
  have hm := (F.norm_transitions_le_power hg hκ hκ1 hRic h hkn hρs hsR hR hsmall).1
  apply hn.trans
  gcongr

end CheegerJiangNaber
