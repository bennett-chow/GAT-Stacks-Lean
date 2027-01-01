/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicScalarSobolev
import RicciFlow.Geometry.Exponential.SectionalMetricExtension

/-! # Normalized scalar Sobolev control from sectional pinching

The original sectional bound constructs the actual exponential metric and
sheet comparison. The volume measure is normalized by its own total mass;
the constant depends only on the Euclidean model, radius and exponent.
No injectivity radius or lower volume bound is assumed.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Curvature DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Sectional pinching and an actual diameter bound produce the normalized
scalar Sobolev estimate. All exponential-map and sheet witnesses are constructed.
The exponent condition implies dimension at least two. -/
theorem integral_norm_rpow_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hsmall : 10 * L ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    let μ₁ := (μ univ)⁻¹ • μ
    (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ₁) ^ ((p : ℝ)⁻¹) ≤
      modelSobolevEnergyConstant E L p *
        ((∫ y, ‖f y‖ ^ 2 ∂μ₁) + ∫ y, normGradSqFun g f y ∂μ₁) := by
  classical
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  by_cases hM : Nonempty M
  · let o : M := hM.some
    let R := sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K / 2
    obtain ⟨G, _, hm, hc, _, _⟩ :=
      exists_complete_intrinsic_frame_metric_of_sectional_bound g hEnorm hK hsec o
    have hloc := (intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec o).2
    have hR : 0 < R := by dsimp [R]; linarith
    have hsR : 5 * L ≤ R := by dsimp [R]; linarith
    have hnorm (x : E) (hx : x ∈ Metric.ball (0 : E) R) : ‖x‖ ≤ R :=
      le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    apply integral_norm_rpow_le_of_intrinsicFrame_control g hEnorm G o hL hsR hdiam
      (fun x => hloc ⟨x, ?_⟩) (fun x hx => hm x (hnorm x hx))
      (fun x hx => hc x (hnorm x hx)) hp hf
    have hx := hnorm x x.property
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [R] at hx hR
    linarith
  · let : IsEmpty M := not_nonempty_iff.mp hM
    have hμ : riemannianVolumeMeasure I M g = 0 := Subsingleton.elim _ _
    simp only [hμ, smul_zero, integral_zero_measure, zero_add, mul_zero,
      Real.zero_rpow (inv_ne_zero hp.coe.symm.ne_zero), le_refl]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
