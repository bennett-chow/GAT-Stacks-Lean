/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.GradientDistanceDerivative
import RicciFlow.Geometry.Flow.DistanceAbsoluteContinuity
import RicciFlow.Analysis.Estimates.AbsoluteContinuity

/-! Actual gradient-flow distance distortion is bounded by time-integrated
minimizing-segment Hessian mass, including cut points and coincident trajectories. -/

noncomputable section
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open Bundle Manifold Set Filter _root_.MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual distance distortion under a compact local gradient flow is
bounded by the time integral of canonical minimizing-segment Hessian mass.
Absolute continuity and a.e. distance differentiability follow from the
field speed bound, including trajectories that meet or cross cut loci. -/
theorem enorm_dist_compactFlow_sub_le_hessian_segments
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hgrad : ∀ x ∈ U, X x = gradFun g f x) (x y : M)
    {a b : ℝ} (hab : a ≤ b)
    (hpath :
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      ∀ t ∈ Icc a b, MapsTo (minJoin g hEnorm
        (curveAt (fun z => X z) hc x t) (curveAt (fun z => X z) hc y t)) (Icc (0 : ℝ) 1) U) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    let Φ := fun t z => curveAt (fun w => X w) hc z t
    ‖dist (Φ b x) (Φ b y) - dist (Φ a x) (Φ a y)‖ₑ ≤
      ∫⁻ t in Icc a b, riemannianEDist I (Φ t x) (Φ t y) *
        ∫⁻ s in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm (Φ t x) (Φ t y) s) 2
            (hessTensorAt g f (minJoin g hEnorm (Φ t x) (Φ t y) s)))) := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun w => X w) hc z t
  let D := fun t => dist (Φ t x) (Φ t y)
  have hAC := absolutelyContinuousOnInterval_dist_curveAt g hEnorm X hc hL hbound x y a b
  apply RicciFlow.Analysis.Estimates.enorm_sub_le_lintegral_of_absolutelyContinuousOnInterval
    hAC hab
  filter_upwards [ae_restrict_of_ae hAC.ae_differentiableAt,
    self_mem_ae_restrict measurableSet_Icc] with t hDt ht
  have hDt' : DifferentiableAt ℝ D t := hDt (by simpa only [uIcc_of_le hab] using ht)
  have hxU : Φ t x ∈ U := by
    simpa only [minJoin_zero] using hpath t ht (left_mem_Icc.mpr zero_le_one)
  have hyU : Φ t y ∈ U := by
    simpa only [minJoin_one] using hpath t ht (right_mem_Icc.mpr zero_le_one)
  have hvel (z : M) (hz : Φ t z ∈ U) :
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s z) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (Φ t z))) := by
    have hh := curveAt_integralCurve (fun w => X w) hc z t
    change HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s z) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t z))) at hh
    rwa [hgrad _ hz] at hh
  have hb := Operator.abs_deriv_distance_comp_gradient_le_minJoin_hessian g hEnorm hU hf
    (Φ t x) (Φ t y) (hpath t ht) (fun s => Φ s x) (fun s => Φ s y) t rfl rfl
    (hvel x hxU) (hvel y hyU) hDt'
  let Ht := fun s => Real.sqrt
    (normSq0S g (minJoin g hEnorm (Φ t x) (Φ t y) s) 2
      (hessTensorAt g f (minJoin g hEnorm (Φ t x) (Φ t y) s)))
  have hHt : ContinuousOn Ht (Icc (0 : ℝ) 1) := by
    intro s hs
    exact (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hpath t ht hs)).comp
        (minJoin_cont g hEnorm (Φ t x) (Φ t y)).continuousAt)).continuousWithinAt
  have he := ENNReal.ofReal_le_ofReal hb
  change ENNReal.ofReal |deriv D t| ≤
    ENNReal.ofReal (dist (Φ t x) (Φ t y) * ∫ s in Icc (0 : ℝ) 1, Ht s) at he
  rw [ENNReal.ofReal_mul dist_nonneg, ofReal_integral_eq_lintegral_ofReal hHt.integrableOn_Icc
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)] at he
  change ‖deriv D t‖ₑ ≤ _
  rw [← ofReal_norm, Real.norm_eq_abs, ← IsRiemannianManifold.out (I := I), edist_dist]
  exact he
end RicciFlow.Geometry
