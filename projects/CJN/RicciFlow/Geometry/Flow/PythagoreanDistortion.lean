/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.DistanceDistortion
import RicciFlow.Geometry.Metric.MixedDistanceDerivative

/-! Integration of the actual mixed-endpoint derivative estimate along
a compact local gradient flow. Both time directions are controlled by
one occupation integral of Hessian and coordinate-motion errors. -/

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
/-- The actual mixed-endpoint Pythagorean defect of a gradient flow is
controlled over the full time interval by its minimizing-segment Hessian
cost and the original potential's coordinate-translation defect. -/
theorem enorm_gradientFlow_pythagorean_defect_le
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hgrad : ∀ x ∈ U, X x = gradFun g f x) (x y : M)
    {a b : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hpath :
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      ∀ t ∈ Icc a b, MapsTo (minJoin g hEnorm
        (curveAt (fun z => X z) hc x t) y) (Icc (0 : ℝ) 1) U) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    let Φ := fun t z => curveAt (fun w => X w) hc z t
    ∀ t ∈ Icc a b,
      ‖dist (Φ t x) y ^ 2 / 2 - dist x y ^ 2 / 2 - t * (f x - f y) - t ^ 2 / 2‖ₑ ≤
        ∫⁻ s in Icc a b, (riemannianEDist I (Φ s x) y) ^ 2 *
          (∫⁻ v in Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm (Φ s x) y v) 2
              (hessTensorAt g f (minJoin g hEnorm (Φ s x) y v))))) +
          ‖f (Φ s x) - f x - s‖ₑ := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun w => X w) hc z t
  let D := fun t => dist (Φ t x) y
  let Q := fun t => D t ^ 2 / 2 - t * (f x - f y) - t ^ 2 / 2
  let K := fun s => (riemannianEDist I (Φ s x) y) ^ 2 *
    (∫⁻ v in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm (Φ s x) y v) 2
        (hessTensorAt g f (minJoin g hEnorm (Φ s x) y v))))) +
      ‖f (Φ s x) - f x - s‖ₑ
  have hDAC (s t : ℝ) : AbsolutelyContinuousOnInterval D s t :=
    (LipschitzWith.dist.comp
      ((lipschitzWith_curveAt g hEnorm X hc hL hbound x).prodMk (LipschitzWith.const y)))
      |>.lipschitzOnWith.absolutelyContinuousOnInterval
  have hQAC (s t : ℝ) : AbsolutelyContinuousOnInterval Q s t := by
    have hid : AbsolutelyContinuousOnInterval (fun τ : ℝ => τ) s t :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hh := (((hDAC s t).mul (hDAC s t)).const_mul (1 / 2)).sub
      (hid.const_mul (f x - f y)) |>.sub ((hid.mul hid).const_mul (1 / 2))
    convert hh using 1
    funext τ
    dsimp only [Q, Pi.sub_apply, Pi.mul_apply]
    ring
  have hp_st {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      ‖Q t - Q s‖ₑ ≤ ∫⁻ τ in Icc a b, K τ := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    apply le_trans ?_ (lintegral_mono_set hsub)
    apply RicciFlow.Analysis.Estimates.enorm_sub_le_lintegral_of_absolutelyContinuousOnInterval
      (hQAC s t) hst
    filter_upwards [ae_restrict_of_ae (hDAC s t).ae_differentiableAt,
      self_mem_ae_restrict measurableSet_Icc] with τ hDτ hτ
    have hDτ' : DifferentiableAt ℝ D τ := hDτ (by simpa only [uIcc_of_le hst] using hτ)
    have hτI := hsub hτ
    have hxU : Φ τ x ∈ U := by
      simpa only [minJoin_zero] using hpath τ hτI (left_mem_Icc.mpr zero_le_one)
    have hvel : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (Φ τ x))) := by
      have hh := curveAt_integralCurve (fun w => X w) hc x τ
      change HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ τ x))) at hh
      rwa [hgrad _ hxU] at hh
    have hb := Operator.abs_deriv_half_sq_distance_gradient_sub_potential_le_minJoin_hessian
      g hEnorm hU hf (Φ τ x) y (hpath τ hτI) (fun s => Φ s x) τ rfl hvel hDτ'
    let Hτ := fun v => Real.sqrt
      (normSq0S g (minJoin g hEnorm (Φ τ x) y v) 2
        (hessTensorAt g f (minJoin g hEnorm (Φ τ x) y v)))
    have hHτ : ContinuousOn Hτ (Icc (0 : ℝ) 1) := by
      intro v hv
      exact (Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hpath τ hτI hv)).comp
          (minJoin_cont g hEnorm (Φ τ x) y).continuousAt)).continuousWithinAt
    have he := ENNReal.ofReal_le_ofReal hb
    change ENNReal.ofReal |deriv (fun s => D s ^ 2 / 2) τ - (f (Φ τ x) - f y)| ≤
      ENNReal.ofReal (D τ ^ 2 * ∫ v in Icc (0 : ℝ) 1, Hτ v) at he
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow dist_nonneg,
      ofReal_integral_eq_lintegral_ofReal hHτ.integrableOn_Icc
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _)] at he
    have he' : ‖deriv (fun s => D s ^ 2 / 2) τ - (f (Φ τ x) - f y)‖ₑ ≤
        (riemannianEDist I (Φ τ x) y) ^ 2 *
          ∫⁻ v in Icc (0 : ℝ) 1, ENNReal.ofReal (Hτ v) := by
      rw [← ofReal_norm, Real.norm_eq_abs, ← IsRiemannianManifold.out (I := I), edist_dist]
      exact he
    have hhalf : DifferentiableAt ℝ (fun s => D s ^ 2 / 2) τ := (hDτ'.pow 2).div_const 2
    have hQder : HasDerivAt Q
        (deriv (fun s => D s ^ 2 / 2) τ - (f x - f y) - τ) τ := by
      convert (hhalf.hasDerivAt.sub ((hasDerivAt_id τ).mul_const (f x - f y))).sub
        (((hasDerivAt_id τ).pow 2).div_const 2) using 1
      · funext s
        dsimp only [Q, Pi.sub_apply, Pi.pow_apply, id_eq]
      · norm_num
    change ‖deriv Q τ‖ₑ ≤ K τ
    rw [hQder.deriv]
    have heq : deriv (fun s => D s ^ 2 / 2) τ - (f x - f y) - τ =
        (deriv (fun s => D s ^ 2 / 2) τ - (f (Φ τ x) - f y)) +
          (f (Φ τ x) - f x - τ) := by ring
    rw [heq]
    exact (enorm_add_le _ _).trans (add_le_add he' le_rfl)
  intro t ht
  have heq : Q t - Q 0 =
      dist (Φ t x) y ^ 2 / 2 - dist x y ^ 2 / 2 - t * (f x - f y) - t ^ 2 / 2 := by
    simp only [Q, D, Φ, curveAt_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    ring
  rcases le_total 0 t with ht0 | ht0
  · simpa only [heq] using hp_st ⟨ha0, hb0⟩ ht ht0
  · have hh := hp_st ht ⟨ha0, hb0⟩ ht0
    rw [enorm_sub_rev, heq] at hh
    exact hh
end RicciFlow.Geometry
