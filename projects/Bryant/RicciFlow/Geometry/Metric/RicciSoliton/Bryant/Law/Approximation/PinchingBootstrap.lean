/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationDivergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DoubleNormalFrame

/-! # Strict first-derivative improvement in cylindrical pinching

The double-normal curvature and the radial scalar derivative are controlled at order
two. The horizontal divergence identity transports each gain in the derivative of the
Brendle tensor to the horizontal gradient of scalar curvature.
-/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- On the high levels the norm bound on the derivative of the deviation bounds all three
horizontal frame components of the scalar differential with the same power. -/
theorem horizontal_scalar_frame_decay_of_scalar_limit (hs : PositiveSolitonChart g f)
    (hzero : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0)) {p : ℝ}
    (hp : PotentialJetDecay g f (brendleDeviation g f) 1 p) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      BryantComparison.IsMetricOrthonormal g (C.chart x) e → gradFun g f (C.chart x) = q • e 0 →
      ∀ j, j ≠ 0 → |mvfderiv I₄ (metricScalarAt g) (C.chart x) (e j)| ≤ K * ‖x‖ ^ (-p) := by
  obtain ⟨K,hK,hK'⟩ := hp
  refine ⟨16*K,by positivity,?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_comap.mp hK'),
    hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tendsto_comap.eventually_gt_atTop C.start] with x hx hR hr
  intro q e he hX j hj
  let y := C.chart x
  have hpot := C.potential_eq x ((C.source_iff x).mpr hr)
  let D := metricNabla0S g (brendleDeviation g f) y
  let U := √(normSq0S g y 3 D)
  have hu : U ≤ K*‖x‖^(-p) := by
    have h := hx y hpot
    rwa [hpot] at h
  let d := mvfderiv I₄ (metricScalarAt g) y (e j)
  let R := metricScalarAt g y
  have hR' : 1/4 ≤ (1-R)/2 := by change R < 1/2 at hR; linarith
  have hb := deviation_divergence_horizontal hs y q e he hX j hj
  have hslot (i) : |D (Fin.cons (e i) (vec2 (I := I₄) (e i) (e j)))| ≤ U := by
    have ht : Fin.cons (e i) (vec2 (I := I₄) (e i) (e j)) =
        vec3 (I := I₄) (e i) (e i) (e j) := by funext a; fin_cases a <;> rfl
    have he' (a) : g.inner y (e a) (e a) = 1 := by simpa only [ite_true] using he a a
    rw [ht]
    simpa [vec3,Fin.prod_univ_succ,he',U] using abs_apply_le_sqrt_normSq0S g y 3 e he D
      (vec3 (I := I₄) (e i) (e i) (e j))
  have ht : |(1-R)/2*d| ≤ 4*U := by
    rw [← hb]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Fin 4, U := Finset.sum_le_sum fun i _ => hslot i
      _ = _ := by simp
  rw [abs_mul,abs_of_nonneg (by linarith only [hR'])] at ht
  change |d| ≤ 16*K*‖x‖^(-p)
  linarith only [mul_le_mul_of_nonneg_right hR' (abs_nonneg d),ht,hu]

/-- Horizontal scalar derivatives from the marked spherical end estimates. -/
theorem horizontal_scalar_frame_decay [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) {p : ℝ}
    (hp : PotentialJetDecay g f (brendleDeviation g f) 1 p) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      BryantComparison.IsMetricOrthonormal g (C.chart x) e → gradFun g f (C.chart x) = q • e 0 →
      ∀ j, j ≠ 0 → |mvfderiv I₄ (metricScalarAt g) (C.chart x) (e j)| ≤ K * ‖x‖ ^ (-p) := by
  exact C.horizontal_scalar_frame_decay_of_scalar_limit hs
    (C.scalar_zero_of_leading he.scalar_leading) hp

theorem normalSourceDecay_three_quarters_of_deviation_gradient (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (hzero : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hgrad : PotentialJetDecay g f (brendleDeviation g f) 1 (7 / 4)) :
    C.NormalSourceDecay (3 / 4) := by
  obtain ⟨B,hB,hB'⟩ := C.horizontal_scalar_frame_decay_of_scalar_limit hs hzero hgrad
  obtain ⟨K,hK,hK'⟩ := hc.double_normal_frame C hs
  refine ⟨max K B,le_max_of_le_left hK,?_⟩
  filter_upwards [hB',hK',tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hh hd hr
  intro q e hq ho hX
  obtain ⟨h₀,hR⟩ := hd q e hq ho hX
  let r := ‖x‖
  have hr₀ : 0 < r := by linarith only [hr]
  have hb {a : ℝ} (h : r^2*|a| ≤ K) : r*|a| ≤ max K B * r^(-(3/4 : ℝ)) := by
    have hi : r*|a| ≤ K*r^(-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv,le_div_iff₀ hr₀]
      linarith only [h]
    exact hi.trans (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) (Real.rpow_nonneg hr₀.le _)
      (le_max_of_le_left hK))
  refine ⟨fun j => ?_,fun i j => hb (hR i j)⟩
  by_cases hj : j = 0
  · subst j; exact hb h₀
  · have h := hh q e ho hX j hj
    have hm := mul_le_mul_of_nonneg_left h hr₀.le
    have hp : r*r^(-(7/4 : ℝ)) = r^(-(3/4 : ℝ)) := by
      rw [mul_comm,← Real.rpow_add_one hr₀.ne']; norm_num
    apply hm.trans
    change r*(B*r^(-(7/4 : ℝ))) ≤ _
    rw [mul_left_comm,hp]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _)

theorem normalSourceDecay_three_quarters [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    C.NormalSourceDecay (3 / 4) := by
  exact C.normalSourceDecay_three_quarters_of_deviation_gradient hs he.curvature
    (C.scalar_zero_of_leading he.scalar_leading) (C.brendleDeviation_gradient_first hs he hf)

/-- The improved source gives order seven fourths for the deviation itself. -/
theorem brendleDeviation_three_quarters [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    PotentialJetDecay g f (brendleDeviation g f) 0 (7 / 4) := by
  have h := (C.normalSourceDecay_three_quarters hs he hf).brendleDeviation_decay C hs he hf
    (by norm_num) (by norm_num)
  rw [show -1-(3/4 : ℝ) = -(7/4 : ℝ) by norm_num] at h
  exact h

/-- The first derivative of the deviation decays strictly faster than inverse potential squared. -/
theorem brendleDeviation_gradient_strict [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    PotentialJetDecay g f (brendleDeviation g f) 1 (129 / 64) := by
  let A := brendleDeviation g f
  have h := C.brendleDeviation_scaleJets hs he.curvature
  have h₀ := C.brendleDeviation_three_quarters hs he hf
  have s₂ : PotentialJetDecay g f A 2 2 := by convert h.potentialJetDecay 2 using 1; norm_num
  have s₃ : PotentialJetDecay g f A 3 (5/2) := by convert h.potentialJetDecay 3 using 1; norm_num
  have s₄ : PotentialJetDecay g f A 4 3 := by convert h.potentialJetDecay 4 using 1; norm_num
  have s₅ : PotentialJetDecay g f A 5 (7/2) := by convert h.potentialJetDecay 5 using 1; norm_num
  have step (j : ℕ) {p q z : ℝ} (h₁ : PotentialJetDecay g f A j p)
      (h₂ : PotentialJetDecay g f A (j+2) q) (h₃ : PotentialJetDecay g f A (j+3) z)
      (hh : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ z ∧ q ≤ p+1 ∧ 3*q ≤ 2*z+p) :
      PotentialJetDecay g f A (j+1) ((p+q)/2) :=
    C.interpolate_potentialJetDecay hs A j hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 h₁ h₂ h₃
  have t₁ := step 0 h₀ s₂ s₃ (by norm_num)
  have t₂ := step 1 t₁ s₃ s₄ (by norm_num)
  have t₃ := step 2 t₂ s₄ s₅ (by norm_num)
  have t₁' := step 0 h₀ t₂ t₃ (by norm_num)
  have t₂' := step 1 t₁' t₃ s₄ (by norm_num)
  have t₁'' := step 0 h₀ t₂' t₃ (by norm_num)
  convert t₁'' using 1; norm_num

end BryantBlueprint.NormalEndChart
