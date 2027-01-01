/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionScalar
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionFlux
import RicciFlow.VolumeDichotomy.SignedPotentialTransition

/-! # Compact scalar-switch collar bounds without derivatives of the weight -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine smooth scalar-switch density before potential localization. -/
def scalarCollarSwitchDensity (g : SmoothRiemannianMetric I M)
    (f W : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (T : ℝ) (x : M) : ℝ :=
  h (metricScalarAt g x) * calibrationOperator g f W x + W x *
    (deriv h (metricScalarAt g x) * scalarWeightH g f T x +
      deriv (deriv h) (metricScalarAt g x) * normGradSqFun g (metricScalarAt g) x)

private theorem compact_value_gaussian_pairing_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) {K : Set M} (hK : IsCompact K)
    (W q : M → ℝ) {B Q T : ℝ} (hB : 0 ≤ B) (_hQ : 0 ≤ Q) (hT : 4 ≤ T)
    (hq : Function.support q ⊆ K) (hb : ∀ x ∈ K, |W x| ≤ B)
    (hbound : ∀ x ∈ K, |q x| ≤ Q) :
    |∫ x, W x * q x * gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      (Q * (riemannianVolumeMeasure (I := I) (M := M) g).real K) * B := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    have hz : q x = 0 := by by_contra hh; exact hx (hq hh)
    rw [hz,mul_zero,zero_mul])]
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := μ) hK.measure_lt_top
    (fun x hx => (show ‖W x * q x * gaussianWeight (f : M → ℝ) T x‖ ≤ B * Q from by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_pos (show 0 < gaussianWeight (f : M → ℝ) T x from Real.exp_pos _)]
      have hG : gaussianWeight (f : M → ℝ) T x ≤ 1 := by
        rw [show (1:ℝ) = Real.exp 0 by simp]
        apply Real.exp_le_exp.mpr
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (normalizedGradientRicciSoliton_potential_nonneg hn x)) (by linarith)
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hG).trans
        (mul_le_mul (hb x hx) (hbound x hx) (abs_nonneg _) hB)))
  rw [Real.norm_eq_abs] at hnorm
  nlinarith only [hnorm]

/-- A fixed compact scalar test costs only O(B), uniformly over all smooth
weights with value bound B and all T≥4. The scalar-switch density contains QW,
but the proof transfers its derivatives to fixed tests using compact flux and
the Gaussian adjoint. -/
theorem compact_scalar_switch_collar_bound
    (g : SmoothRiemannianMetric I M) (f β : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hβ : HasCompactSupport (β : M → ℝ)) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : C^∞⟮I, M; ℝ⟯) (B T : ℝ),
      0 ≤ B → 4 ≤ T → (∀ x ∈ tsupport (β : M → ℝ), |W x| ≤ B) →
      |∫ x, β x * scalarCollarSwitchDensity g f W h T x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤ C * B := by
  let K := tsupport (β : M → ℝ)
  have hK : IsCompact K := hβ
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let a : C^∞⟮I, M; ℝ⟯ := ⟨fun x => h (S x),hh.contMDiff.comp S.contMDiff⟩
  let q := fun x => deriv h (S x) * g.inner x (gradientFun g β x) (gradientFun g S x)
  have hpair (u v : C^∞⟮I, M; ℝ⟯) :
      Continuous (fun x => g.inner x (gradientFun g u x) (gradientFun g v x)) := by
    change Continuous (fun x => g.inner x (gradG g u x) (gradG g v x))
    exact (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g
      (gradG g u) (gradG g v)).continuous
  have hqcont : Continuous q :=
    (((contDiff_infty_iff_deriv.mp hh).2.continuous).comp S.contMDiff.continuous).mul (hpair β S)
  obtain ⟨A₀,hA₀⟩ := hK.bddAbove_image
    (β.contMDiff.continuous.mul a.contMDiff.continuous).abs.continuousOn
  obtain ⟨A₁,hA₁⟩ := hK.bddAbove_image a.contMDiff.continuous.abs.continuousOn
  obtain ⟨Q,hQ⟩ := hK.bddAbove_image hqcont.abs.continuousOn
  obtain ⟨L,hL⟩ := hK.bddAbove_image
    (contMDiff_laplacian_leviCivita g β.contMDiff).continuous.abs.continuousOn
  obtain ⟨Hf,hHf⟩ := hK.bddAbove_image (hpair f β).abs.continuousOn
  obtain ⟨R,hR⟩ := hK.bddAbove_image f.contMDiff.continuous.abs.continuousOn
  obtain ⟨D,hD,hDbound⟩ := compact_calibration_gaussian_uniform_bound g f hn hdim hK
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let C₁ := (max 0 L + max 0 Hf) * Real.exp (max 0 R) * μ.real K
  let C₂ := max 0 Q * μ.real K
  let C := D * max 0 A₀ + C₁ * max 0 A₁ + 2 * C₂
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro W B T hB hT hW
  let V := a * W
  have hVs : ∀ x ∈ K, |V x| ≤ max 0 A₁ * B := by
    intro x hx
    change |a x * W x| ≤ _
    rw [abs_mul]
    exact mul_le_mul ((hA₁ ⟨x,hx,rfl⟩).trans (le_max_right _ _)) (hW x hx)
      (abs_nonneg _) (le_max_left _ _)
  have hu : ∀ x ∈ K, |(β * V) x| ≤ max 0 A₀ * B := by
    intro x hx
    change |β x * (a x * W x)| ≤ _
    rw [← mul_assoc,abs_mul]
    exact mul_le_mul ((hA₀ ⟨x,hx,rfl⟩).trans (le_max_right _ _)) (hW x hx)
      (abs_nonneg _) (le_max_left _ _)
  have hQcompact := hDbound (β * V) (max 0 A₀ * B) T (by positivity) hT
    (fun x hx => by
      apply subset_tsupport
      intro hz
      exact hx (by change β x * V x = 0; rw [hz,zero_mul])) hu
  have hgerm (x : M) (hx : x ∉ K) : ∃ c : ℝ, (β : M → ℝ) =ᶠ[𝓝 x] fun _ => c :=
    ⟨0,notMem_tsupport_iff_eventuallyEq.mp hx⟩
  have hcomm := potential_cutoff_commutator_bound g f β hK hgerm
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    (fun x hx => (hL ⟨x,hx,rfl⟩).trans (le_max_right _ _))
    (fun x hx => (hHf ⟨x,hx,rfl⟩).trans (le_max_right _ _))
    (fun x hx => (hR ⟨x,hx,rfl⟩).trans (le_max_right _ _)) V (by positivity) hT hVs
  have hqSupp : Function.support q ⊆ K := by
    intro x hx
    by_contra hnK
    have hg := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hnK : (β : M → ℝ) =ᶠ[𝓝 x] fun _ => 0)).2
    exact hx (by simp only [q,hg,map_zero,_root_.zero_apply,mul_zero])
  have hflux := compact_value_gaussian_pairing_bound g f hn hK (W : M → ℝ) q hB
    (le_max_left (0:ℝ) Q) hT hqSupp hW
    (fun x hx => (hQ ⟨x,hx,rfl⟩).trans (le_max_right _ _))
  have hQVcont : ContMDiff I 𝓘(ℝ) ∞ (calibrationOperator g f V) :=
    ((contMDiff_const.sub (metricScalar_smooth g)).mul V.contMDiff).sub
      (weightedLaplacian_contMDiff g f V)
  have hiβ := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((β.contMDiff.continuous.mul hQVcont.continuous).mul
      (gaussianSmoothWeight f T).contMDiff.continuous) (hβ.mul_right.mul_right)
  change Integrable (fun x => β x * calibrationOperator g f V x *
    gaussianWeight (f : M → ℝ) T x) μ at hiβ
  have hiQ := integrable_calibrationOperator_gaussian_of_hasCompactSupport g f
    (β * V) T hβ.mul_right
  have hcommEq : (∫ x, (calibrationOperator g f (β * V) x - β x * calibrationOperator g f V x)*
      gaussianWeight (f : M → ℝ) T x ∂μ) =
      (∫ x, calibrationOperator g f (β * V) x * gaussianWeight (f : M → ℝ) T x ∂μ) -
        ∫ x, β x * calibrationOperator g f V x * gaussianWeight (f : M → ℝ) T x ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub hiQ hiβ
  have hβQ : |∫ x, β x * calibrationOperator g f V x * gaussianWeight (f : M → ℝ) T x ∂μ| ≤
      D * (max 0 A₀ * B) + C₁ * (max 0 A₁ * B) := by
    have hi : (∫ x, β x * calibrationOperator g f V x * gaussianWeight (f : M → ℝ) T x ∂μ) =
        (∫ x, calibrationOperator g f (β * V) x * gaussianWeight (f : M → ℝ) T x ∂μ) -
        ∫ x, (calibrationOperator g f (β * V) x - β x * calibrationOperator g f V x)*
          gaussianWeight (f : M → ℝ) T x ∂μ := by rw [hcommEq]; ring
    rw [hi]
    exact (abs_sub _ _).trans (add_le_add hQcompact hcomm)
  obtain ⟨_,_,he⟩ := integral_scalar_switch_compact_test g f W β h hh T hβ
  change (∫ x, β x * calibrationOperator g f V x * gaussianWeight (f : M → ℝ) T x ∂μ) =
    (∫ x, β x * scalarCollarSwitchDensity g f W h T x * gaussianWeight (f : M → ℝ) T x ∂μ) +
      2*∫ x, W x * deriv h (S x) *
        g.inner x (gradientFun g β x) (gradientFun g S x) *
        gaussianWeight (f : M → ℝ) T x ∂μ at he
  have hqfun : (fun x => W x * deriv h (S x) *
      g.inner x (gradientFun g β x) (gradientFun g S x) *
      gaussianWeight (f : M → ℝ) T x) =
      fun x => W x * q x * gaussianWeight (f : M → ℝ) T x := by
    funext x
    dsimp only [q]
    ring
  rw [hqfun] at he
  have hd : (∫ x, β x * scalarCollarSwitchDensity g f W h T x * gaussianWeight (f : M → ℝ) T x ∂μ) =
      (∫ x, β x * calibrationOperator g f V x * gaussianWeight (f : M → ℝ) T x ∂μ) -
        2*∫ x, W x * q x * gaussianWeight (f : M → ℝ) T x ∂μ := by linarith only [he]
  rw [hd]
  have hb := (abs_sub _ _).trans (add_le_add hβQ
    (show |2*∫ x, W x * q x * gaussianWeight (f : M → ℝ) T x ∂μ| ≤ 2 * (C₂ * B) from by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left hflux (by norm_num)))
  exact hb.trans_eq (by dsimp [C]; ring)

end RicciFlow.VolumeDichotomy
