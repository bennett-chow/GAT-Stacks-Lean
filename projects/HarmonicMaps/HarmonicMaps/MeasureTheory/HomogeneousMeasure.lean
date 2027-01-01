/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.DilationDerivative
import HarmonicMaps.Analysis.Calculus.CompactSupportApproximation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Homogeneity from the distributional dilation generator

A locally finite measure annihilating α φ + Dφ(x)x is homogeneous of degree α.
The test identity is proved first for smooth compact profiles by differentiation,
then extended to continuous compact profiles by support-preserving approximation.
The local version retains the source ball and every intervening dilation support.
-/
open Filter Set
open scoped Topology
noncomputable section
namespace MeasureTheory
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ] {α : ℝ}

private theorem hasCompactSupport_radial_deriv {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => fderiv ℝ φ x x) := by
  apply hφ.mono'
  intro x hx
  by_contra hn
  have he := fderiv_of_notMem_tsupport ℝ hn
  exact hx (by simp only [he, zero_apply])

private theorem integral_comp_smul_eq_of_generator_smooth
    (hgen : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, α * φ x + fderiv ℝ φ x x ∂μ) = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, φ (r • x) ∂μ) = r ^ (-α) * ∫ x, φ x ∂μ := by
  let f (s : ℝ) := s ^ α * ∫ x, φ (s • x) ∂μ
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f 0 s := by
    let ψ : E → ℝ := fun x => φ (s • x)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by dsimp only [ψ]; fun_prop
    have hψc : HasCompactSupport ψ :=
      hφc.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne')
    have hD (x : E) : fderiv ℝ ψ x x = s * fderiv ℝ φ (s • x) x := by
      simp only [ψ, fderiv_comp_smul, smul_apply, smul_eq_mul]
    have hi : Integrable (fun x => φ (s • x)) μ :=
      hψ.continuous.integrable_of_hasCompactSupport hψc
    have hj : Integrable (fun x => fderiv ℝ φ (s • x) x) μ := by
      have hj' := ((hψ.continuous_fderiv (by simp)).clm_apply continuous_id)
        |>.integrable_of_hasCompactSupport (μ := μ) (hasCompactSupport_radial_deriv hψc)
      have he (x : E) : fderiv ℝ φ (s • x) x = s⁻¹ * fderiv ℝ ψ x x := by
        rw [hD]
        field_simp
      simpa only [id_eq, ← he] using hj'.const_mul s⁻¹
    have heq : α * (∫ x, φ (s • x) ∂μ) +
        s * (∫ x, fderiv ℝ φ (s • x) x ∂μ) = 0 := by
      simpa only [hD, ψ, integral_add (hi.const_mul α) (hj.const_mul s), integral_const_mul]
        using hgen ψ hψ hψc
    have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).mul
      (hasDerivAt_integral_comp_smul_of_hasCompactSupport (μ := μ) (hφ.of_le (by simp)) hφc hs)
    convert! hp using 1
    rw [Real.rpow_sub hs α 1, Real.rpow_one]
    field_simp [hs.ne']
    rw [heq]
    ring
  have heq : f r = f 1 := isOpen_Ioi.is_const_of_deriv_eq_zero (f := f) isPreconnected_Ioi
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) hr (by norm_num : (1 : ℝ) ∈ Ioi 0)
  simp only [f, Real.one_rpow, one_smul, one_mul] at heq
  have hz : r ^ (-α) * r ^ α = 1 := by rw [← Real.rpow_add hr]; simp
  calc
    _ = r ^ (-α) * (r ^ α * ∫ x, φ (r • x) ∂μ) := by rw [← mul_assoc, hz, one_mul]
    _ = _ := by rw [heq]

/-- Dominated convergence on a common compact support remains valid after a homeomorphism. -/
theorem tendsto_integral_comp_homeomorph_of_common_support
    {K : Set E} (hK : IsCompact K) {B : ℝ} {ψ : ℕ → E → ℝ} {φ : E → ℝ}
    (hc : ∀ k, Continuous (ψ k)) (hs : ∀ k, tsupport (ψ k) ⊆ K)
    (hb : ∀ k x, ‖ψ k x‖ ≤ B)
    (hl : ∀ x, Tendsto (fun k => ψ k x) atTop (𝓝 (φ x))) (q : E ≃ₜ E) :
    Tendsto (fun k => ∫ x, ψ k (q x) ∂μ) atTop (𝓝 (∫ x, φ (q x) ∂μ)) := by
  let L := q ⁻¹' K
  have hL : IsCompact L := q.isCompact_preimage.mpr hK
  let : IsFiniteMeasure (μ.restrict L) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hL.measure_lt_top (μ := μ)⟩
  have hz (k : ℕ) (x : E) (hx : x ∉ L) : ψ k (q x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs k h))
  have hfz (x : E) (hx : x ∉ L) : φ (q x) = 0 := by
    have he : (fun k => ψ k (q x)) = fun _ : ℕ => (0 : ℝ) := funext fun k => hz k x hx
    have ht := hl (q x)
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hi := tendsto_integral_of_dominated_convergence (μ := μ.restrict L) (fun _ => B)
    (fun k => ((hc k).comp q.continuous).aestronglyMeasurable)
    (integrable_const B) (fun k => Eventually.of_forall fun x => hb k (q x))
    (Eventually.of_forall fun x => hl (q x))
  simpa only [Function.comp_def, setIntegral_eq_integral_of_forall_compl_eq_zero (hz _),
    setIntegral_eq_integral_of_forall_compl_eq_zero hfz] using hi

/-- The distributional Euler identity implies homogeneity on every compact continuous test,
including for singular measures and measures with infinite total mass. -/
theorem integral_comp_smul_eq_of_dilation_generator_eq_zero
    (hgen : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, α * φ x + fderiv ℝ φ x x ∂μ) = 0)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, φ (r • x) ∂μ) = r ^ (-α) * ∫ x, φ x ∂μ := by
  obtain ⟨K, B, ψ, hK, _, hψ, hlim⟩ :=
    hφ.exists_bounded_smooth_approx_of_hasCompactSupport hφc isOpen_univ (subset_univ _)
  have heq (k : ℕ) : (∫ x, ψ k (r • x) ∂μ) = r ^ (-α) * ∫ x, ψ k x ∂μ :=
    integral_comp_smul_eq_of_generator_smooth hgen (hψ k).1
      (hK.of_isClosed_subset isClosed_closure (hψ k).2.1) hr
  have hl := tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
    (fun k => (hψ k).1.continuous) (fun k => (hψ k).2.1) (fun k => (hψ k).2.2)
    hlim (Homeomorph.smulOfNeZero r hr.ne')
  have hi := tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
    (fun k => (hψ k).1.continuous) (fun k => (hψ k).2.1) (fun k => (hψ k).2.2)
    hlim (Homeomorph.refl E)
  exact tendsto_nhds_unique hl ((hi.const_mul (r ^ (-α))).congr fun k => (heq k).symm)
private theorem integral_comp_smul_eq_of_local_generator_smooth
    {R : ℝ} (hR : 0 < R)
    (hgen : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 R →
      (∫ x, α * φ x + fderiv ℝ φ x x ∂μ) = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hφs : tsupport φ ⊆ Metric.ball 0 (r * R)) :
    (∫ x, φ (r • x) ∂μ) = r ^ (-α) * ∫ x, φ x ∂μ := by
  let f (s : ℝ) := s ^ α * ∫ x, φ (s • x) ∂μ
  have hd (s : ℝ) (hsr : s ∈ Icc r 1) : HasDerivAt f 0 s := by
    have hs : 0 < s := hr.trans_le hsr.1
    let ψ : E → ℝ := fun x => φ (s • x)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by dsimp only [ψ]; fun_prop
    have hψc : HasCompactSupport ψ :=
      hφc.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne')
    have hψs : tsupport ψ ⊆ Metric.ball 0 R := by
      intro x hx
      have hxφ : s • x ∈ tsupport φ := by
        have hsup : tsupport ψ ⊆ (fun y : E => s • y) ⁻¹' tsupport φ := by
          apply closure_minimal _ ((isClosed_tsupport φ).preimage (by fun_prop))
          intro y hy
          exact subset_closure hy
        exact hsup hx
      have hn : s * ‖x‖ < r * R := by
        simpa only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hs] using hφs hxφ
      have hle : r * R ≤ s * R := mul_le_mul_of_nonneg_right hsr.1 hR.le
      simpa only [Metric.mem_ball, dist_zero_right] using
        (mul_lt_mul_iff_right₀ hs).mp (hn.trans_le hle)
    have hD (x : E) : fderiv ℝ ψ x x = s * fderiv ℝ φ (s • x) x := by
      simp only [ψ, fderiv_comp_smul, smul_apply, smul_eq_mul]
    have hi : Integrable (fun x => φ (s • x)) μ :=
      hψ.continuous.integrable_of_hasCompactSupport hψc
    have hj : Integrable (fun x => fderiv ℝ φ (s • x) x) μ := by
      have hj' := ((hψ.continuous_fderiv (by simp)).clm_apply continuous_id)
        |>.integrable_of_hasCompactSupport (μ := μ) (hasCompactSupport_radial_deriv hψc)
      have he (x : E) : fderiv ℝ φ (s • x) x = s⁻¹ * fderiv ℝ ψ x x := by
        rw [hD]
        field_simp
      simpa only [id_eq, ← he] using hj'.const_mul s⁻¹
    have heq : α * (∫ x, φ (s • x) ∂μ) +
        s * (∫ x, fderiv ℝ φ (s • x) x ∂μ) = 0 := by
      simpa only [hD, ψ, integral_add (hi.const_mul α) (hj.const_mul s), integral_const_mul]
        using hgen ψ hψ hψc hψs
    have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).mul
      (hasDerivAt_integral_comp_smul_of_hasCompactSupport (μ := μ) (hφ.of_le (by simp)) hφc hs)
    convert! hp using 1
    rw [Real.rpow_sub hs α 1, Real.rpow_one]
    field_simp [hs.ne']
    rw [heq]
    ring
  have heq : f r = f 1 := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hd s hs).differentiableAt)
      (fun s hs => by rw [(hd s hs).deriv, norm_zero]) (convex_Icc r 1)
      (show r ∈ Icc r 1 from ⟨le_rfl, hr1⟩)
      (show (1 : ℝ) ∈ Icc r 1 from ⟨hr1, le_rfl⟩)
    exact (show f 1 = f r by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh).symm
  simp only [f, Real.one_rpow, one_smul, one_mul] at heq
  have hz : r ^ (-α) * r ^ α = 1 := by rw [← Real.rpow_add hr]; simp
  calc
    _ = r ^ (-α) * (r ^ α * ∫ x, φ (r • x) ∂μ) := by rw [← mul_assoc, hz, one_mul]
    _ = _ := by rw [heq]

/-- A local distributional Euler identity gives dilation homogeneity for every
compact continuous test whose entire dilation path stays in the source ball.
The support is strictly inside the contracted ball; no equation is assumed
outside the original ball and no boundary mass is discarded. -/
theorem integral_comp_smul_eq_of_local_dilation_generator_eq_zero
    {R : ℝ} (hR : 0 < R)
    (hgen : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 R →
      (∫ x, α * φ x + fderiv ℝ φ x x ∂μ) = 0)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hφs : tsupport φ ⊆ Metric.ball 0 (r * R)) :
    (∫ x, φ (r • x) ∂μ) = r ^ (-α) * ∫ x, φ x ∂μ := by
  obtain ⟨K, B, ψ, hK, hKU, hψ, hlim⟩ :=
    hφ.exists_bounded_smooth_approx_of_hasCompactSupport hφc Metric.isOpen_ball hφs
  have heq (k : ℕ) : (∫ x, ψ k (r • x) ∂μ) = r ^ (-α) * ∫ x, ψ k x ∂μ :=
    integral_comp_smul_eq_of_local_generator_smooth hR hgen (hψ k).1
      (hK.of_isClosed_subset isClosed_closure (hψ k).2.1) hr hr1
      ((hψ k).2.1.trans hKU)
  have hl := tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
    (fun k => (hψ k).1.continuous) (fun k => (hψ k).2.1) (fun k => (hψ k).2.2)
    hlim (Homeomorph.smulOfNeZero r hr.ne')
  have hi := tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
    (fun k => (hψ k).1.continuous) (fun k => (hψ k).2.1) (fun k => (hψ k).2.2)
    hlim (Homeomorph.refl E)
  exact tendsto_nhds_unique hl ((hi.const_mul (r ^ (-α))).congr fun k => (heq k).symm)

/-- The manuscript's smooth-test translation symmetry extends to compact
continuous tests for locally finite measures, including singular defect measures. -/
theorem integral_translate_eq_of_smooth_tests
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] (a : E)
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ := by
  obtain ⟨K, B, ψ, hK, _, hψ, hlim⟩ :=
    hφ.exists_bounded_smooth_approx_of_hasCompactSupport hφc isOpen_univ (subset_univ _)
  have heq (j : ℕ) : (∫ x, ψ j (x - a) ∂μ) = ∫ x, ψ j x ∂μ :=
    h (ψ j) (hψ j).1 (hK.of_isClosed_subset isClosed_closure (hψ j).2.1)
  have hl := tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
    (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.1) (fun j => (hψ j).2.2)
    hlim (Homeomorph.addRight (-a))
  have hr := tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
    (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.1) (fun j => (hψ j).2.2)
    hlim (Homeomorph.refl E)
  exact tendsto_nhds_unique hl (hr.congr fun j => (heq j).symm)


/-- Translation invariance transports an origin scaling identity to that center,
with the same real exponent and compact continuous tests. -/
theorem integral_comp_smul_sub_eq_of_translation
    {μ : Measure E} (a : E)
    (hzero : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ (t • x) ∂μ) =
        t ^ α * ∫ x, φ x ∂μ)
    (htrans : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ)
    (φ : E → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (t : ℝ) (ht : 0 < t) :
    (∫ x, φ (t • (x - a)) ∂μ) =
      t ^ α * ∫ x, φ (x - a) ∂μ := by
  have hc : Continuous (fun x : E => φ (t • x)) := hφ.comp (by fun_prop)
  have hk : HasCompactSupport (fun x : E => φ (t • x)) :=
    hφc.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')
  rw [htrans _ hc hk, hzero φ hφ hφc t ht, htrans φ hφ hφc]


end MeasureTheory
