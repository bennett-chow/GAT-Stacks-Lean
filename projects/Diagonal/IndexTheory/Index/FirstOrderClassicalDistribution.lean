import IndexTheory.Index.WeightedFirstOrderDistribution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual compact-test integration by parts and distribution uniqueness for
finite-direction first-order operators. No weak derivative of an arbitrary
completed section, or equality with a geometric Dirac operator, is assumed. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ContDiff Topology
namespace IndexTheory.Index.FirstOrderClassicalDistribution
open FirstOrderGraphMollification
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype ι] (μ : Measure E) [IsAddHaarMeasure μ]

/-- Each classical coefficient derivative has the genuine two-term weak
integration-by-parts identity, proved against an arbitrary compact test. -/
theorem integral_coefficient_derivative
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ 1 a)
    {u : E → V} (hu : ContDiff ℝ 1 u) (v : E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • a x (fderiv ℝ u x v) ∂μ) =
      -(∫ x, fderiv ℝ φ x v • a x (u x) ∂μ) -
        ∫ x, φ x • (fderiv ℝ a x v) (u x) ∂μ := by
  have hdu : Continuous (fun x => fderiv ℝ u x v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hda : Continuous (fun x => fderiv ℝ a x v) :=
    (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg : ContDiff ℝ 1 (fun x => a x (u x)) := ha.clm_apply hu
  have h₁ : Integrable (fun x => φ x • a x (fderiv ℝ u x v)) μ :=
    (hφ.continuous.smul (ha.continuous.clm_apply hdu)).integrable_of_hasCompactSupport
      hc.smul_right
  have h₂ : Integrable (fun x => φ x • (fderiv ℝ a x v) (u x)) μ :=
    (hφ.continuous.smul (hda.clm_apply hu.continuous)).integrable_of_hasCompactSupport
      hc.smul_right
  have hi₀ : Integrable (fun x => φ x • a x (u x)) μ :=
    (hφ.continuous.smul hg.continuous).integrable_of_hasCompactSupport hc.smul_right
  have hi₁ : Integrable (fun x => fderiv ℝ φ x v • a x (u x)) μ :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hg.continuous).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ v).smul_right
  have he (x : E) : fderiv ℝ (fun y => a y (u y)) x v =
      a x (fderiv ℝ u x v) + (fderiv ℝ a x v) (u x) := by
    rw [fderiv_clm_apply (ha.differentiable (by norm_num) x)
      (hu.differentiable (by norm_num) x)]
    rfl
  have hi₂ : Integrable (fun x => φ x • fderiv ℝ (fun y => a y (u y)) x v) μ := by
    simp_rw [he, smul_add]
    exact h₁.add h₂
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by norm_num) x)
  simp_rw [he, smul_add] at hibp
  rw [integral_add h₁ h₂] at hibp
  exact eq_sub_of_add_eq hibp

/-- Classical C1 inputs satisfy the actual vector-valued weak equation. -/
theorem weakEquation_firstOrder
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) (v : ι → E)
    {u : E → V} (hu : ContDiff ℝ 1 u) :
    WeakEquation μ a b v u (firstOrder a b v u) := by
  intro φ hφ hc
  have hj (j : ι) : Integrable (fun x => φ x • a j x (fderiv ℝ u x (v j))) μ :=
    (hφ.continuous.smul ((ha j).continuous.clm_apply
      ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const))).integrable_of_hasCompactSupport
        hc.smul_right
  have hB : Integrable (fun x => φ x • b x (u x)) μ :=
    (hφ.continuous.smul (hb.clm_apply hu.continuous)).integrable_of_hasCompactSupport
      hc.smul_right
  simp only [firstOrder, smul_add, Finset.smul_sum]
  rw [integral_add (integrable_finsetSum _ (fun j _ => hj j)) hB,
    integral_finsetSum _ (fun j _ => hj j)]
  simp_rw [integral_coefficient_derivative μ (ha _) hu _ hφ hc]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The classical first-order expression is continuous under exactly C1 input
and principal-coefficient regularity and continuous zero-order coefficients. -/
theorem continuous_firstOrder
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, Continuous (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) (v : ι → E)
    {u : E → V} (hu : ContDiff ℝ 1 u) :
    Continuous (firstOrder a b v u) := by
  apply Continuous.add _ (hb.clm_apply hu.continuous)
  apply continuous_finsetSum
  intro j _
  exact (ha j).clm_apply ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] in
/-- A compact scalar test supported in Ω multiplies any locally integrable
input on Ω to an honest whole-space Bochner integrand. -/
theorem integrable_test_smul_on {Ω : Set E} {f : E → W}
    (hf : LocallyIntegrableOn f Ω μ) {φ : E → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Ω) :
    Integrable (fun x => φ x • f x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_smul_subset_left φ f).trans (subset_tsupport φ))).mp
  exact (hf.integrableOn_compact_subset ht hc).continuousOn_smul hφ.continuousOn hc

/-- The coefficient integration-by-parts identity needs smoothness only on
the open set containing the compact test support. -/
theorem integral_coefficient_derivative_on {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E → V →L[ℝ] W} (ha : ContDiffOn ℝ 1 a Ω)
    {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) (v : E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ω) :
    (∫ x, φ x • a x (fderiv ℝ u x v) ∂μ) =
      -(∫ x, fderiv ℝ φ x v • a x (u x) ∂μ) -
        ∫ x, φ x • (fderiv ℝ a x v) (u x) ∂μ := by
  have hdu : ContinuousOn (fun x => fderiv ℝ u x v) Ω :=
    (hu.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
  have hda : ContinuousOn (fun x => fderiv ℝ a x v) Ω :=
    (ha.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
  have hg : ContDiffOn ℝ 1 (fun x => a x (u x)) Ω := ha.clm_apply hu
  have h₁ := integrable_test_smul_on μ
    ((ha.continuousOn.clm_apply hdu).locallyIntegrableOn hΩ.measurableSet) hφ.continuous hc ht
  have h₂ := integrable_test_smul_on μ
    ((hda.clm_apply hu.continuousOn).locallyIntegrableOn hΩ.measurableSet) hφ.continuous hc ht
  have hi₀ := integrable_test_smul_on μ (hg.continuousOn.locallyIntegrableOn hΩ.measurableSet)
    hφ.continuous hc ht
  have hi₁ := integrable_test_smul_on μ (hg.continuousOn.locallyIntegrableOn hΩ.measurableSet)
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans ht)
  have he (x : E) : φ x • fderiv ℝ (fun y => a y (u y)) x v =
      φ x • a x (fderiv ℝ u x v) + φ x • (fderiv ℝ a x v) (u x) := by
    by_cases hx : x ∈ Ω
    · rw [fderiv_clm_apply
        (((ha x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))]
      · simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, smul_add]
      · exact ((hu x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))
      simp [hz]
  have hi₂ : Integrable (fun x => φ x • fderiv ℝ (fun y => a y (u y)) x v) μ := by
    simp_rw [he]
    exact h₁.add h₂
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => ((hg x (ht hx)).contDiffAt (hΩ.mem_nhds (ht hx))).differentiableAt
      (by norm_num))
  simp_rw [he] at hibp
  rw [integral_add h₁ h₂] at hibp
  exact eq_sub_of_add_eq hibp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The classical first-order expression is continuous locally. -/
theorem continuousOn_firstOrder {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContinuousOn (a j) Ω)
    {b : E → V →L[ℝ] W} (hb : ContinuousOn b Ω) (v : ι → E)
    {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (firstOrder a b v u) Ω := by
  apply ContinuousOn.add _ (hb.clm_apply hu.continuousOn)
  apply continuousOn_finsetSum
  intro j _
  exact (ha j).clm_apply
    ((hu.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const)

/-- The exact local classical weak identity, with no global regularity of the
coefficient or input outside Ω. -/
theorem integral_firstOrder_test_on {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiffOn ℝ 1 (a j) Ω)
    {b : E → V →L[ℝ] W} (hb : ContinuousOn b Ω) (v : ι → E)
    {u : E → V} (hu : ContDiffOn ℝ 1 u Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ω) :
    (∫ x, φ x • firstOrder a b v u x ∂μ) =
      -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
        (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
          ∫ x, φ x • b x (u x) ∂μ := by
  have hj (j : ι) : Integrable (fun x => φ x • a j x (fderiv ℝ u x (v j))) μ :=
    integrable_test_smul_on μ
    (((ha j).continuousOn.clm_apply
      ((hu.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply
        continuousOn_const)).locallyIntegrableOn hΩ.measurableSet) hφ.continuous hc ht
  have hB := integrable_test_smul_on μ ((hb.clm_apply hu.continuousOn).locallyIntegrableOn hΩ.measurableSet)
    hφ.continuous hc ht
  simp only [firstOrder, smul_add, Finset.smul_sum]
  rw [integral_add (integrable_finsetSum _ (fun j _ => hj j)) hB,
    integral_finsetSum _ (fun j _ => hj j)]
  simp_rw [integral_coefficient_derivative_on μ hΩ (ha _) hu _ hφ hc ht]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

variable [CompleteSpace W]

/-- Distributional uniqueness recovers the actual classical operator almost
everywhere. The right-hand side need only be locally integrable. -/
theorem ae_eq_firstOrder_of_weakEquation
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) (v : ι → E)
    {u : E → V} (hu : ContDiff ℝ 1 u) {f : E → W}
    (hf : LocallyIntegrable f μ) (hw : WeakEquation μ a b v u f) :
    f =ᵐ[μ] firstOrder a b v u := by
  apply ae_eq_of_integral_contDiff_smul_eq hf
    (continuous_firstOrder (fun j => (ha j).continuous) hb v hu).locallyIntegrable
  intro φ hφ hc
  exact (hw φ hφ hc).trans (weakEquation_firstOrder μ ha hb v hu φ hφ hc).symm

/-- Local distributional uniqueness identifies the original right-hand side
with the classical operator on Ω, without imposing any global extension. -/
theorem ae_eq_firstOrder_of_weakEquationOn
    {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiffOn ℝ 1 (a j) Ω)
    {b : E → V →L[ℝ] W} (hb : ContinuousOn b Ω) (v : ι → E)
    {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) {f : E → W}
    (hf : LocallyIntegrableOn f Ω μ)
    (hw : WeightedFirstOrderDistribution.WeakEquationOn μ Ω a b v u f) :
    ∀ᵐ x ∂μ, x ∈ Ω → f x = firstOrder a b v u x := by
  have hc := continuousOn_firstOrder hΩ (fun j => (ha j).continuousOn) hb v hu
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.sub (hc.locallyIntegrableOn hΩ.measurableSet)) (fun φ hφ hφc hφt => ?_)
  · filter_upwards [hz] with x hx
    intro hΩx
    exact sub_eq_zero.mp (hx hΩx)
  · simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_test_smul_on μ hf hφ.continuous hφc hφt)
      (integrable_test_smul_on μ (hc.locallyIntegrableOn hΩ.measurableSet) hφ.continuous hφc hφt),
      sub_eq_zero]
    exact (hw φ hφ hφc hφt).trans
      (integral_firstOrder_test_on μ hΩ ha hb v hu hφ hφc hφt).symm

/-- If the right-hand side is also continuous on Ω, the genuine weak identity
recovers pointwise equality there. -/
theorem eqOn_firstOrder_of_weakEquationOn
    {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ι → E → V →L[ℝ] W} (ha : ∀ j, ContDiffOn ℝ 1 (a j) Ω)
    {b : E → V →L[ℝ] W} (hb : ContinuousOn b Ω) (v : ι → E)
    {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) {f : E → W}
    (hf : ContinuousOn f Ω)
    (hw : WeightedFirstOrderDistribution.WeakEquationOn μ Ω a b v u f) :
    EqOn f (firstOrder a b v u) Ω := by
  apply eqOn_open_of_ae_eq (μ := μ) _ hΩ hf
    (continuousOn_firstOrder hΩ (fun j => (ha j).continuousOn) hb v hu)
  exact (ae_restrict_iff' hΩ.measurableSet).mpr
    (ae_eq_firstOrder_of_weakEquationOn μ hΩ ha hb v hu (hf.locallyIntegrableOn hΩ.measurableSet) hw)

end IndexTheory.Index.FirstOrderClassicalDistribution
