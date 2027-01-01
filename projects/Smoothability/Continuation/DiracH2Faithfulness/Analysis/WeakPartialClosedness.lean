import Continuation.DiracH2Faithfulness.Analysis.WeakPartial
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Selected original scalar/vector closability declarations.
Exact fixed revisions and ranges are recorded in source-provenance.json.
No iterated Sobolev carrier or derivative selector is introduced here. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private def conj (p : ℝ≥0∞) : ℝ≥0∞ := (1 - p⁻¹)⁻¹

private lemma conj_inv_add_inv_eq_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p⁻¹ + (conj p)⁻¹ = 1 := by
  unfold conj
  have h_inv_le_one : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  rw [inv_inv]
  exact (add_tsub_cancel_of_le h_inv_le_one)

private theorem holderConjugate_conj (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ENNReal.HolderConjugate p (conj p) where
  inv_add_inv_eq_inv := by
    simp only [inv_one]
    exact conj_inv_add_inv_eq_one hp

omit [NeZero d] in
private lemma memLp_of_contDiff_hasCompactSupport
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_support : HasCompactSupport φ)
    (Ω : Set E) (q : ℝ≥0∞) :
    MemLp φ q (volume.restrict Ω) :=
  (hφ.continuous.memLp_of_hasCompactSupport hφ_support).restrict _

omit [NeZero d] in
private lemma fderiv_apply_memLp
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_support : HasCompactSupport φ)
    (v : E) (Ω : Set E) (q : ℝ≥0∞) :
    MemLp (fun x => (fderiv ℝ φ x) v) q (volume.restrict Ω) := by
  have hcont : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  have hcpt : HasCompactSupport (fun x => (fderiv ℝ φ x) v) :=
    hφ_support.fderiv_apply (𝕜 := ℝ) v
  exact (hcont.memLp_of_hasCompactSupport hcpt).restrict _

omit [NeZero d] in
private lemma abs_integral_mul_le_eLpNorm_mul_eLpNorm
    {μ : Measure E} {f g : E → ℝ} {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q]
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have h_abs_le_lintegral :
      ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := by
    rw [← Real.norm_eq_abs]
    have hint : ‖∫ x, f x * g x ∂μ‖ₑ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm _
    have hofreal : ENNReal.ofReal ‖∫ x, f x * g x ∂μ‖ = ‖∫ x, f x * g x ∂μ‖ₑ :=
      ofReal_norm _
    rw [hofreal]
    exact hint
  have h_lintegral_eq :
      ∫⁻ x, ‖f x * g x‖ₑ ∂μ = eLpNorm (fun x => g x * f x) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hg.aestronglyMeasurable.fun_mul hf.aestronglyMeasurable)]
    refine lintegral_congr (fun x => ?_)
    simp [enorm_mul, mul_comm]
  have h_smul_bound :
      eLpNorm (fun x => g x * f x) 1 μ ≤ eLpNorm g q μ * eLpNorm f p μ := by
    have h_mul_eq :
        (fun x => g x * f x) = (g : E → ℝ) • (f : E → ℝ) := by
      funext x
      simp [smul_eq_mul]
    rw [h_mul_eq]
    have : ENNReal.HolderTriple q p 1 := ENNReal.HolderTriple.symm
    exact eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hf.aestronglyMeasurable
  calc
    ENNReal.ofReal |∫ x, f x * g x ∂μ|
        ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := h_abs_le_lintegral
    _ = eLpNorm (fun x => g x * f x) 1 μ := h_lintegral_eq
    _ ≤ eLpNorm g q μ * eLpNorm f p μ := h_smul_bound
    _ = eLpNorm f p μ * eLpNorm g q μ := mul_comm _ _

omit [NeZero d] in
private lemma tendsto_integral_mul_of_eLpNorm_tendsto_zero
    {μ : Measure E} {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q]
    {f : E → ℝ} {g : ℕ → E → ℝ}
    (hf : MemLp f q μ)
    (hg : ∀ n, MemLp (g n) p μ)
    (hlim : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * g n x ∂μ) atTop (𝓝 0) := by
  have h_bound_pointwise : ∀ n,
      ENNReal.ofReal |∫ x, f x * g n x ∂μ| ≤ eLpNorm f q μ * eLpNorm (g n) p μ := by
    intro n
    have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
    have h := abs_integral_mul_le_eLpNorm_mul_eLpNorm (μ := μ) (f := f) (g := g n)
      (p := q) (q := p) hf (hg n)
    exact h
  have h_eLpNorm_f_lt_top : eLpNorm f q μ < ∞ := hf.eLpNorm_lt_top
  have h_rhs_tendsto :
      Tendsto (fun n => eLpNorm f q μ * eLpNorm (g n) p μ) atTop (𝓝 0) := by
    have htm := ENNReal.Tendsto.const_mul (a := eLpNorm f q μ) hlim
      (Or.inr h_eLpNorm_f_lt_top.ne)
    simpa using htm
  have h_abs_tendsto :
      Tendsto (fun n => |∫ x, f x * g n x ∂μ|) atTop (𝓝 0) := by
    have h_le_real : ∀ n,
        |∫ x, f x * g n x ∂μ| ≤ (eLpNorm f q μ * eLpNorm (g n) p μ).toReal := by
      intro n
      have h_finite : eLpNorm f q μ * eLpNorm (g n) p μ ≠ ∞ :=
        ENNReal.mul_ne_top h_eLpNorm_f_lt_top.ne (hg n).eLpNorm_lt_top.ne
      have h_ofreal := h_bound_pointwise n
      have h_toReal : (ENNReal.ofReal |∫ x, f x * g n x ∂μ|).toReal ≤
          (eLpNorm f q μ * eLpNorm (g n) p μ).toReal :=
        ENNReal.toReal_mono h_finite h_ofreal
      have hnn : 0 ≤ |∫ x, f x * g n x ∂μ| := abs_nonneg _
      simpa [ENNReal.toReal_ofReal hnn] using h_toReal
    have h_ge : ∀ n, 0 ≤ |∫ x, f x * g n x ∂μ| := fun _ => abs_nonneg _
    have h_rhs_real_tendsto :
        Tendsto (fun n => (eLpNorm f q μ * eLpNorm (g n) p μ).toReal) atTop (𝓝 0) := by
      have hcomp := (ENNReal.tendsto_toReal_zero_iff (f := fun n =>
        eLpNorm f q μ * eLpNorm (g n) p μ)
        (fun n => ENNReal.mul_ne_top h_eLpNorm_f_lt_top.ne (hg n).eLpNorm_lt_top.ne)).mpr
        h_rhs_tendsto
      exact hcomp
    exact squeeze_zero h_ge h_le_real h_rhs_real_tendsto
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs_tendsto

omit [NeZero d] in
theorem hasWeakPartialDeriv_of_tendsto_eLpNorm
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {Ω : Set E}
    (i : Fin d)
    {u_n g_n : ℕ → E → ℝ}
    {u g : E → ℝ}
    (hu_n_lp : ∀ n, MemLp (u_n n) p (volume.restrict Ω))
    (hg_n_lp : ∀ n, MemLp (g_n n) p (volume.restrict Ω))
    (hu_lp : MemLp u p (volume.restrict Ω))
    (hg_lp : MemLp g p (volume.restrict Ω))
    (h_weak : ∀ n, DeGiorgi.HasWeakPartialDeriv i (g_n n) (u_n n) Ω)
    (h_u_tendsto : Tendsto
      (fun n => eLpNorm (fun x => u_n n x - u x) p (volume.restrict Ω))
      atTop (𝓝 0))
    (h_g_tendsto : Tendsto
      (fun n => eLpNorm (fun x => g_n n x - g x) p (volume.restrict Ω))
      atTop (𝓝 0)) :
    DeGiorgi.HasWeakPartialDeriv i g u Ω := by
  intro φ hφ hφ_support hφ_sub
  let μ : Measure E := volume.restrict Ω
  let dφ : E → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
  let q : ℝ≥0∞ := conj p
  have hpq : ENNReal.HolderConjugate p q := holderConjugate_conj p hp_one
  have hpq_symm : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  have hpq1 : ENNReal.HolderTriple p q 1 := hpq
  have hpq1_symm : ENNReal.HolderTriple q p 1 := hpq_symm
  have hdφ_memLp : MemLp dφ q μ :=
    fderiv_apply_memLp hφ hφ_support (EuclideanSpace.single i 1) Ω q
  have hφ_memLp : MemLp φ q μ :=
    memLp_of_contDiff_hasCompactSupport hφ hφ_support Ω q
  have h_u_diff_memLp : ∀ n, MemLp (fun x => u_n n x - u x) p μ := fun n =>
    (hu_n_lp n).sub hu_lp
  have h_g_diff_memLp : ∀ n, MemLp (fun x => g_n n x - g x) p μ := fun n =>
    (hg_n_lp n).sub hg_lp
  have h_u_int_tendsto :
      Tendsto (fun n => ∫ x, dφ x * (u_n n x - u x) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_mul_of_eLpNorm_tendsto_zero hdφ_memLp h_u_diff_memLp h_u_tendsto
  have h_g_int_tendsto :
      Tendsto (fun n => ∫ x, φ x * (g_n n x - g x) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_mul_of_eLpNorm_tendsto_zero hφ_memLp h_g_diff_memLp h_g_tendsto
  have h_lhs_tendsto :
      Tendsto (fun n => ∫ x in Ω, u_n n x * dφ x)
        atTop (𝓝 (∫ x in Ω, u x * dφ x)) := by
    have h_eq : ∀ n,
        ∫ x, u_n n x * dφ x ∂μ =
          (∫ x, u x * dφ x ∂μ) + ∫ x, dφ x * (u_n n x - u x) ∂μ := by
      intro n
      have hfi : Integrable (fun x => u x * dφ x) μ := by
        exact (MemLp.integrable_mul hdφ_memLp hu_lp).congr <|
          Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, mul_comm]
      have hdi : Integrable (fun x => dφ x * (u_n n x - u x)) μ :=
        MemLp.integrable_mul hdφ_memLp (h_u_diff_memLp n)
      calc
        ∫ x, u_n n x * dφ x ∂μ
            = ∫ x, (u x * dφ x) + dφ x * (u_n n x - u x) ∂μ := by
                congr with x
                ring
        _ = (∫ x, u x * dφ x ∂μ) + ∫ x, dφ x * (u_n n x - u x) ∂μ :=
              integral_add hfi hdi
    have h_aux :
        Tendsto
          (fun n => (∫ x, u x * dφ x ∂μ) + ∫ x, dφ x * (u_n n x - u x) ∂μ)
          atTop (𝓝 ((∫ x, u x * dφ x ∂μ) + 0)) :=
      Tendsto.const_add _ h_u_int_tendsto
    have h_aux' : Tendsto
          (fun n => ∫ x, u_n n x * dφ x ∂μ) atTop
          (𝓝 ((∫ x, u x * dφ x ∂μ) + 0)) := by
      simpa [h_eq] using h_aux
    simpa [μ, add_zero] using h_aux'
  have h_rhs_tendsto :
      Tendsto (fun n => -∫ x in Ω, g_n n x * φ x)
        atTop (𝓝 (-∫ x in Ω, g x * φ x)) := by
    have h_eq : ∀ n,
        ∫ x, g_n n x * φ x ∂μ =
          (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (g_n n x - g x) ∂μ := by
      intro n
      have hgi : Integrable (fun x => g x * φ x) μ := by
        exact (MemLp.integrable_mul hφ_memLp hg_lp).congr <|
          Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, mul_comm]
      have hdi : Integrable (fun x => φ x * (g_n n x - g x)) μ :=
        MemLp.integrable_mul hφ_memLp (h_g_diff_memLp n)
      calc
        ∫ x, g_n n x * φ x ∂μ
            = ∫ x, (g x * φ x) + φ x * (g_n n x - g x) ∂μ := by
                congr with x
                ring
        _ = (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (g_n n x - g x) ∂μ :=
              integral_add hgi hdi
    have h_neg :
        Tendsto
          (fun n => -((∫ x, g x * φ x ∂μ) + ∫ x, φ x * (g_n n x - g x) ∂μ))
          atTop (𝓝 (-((∫ x, g x * φ x ∂μ) + 0))) :=
      Tendsto.neg (Tendsto.const_add _ h_g_int_tendsto)
    have h_neg' : Tendsto
        (fun n => -∫ x, g_n n x * φ x ∂μ) atTop
        (𝓝 (-((∫ x, g x * φ x ∂μ) + 0))) := by
      simpa [h_eq] using h_neg
    simpa [μ, add_zero] using h_neg'
  have h_eq_n :
      ∀ n, ∫ x in Ω, u_n n x * dφ x = -∫ x in Ω, g_n n x * φ x := by
    intro n
    exact h_weak n φ hφ hφ_support hφ_sub
  have h_eq_tendsto :
      Tendsto (fun n => ∫ x in Ω, u_n n x * dφ x)
        atTop (𝓝 (-∫ x in Ω, g x * φ x)) := by
    simpa [h_eq_n] using h_rhs_tendsto
  have h_unique := tendsto_nhds_unique h_lhs_tendsto h_eq_tendsto
  change ∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω, g x * φ x
  simpa [dφ] using h_unique

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
