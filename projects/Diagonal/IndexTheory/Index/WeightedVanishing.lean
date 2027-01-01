import IndexTheory.Index.SmoothTestCarleman
import Mathlib.MeasureTheory.Measure.OpenPos
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.WeightedVanishing
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

/-- Actual exponential domination at infinity. The fixed mass and fixed
error constant do not depend on the Carleman parameter. -/
theorem mass_zero_of_exponential_gap (M A a b T : ℝ) (hM : 0 ≤ M) (hab : a < b)
    (hbound : ∀ τ : ℝ, T ≤ τ → Real.exp (2*τ*b)*M ≤ A*Real.exp (2*τ*a)) : M=0 := by
  have hgap : 0 < 2*(b-a) := by linarith
  have hex : Tendsto (fun τ : ℝ => Real.exp (-(2*(b-a)*τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hgap)
  have hlim : Tendsto (fun τ : ℝ => A*Real.exp (-(2*(b-a)*τ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hex.const_mul A
  have hevent : ∀ᶠ τ : ℝ in atTop, M ≤ A*Real.exp (-(2*(b-a)*τ)) := by
    filter_upwards [eventually_ge_atTop T] with τ hτ
    have hh := mul_le_mul_of_nonneg_right (hbound τ hτ) (Real.exp_pos (-(2*τ*b))).le
    have h1 : Real.exp (2*τ*b)*Real.exp (-(2*τ*b))=1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have h2 : Real.exp (2*τ*a)*Real.exp (-(2*τ*b))=Real.exp (-(2*(b-a)*τ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      M = (Real.exp (2*τ*b)*M)*Real.exp (-(2*τ*b)) := by
        calc
          _ = (Real.exp (2*τ*b)*Real.exp (-(2*τ*b)))*M := by rw [h1,one_mul]
          _ = _ := by ring
      _ ≤ (A*Real.exp (2*τ*a))*Real.exp (-(2*τ*b)) := hh
      _ = _ := by rw [mul_assoc,h2]
  exact le_antisymm (ge_of_tendsto hlim hevent) hM

/-- The polynomial gain may be retained; only its eventual lower bound by
one is needed for the genuine exponential-gap limit. -/
theorem mass_zero_of_cubic_exponential_gap (M A a b T : ℝ) (hM : 0 ≤ M) (hab : a < b)
    (hbound : ∀ τ : ℝ, T ≤ τ → τ^3*Real.exp (2*τ*b)*M ≤ A*Real.exp (2*τ*a)) : M=0 := by
  apply mass_zero_of_exponential_gap M A a b (max T 1) hM hab
  intro τ hτ
  have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
  have hc : 1 ≤ τ^3 := by nlinarith [sq_nonneg (τ-1)]
  have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos (2*τ*b)).le hM)
  exact (by nlinarith only [hh] : Real.exp (2*τ*b)*M ≤ τ^3*Real.exp (2*τ*b)*M).trans
    (hbound τ ((le_max_left _ _).trans hτ))

/-- Finite lower-order absorption retains the tau^2 mass created by the
physical exponential derivative. This is scalar algebra, not an assumed
PDE or unique-continuation estimate. -/
theorem absorb_lower_order (C A D M N R τ : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hτ : max 1 (4*C*A) ≤ τ)
    (hcarleman : τ*D+τ^3*M ≤ C*N)
    (hlower : N ≤ A*(D+(1+τ^2)*M)+R) :
    τ^3*M ≤ 2*C*R := by
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτA : 4*C*A ≤ τ := (le_max_right _ _).trans hτ
  have ht : 0 ≤ τ := zero_le_one.trans hτ1
  have hCA : 0 ≤ C*A := mul_nonneg hC hA
  have h1 := mul_le_mul_of_nonneg_right hτA hD
  have hs : 1 ≤ τ^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg hCA hM)
  have h3 := mul_le_mul_of_nonneg_right hτA (mul_nonneg (sq_nonneg τ) hM)
  have h4 := mul_le_mul_of_nonneg_left hlower hC
  have h5 : 0 ≤ τ*D := mul_nonneg ht hD
  nlinarith only [hcarleman,h1,h2,h3,h4,h5]

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A compact interior and a compact cutoff-error support with strictly
separated physical-weight levels force zero interior L2 mass. The terminal
weighted estimate is an explicit conditional premise, to be supplied by
Carleman plus actual lower-order/cutoff assembly. Integrabilities are produced
from the fixed compact data, and the actual exponential limit is proved. -/
theorem compact_weight_gap_vanishing {K S : Set E}
    (hK : IsCompact K) (hS : IsCompact S)
    (ψ : E → ℝ) (hψ : Continuous ψ) (w err : E → F)
    (hw : ContinuousOn w K) (herr : ContinuousOn err S)
    (hsupp : Function.support err ⊆ S)
    (a b C T : ℝ) (hab : a < b) (hC : 0 ≤ C)
    (hinterior : ∀ x ∈ K, b ≤ ψ x)
    (herror : ∀ x ∈ Function.support err, ψ x ≤ a)
    (hterminal : ∀ τ : ℝ, T ≤ τ →
      τ^3*(∫ x in K, Real.exp (2*τ*ψ x)*‖w x‖^2) ≤
        C*(∫ x, Real.exp (2*τ*ψ x)*‖err x‖^2)) :
    IntegrableOn (fun x => ‖w x‖^2) K volume ∧
    Integrable (fun x => ‖err x‖^2) volume ∧
    (∫ x in K, ‖w x‖^2) = 0 ∧
    w =ᵐ[volume.restrict K] 0 ∧ EqOn w 0 (interior K) := by
  have hwi : IntegrableOn (fun x => ‖w x‖^2) K volume :=
    (hw.norm.pow 2).integrableOn_compact hK
  have hei : Integrable (fun x => ‖err x‖^2) volume := by
    apply ((herr.norm.pow 2).integrableOn_compact hS).integrable_of_forall_notMem_eq_zero
    intro x hx
    have hz : err x=0 := not_ne_iff.mp (fun h => hx (hsupp h))
    change ‖err x‖^2=0
    simp only [hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  have hcont (τ : ℝ) : Continuous (fun x => Real.exp (2*τ*ψ x)) := by fun_prop
  have hwe (τ : ℝ) : IntegrableOn (fun x => Real.exp (2*τ*ψ x)*‖w x‖^2) K volume :=
    ((hcont τ).continuousOn.mul (hw.norm.pow 2)).integrableOn_compact hK
  have hee (τ : ℝ) : Integrable (fun x => Real.exp (2*τ*ψ x)*‖err x‖^2) volume := by
    apply (((hcont τ).continuousOn.mul (herr.norm.pow 2)).integrableOn_compact hS).integrable_of_forall_notMem_eq_zero
    intro x hx
    have hz : err x=0 := not_ne_iff.mp (fun h => hx (hsupp h))
    change Real.exp (2*τ*ψ x)*‖err x‖^2=0
    simp only [hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
  have hm : (∫ x in K, ‖w x‖^2)=0 := by
    apply mass_zero_of_cubic_exponential_gap _ (C*(∫ x, ‖err x‖^2)) a b (max T 0)
      (integral_nonneg (fun _ => sq_nonneg _)) hab
    intro τ hτ
    have ht : 0 ≤ τ := (le_max_right _ _).trans hτ
    have hi : Real.exp (2*τ*b)*(∫ x in K, ‖w x‖^2) ≤
        (∫ x in K, Real.exp (2*τ*ψ x)*‖w x‖^2) := by
      rw [← integral_const_mul]
      apply integral_mono_ae (hwi.const_mul _) (hwe τ)
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hinterior x hx) (by positivity))) (sq_nonneg ‖w x‖)
    have he : (∫ x, Real.exp (2*τ*ψ x)*‖err x‖^2) ≤
        Real.exp (2*τ*a)*(∫ x, ‖err x‖^2) := by
      rw [← integral_const_mul]
      apply integral_mono (hee τ) (hei.const_mul _)
      intro x
      by_cases hx : x ∈ Function.support err
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (herror x hx) (by positivity))) (sq_nonneg ‖err x‖)
      · simp only [not_ne_iff.mp hx,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,le_refl]
    have hh := (mul_le_mul_of_nonneg_left hi (pow_nonneg ht 3)).trans
      ((hterminal τ ((le_max_left _ _).trans hτ)).trans (mul_le_mul_of_nonneg_left he hC))
    nlinarith only [hh]
  have hae : w =ᵐ[volume.restrict K] 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖w x‖) hwi).mp hm
    filter_upwards [hh] with x hx
    have hz : ‖w x‖=0 := by simpa only [Pi.zero_apply,sq_eq_zero_iff] using hx
    exact norm_eq_zero.mp hz
  have hopen : EqOn w 0 (interior K) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hae)
      isOpen_interior (hw.mono interior_subset) continuousOn_const
  exact ⟨hwi,hei,hm,hae,hopen⟩
end IndexTheory.Index.WeightedVanishing
#lint- only unusedArguments simpNF synTaut
