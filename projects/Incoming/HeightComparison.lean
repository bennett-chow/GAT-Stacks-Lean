/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import MixedWeightInputs

/-! # A logarithmic majorant at the smoothing scale -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal

namespace MMPCheck.Projective

/-- Apply concavity to the two numbers δ⁻¹ and 1 with the actual
smoothing weight. The ratio inside the logarithm is exact. -/
theorem height_comparison : HeightComparison := by
  intro δ hd t ht
  have hδ := hd.1
  have hp : 0 < δ + t := by positivity
  have hl := neg_pos.mpr (Real.log_neg hd.1 hd.2)
  have ho : 0 < 1 + t := by positivity
  constructor
  · have he : δ / (δ + t) + t / (δ + t) = 1 := by rw [← add_div, div_self hp.ne']
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (inv_pos.mpr hδ)
      (show (0 : ℝ) < 1 by norm_num) (div_nonneg hδ.le hp.le) (div_nonneg ht hp.le) he
    have val : δ / (δ + t) * δ⁻¹ + t / (δ + t) * 1 = (1 + t) / (δ + t) := by
      field_simp
    simp only [smul_eq_mul, val, Real.log_one, mul_zero, add_zero, Real.log_inv,
      Real.log_div ho.ne' hp.ne'] at h
    exact (le_div_iff₀ hl).mpr h
  · have le := Real.log_le_log (mul_pos ho hδ)
      (show (1 + t) * δ ≤ δ + t by nlinarith [hd.2])
    rw [Real.log_mul ho.ne' hδ.ne'] at le
    rw [div_le_iff₀ hl, one_mul, sectionHeight]
    linarith

private theorem height_exhausts {X : Type*} [MeasurableSpace X]
    {t : X → ℝ} {δ : ℕ → ℝ} (mt : Measurable t) (ht : ∀ x, 0 ≤ t x)
    (hd : ∀ j, δ j ∈ Ioo (0 : ℝ) 1) (small : Tendsto δ atTop (𝓝 0)) :
    ExhaustsMass {x | t x = 0}
      (fun j x => sectionHeight (δ j) (t x) / (-Real.log (δ j))) := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · exact ((measurable_const.add mt).log.sub (measurable_const.add mt).log).div_const _
  · intro j x
    obtain ⟨lo, hi⟩ := height_comparison _ (hd j) _ (ht x)
    rw [Real.norm_eq_abs, abs_of_nonneg ((div_nonneg (hd j).1.le
      (add_nonneg (hd j).1.le (ht x))).trans lo)]
    exact hi
  · intro x
    by_cases hx : t x = 0
    · rw [indicator_of_mem (show x ∈ {y | t y = 0} from hx), Pi.one_apply]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
      simp only [hx, sectionHeight, add_zero, log_one, zero_sub,
        div_self (neg_pos.mpr (log_neg (hd j).1 (hd j).2)).ne']
    · rw [indicator_of_notMem (show x ∉ {y | t y = 0} from hx)]
      have h0 : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨small, Eventually.of_forall fun j => (hd j).1⟩
      have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)
      have hnum : Tendsto (fun j => sectionHeight (δ j) (t x)) atTop
          (𝓝 (Real.log (1 + t x) - Real.log (0 + t x))) :=
        tendsto_const_nhds.sub ((small.add_const (t x)).log (by simpa using hx))
      exact hnum.div_atTop hl

/-- A single telescoping estimate at each j suffices. Convergence is only
taken against the fixed background measure. -/
theorem mixed_weight {X : Type*} [MeasurableSpace X] (t : X → ℝ) (δ : ℕ → ℝ)
    (ν : Measure X) [IsFiniteMeasure ν] (P : ℕ → ℕ → Measure X) (d : ℕ) :
    MixedWeight t δ ν P d := by
  intro mt ht null hd small fin C A base step
  let H (j : ℕ) := -Real.log (δ j)
  let ψ (j : ℕ) (x : X) := sectionHeight (δ j) (t x) / H j
  have pos (j : ℕ) : 0 < H j := neg_pos.mpr (Real.log_neg (hd j).1 (hd j).2)
  have high : Tendsto H atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨small, Eventually.of_forall fun j => (hd j).1⟩))
  have hs : ExhaustsMass {x | t x = 0} ψ := height_exhausts mt ht hd small
  have nonneg (j : ℕ) (x : X) : 0 ≤ δ j / (δ j + t x) :=
    div_nonneg (hd j).1.le (add_nonneg (hd j).1.le (ht x))
  have le (j : ℕ) (x : X) : δ j / (δ j + t x) ≤ ψ j x :=
    (height_comparison _ (hd j) _ (ht x)).1
  let ρ := C • ν
  have bv (j : ℕ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (ψ j) μ :=
    (integrable_const (1 : ℝ)).mono' (hs.measurable j).aestronglyMeasurable
      (Eventually.of_forall (hs.bound j))
  have limit : Tendsto (fun j => ∫ x, ψ j x ∂ρ) atTop (𝓝 0) := by
    have hm : ρ.real {x | t x = 0} = 0 := by
      simp [measureReal_def, ρ, Measure.smul_apply, null]
    rw [← hm]
    exact hs.tendsto (measurableSet_eq_fun mt measurable_const) ρ
  have upper := limit.add ((tendsto_const_nhds (x := (d : ℝ) * A)).div_atTop high)
  rw [zero_add] at upper
  refine squeeze_zero (fun j => integral_nonneg (nonneg j)) ?_ upper
  intro j
  let := fin j
  have lift (i : ℕ) (hi : i ≤ d) :
      (∫ x, ψ j x ∂P j i) ≤ (∫ x, ψ j x ∂ρ) + i * A / H j := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_div, add_zero]
      exact integral_mono_measure (base j) (Eventually.of_forall fun x =>
        (nonneg j x).trans (le j x)) (bv j ρ)
    | succ i ih =>
      have inc : (∫ x, ψ j x ∂P j (i+1)) - (∫ x, ψ j x ∂P j i) ≤ A / H j := by
        unfold ψ
        rw [integral_div, integral_div, ← sub_div]
        exact div_le_div_of_nonneg_right (step j i hi) (pos j).le
      rw [Nat.cast_succ, add_mul, one_mul, add_div, ← add_assoc]
      exact (sub_le_iff_le_add'.mp inc).trans
        (add_le_add_left (ih (Nat.le_of_succ_le hi)) _)
  have int : Integrable (fun x => δ j / (δ j + t x)) (P j d) :=
    (bv j _).mono' (measurable_const.div (measurable_const.add mt)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (nonneg j x)]
        exact le j x)
  exact (integral_mono int (bv j _) (le j)).trans (lift d le_rfl)

end MMPCheck.Projective
end
