import IndexTheory.DeRham.StandardSimplex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Fubini and the fundamental theorem of calculus on the standard simplex

The integral over the standard `(k+1)`-simplex of the partial derivative `∂_j g` equals the
integral over the standard `k`-simplex of `g` on the slanted face minus `g` on the coordinate
face `x_j = 0`. The proof splits off the coordinate `j`, applies Fubini, and uses the
fundamental theorem of calculus on each segment `t ∈ [0, 1 - ∑ y]`.
-/

noncomputable section
open MeasureTheory Set

namespace IndexTheory.DeRham

theorem isClosed_stdSimplexAff (k : ℕ) : IsClosed (stdSimplexAff k) := by
  have h1 : IsClosed {x : Fin k → ℝ | ∀ i, 0 ≤ x i} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin k → ℝ | ∑ i, x i ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have h : stdSimplexAff k = {x : Fin k → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1} := rfl
  rw [h]
  exact h1.inter h2

theorem stdSimplexAff_subset_Icc (k : ℕ) : stdSimplexAff k ⊆ Icc 0 1 := by
  intro x hx
  refine ⟨Pi.le_def.2 fun i => hx.1 i, Pi.le_def.2 fun i => ?_⟩
  calc x i ≤ ∑ m, x m := Finset.single_le_sum (fun m _ => hx.1 m) (Finset.mem_univ i)
    _ ≤ 1 := hx.2

theorem isCompact_stdSimplexAff (k : ℕ) : IsCompact (stdSimplexAff k) :=
  isCompact_Icc.of_isClosed_subset (isClosed_stdSimplexAff k) (stdSimplexAff_subset_Icc k)

theorem measurableSet_stdSimplexAff (k : ℕ) : MeasurableSet (stdSimplexAff k) :=
  (isClosed_stdSimplexAff k).measurableSet

/-- Slicing the standard `(k+1)`-simplex along the coordinate `j`. -/
theorem insertNth_mem_stdSimplexAff_iff {k : ℕ} (j : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) :
    (Fin.insertNth j t y : Fin (k + 1) → ℝ) ∈ stdSimplexAff (k + 1) ↔
      y ∈ stdSimplexAff k ∧ t ∈ Icc 0 (1 - ∑ m, y m) := by
  simp only [stdSimplexAff, mem_ofPred_eq, mem_Icc, Fin.forall_iff_succAbove j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_insertNth]
  constructor
  · rintro ⟨⟨ht, hy⟩, hs⟩
    exact ⟨⟨hy, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hy, -⟩, ht, hs⟩
    exact ⟨⟨ht, hy⟩, by linarith⟩

theorem hasDerivAt_insertNth {k : ℕ} (j : Fin (k + 1)) (y : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Fin.insertNth j s y : Fin (k + 1) → ℝ)) (Pi.single j 1) t := by
  have h : (fun s : ℝ => (Fin.insertNth j s y : Fin (k + 1) → ℝ)) =
      fun s => Fin.insertNth j 0 y + s • Pi.single j 1 := by
    funext s i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · simp
    · simp
  rw [h]
  exact (((hasDerivAt_id t).smul_const (Pi.single j 1 : Fin (k + 1) → ℝ)).const_add _).congr_deriv
    (one_smul ℝ _)

/-- The fundamental theorem of calculus along the coordinate `j`. -/
theorem integral_Icc_fderiv_insertNth {k : ℕ} (j : Fin (k + 1)) {U : Set (Fin (k + 1) → ℝ)}
    (hU : IsOpen U) {g : (Fin (k + 1) → ℝ) → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {y : Fin k → ℝ} {a : ℝ} (ha : 0 ≤ a) (hsub : ∀ t ∈ Icc 0 a, Fin.insertNth j t y ∈ U) :
    ∫ t in Icc 0 a, fderiv ℝ g (Fin.insertNth j t y) (Pi.single j 1) =
      g (Fin.insertNth j a y) - g (Fin.insertNth j 0 y) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hder : ∀ t ∈ uIcc 0 a, HasDerivAt (fun s => g (Fin.insertNth j s y))
      (fderiv ℝ g (Fin.insertNth j t y) (Pi.single j 1)) t := by
    intro t ht
    rw [uIcc_of_le ha] at ht
    have hx : U ∈ nhds (Fin.insertNth j t y : Fin (k + 1) → ℝ) := hU.mem_nhds (hsub t ht)
    have hd : DifferentiableAt ℝ g (Fin.insertNth j t y) :=
      (hg.differentiableOn one_ne_zero).differentiableAt hx
    exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth j y t)
  have hint : IntervalIntegrable (fun t => fderiv ℝ g (Fin.insertNth j t y) (Pi.single j 1))
      volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    have hc : ContinuousOn (fun t : ℝ => (Fin.insertNth j t y : Fin (k + 1) → ℝ)) (Icc 0 a) :=
      fun t _ => (hasDerivAt_insertNth j y t).continuousAt.continuousWithinAt
    have hF : ContinuousOn (fun x => fderiv ℝ g x (Pi.single j 1)) U :=
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    exact hF.comp hc hsub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint

theorem slantCoord_mem_stdSimplexAff {k : ℕ} (j : Fin (k + 1)) {y : Fin k → ℝ}
    (hy : y ∈ stdSimplexAff k) : slantCoord j y ∈ stdSimplexAff (k + 1) :=
  (insertNth_mem_stdSimplexAff_iff j _ y).2 ⟨hy, sub_nonneg.2 hy.2, le_rfl⟩

theorem zeroCoord_mem_stdSimplexAff {k : ℕ} (j : Fin (k + 1)) {y : Fin k → ℝ}
    (hy : y ∈ stdSimplexAff k) : zeroCoord j y ∈ stdSimplexAff (k + 1) :=
  (insertNth_mem_stdSimplexAff_iff j _ y).2 ⟨hy, le_rfl, sub_nonneg.2 hy.2⟩

theorem continuous_slantCoord {k : ℕ} (j : Fin (k + 1)) : Continuous (slantCoord (k := k) j) := by
  have h1 : Continuous fun y : Fin k → ℝ => 1 - ∑ m, y m :=
    continuous_const.sub (continuous_finsetSum _ fun m _ => continuous_apply m)
  show Continuous fun y : Fin k → ℝ => (Fin.insertNth j (1 - ∑ m, y m) y : Fin (k + 1) → ℝ)
  exact h1.finInsertNth j continuous_id

theorem continuous_zeroCoord {k : ℕ} (j : Fin (k + 1)) : Continuous (zeroCoord (k := k) j) :=
  continuous_const.finInsertNth j continuous_id

/-- The inner integral along the coordinate `j`, as a function of the remaining coordinates. -/
theorem integral_indicator_insertNth {k : ℕ} (j : Fin (k + 1)) {U : Set (Fin (k + 1) → ℝ)}
    (hU : IsOpen U) (hΔ : stdSimplexAff (k + 1) ⊆ U) {g : (Fin (k + 1) → ℝ) → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (y : Fin k → ℝ) :
    ∫ t, (stdSimplexAff (k + 1)).indicator (fun x => fderiv ℝ g x (Pi.single j 1))
        (Fin.insertNth j t y) =
      (stdSimplexAff k).indicator (fun y => g (slantCoord j y) - g (zeroCoord j y)) y := by
  by_cases hy : y ∈ stdSimplexAff k
  · rw [indicator_of_mem hy]
    have h : (fun t => (stdSimplexAff (k + 1)).indicator (fun x => fderiv ℝ g x (Pi.single j 1))
        (Fin.insertNth j t y)) =
        (Icc 0 (1 - ∑ m, y m)).indicator
          (fun t => fderiv ℝ g (Fin.insertNth j t y) (Pi.single j 1)) := by
      funext t
      simp only [indicator, insertNth_mem_stdSimplexAff_iff, hy, true_and]
    rw [h, integral_indicator measurableSet_Icc]
    exact integral_Icc_fderiv_insertNth j hU hg (sub_nonneg.2 hy.2)
      (fun t ht => hΔ ((insertNth_mem_stdSimplexAff_iff j t y).2 ⟨hy, ht⟩))
  · rw [indicator_of_notMem hy]
    have h : (fun t => (stdSimplexAff (k + 1)).indicator (fun x => fderiv ℝ g x (Pi.single j 1))
        (Fin.insertNth j t y)) = fun _ => 0 := by
      funext t
      exact indicator_of_notMem (fun h => hy ((insertNth_mem_stdSimplexAff_iff j t y).1 h).1) _
    rw [h, integral_zero]

theorem integral_stdSimplexAff_fderiv_coord {k : ℕ} (j : Fin (k + 1))
    {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U) (hΔ : stdSimplexAff (k + 1) ⊆ U)
    {g : (Fin (k + 1) → ℝ) → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    ∫ x in stdSimplexAff (k + 1), fderiv ℝ g x (Pi.single j 1) =
      (∫ y in stdSimplexAff k, g (slantCoord j y)) - ∫ y in stdSimplexAff k, g (zeroCoord j y) := by
  set F : (Fin (k + 1) → ℝ) → ℝ := fun x => fderiv ℝ g x (Pi.single j 1)
  have hFc : ContinuousOn F U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hFi : IntegrableOn F (stdSimplexAff (k + 1)) :=
    (hFc.mono hΔ).integrableOn_compact (isCompact_stdSimplexAff _)
  set e : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have hem : MeasurePreserving e (volume : Measure (ℝ × (Fin k → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm _
  set G := (stdSimplexAff (k + 1)).indicator F
  have hGi : Integrable (fun p => G (e p)) (volume : Measure (ℝ × (Fin k → ℝ))) :=
    (hem.integrable_comp_emb e.measurableEmbedding).2
      ((integrable_indicator_iff (measurableSet_stdSimplexAff _)).2 hFi)
  have step1 : ∫ x in stdSimplexAff (k + 1), F x = ∫ p, G (e p) := by
    rw [← integral_indicator (measurableSet_stdSimplexAff _), hem.integral_comp']
  have step2 : ∫ p, G (e p) = ∫ y, ∫ t, G (e (t, y)) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_symm _ hGi
  have step3 : ∀ y : Fin k → ℝ, ∫ t, G (e (t, y)) =
      (stdSimplexAff k).indicator (fun y => g (slantCoord j y) - g (zeroCoord j y)) y :=
    fun y => integral_indicator_insertNth j hU hΔ hg y
  have hi1 : IntegrableOn (fun y => g (slantCoord j y)) (stdSimplexAff k) :=
    (hg.continuousOn.comp (continuous_slantCoord j).continuousOn
      (fun y hy => hΔ (slantCoord_mem_stdSimplexAff j hy))).integrableOn_compact
      (isCompact_stdSimplexAff k)
  have hi2 : IntegrableOn (fun y => g (zeroCoord j y)) (stdSimplexAff k) :=
    (hg.continuousOn.comp (continuous_zeroCoord j).continuousOn
      (fun y hy => hΔ (zeroCoord_mem_stdSimplexAff j hy))).integrableOn_compact
      (isCompact_stdSimplexAff k)
  rw [step1, step2, funext step3, integral_indicator (measurableSet_stdSimplexAff k),
    integral_sub hi1 hi2]

end IndexTheory.DeRham
