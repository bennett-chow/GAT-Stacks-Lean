/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.KernelChain
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Kernel chains as actual finite product-space integrals

The endpoints are inserted into the original finite tuple of intermediate
vertices. Tonelli identifies its product-measure integral with the recursive
density, with the same measure at each vertex.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- The actual product of n+1 factors along the tuple with endpoints x and y. -/
def kernelChainProduct (F : ℕ → X → X → ℝ≥0∞) (n : ℕ) (x y : X) (v : Fin n → X) : ℝ≥0∞ :=
  let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
  ∏ i : Fin (n + 1), F i.val (z i.castSucc) (z i.succ)

omit [MeasurableSpace X] in
/-- A chain without intermediate vertices consists of its original one factor. -/
@[simp]
theorem kernelChainProduct_zero (F : ℕ → X → X → ℝ≥0∞) (x y : X) (v : Fin 0 → X) :
    kernelChainProduct F 0 x y v = F 0 x y := by
  have hy : (Fin.snoc v y : Fin 1 → X) 0 = y := by
    change (Fin.snoc v y : Fin 1 → X) (Fin.last 0) = y
    rw [Fin.snoc_last]
  simpa [kernelChainProduct] using congrArg (F 0 x) hy

omit [MeasurableSpace X] in
/-- Splitting the first intermediate vertex retains the actual remaining tuple. -/
theorem kernelChainProduct_cons (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (x y z : X) (v : Fin n → X) :
    kernelChainProduct F (n + 1) x y (Fin.cons z v) =
      F 0 x z * kernelChainProduct (fun i => F (i + 1)) n z y v := by
  simp [kernelChainProduct, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]

/-- The finite product is measurable in its actual intermediate vertices. -/
theorem measurable_kernelChainProduct (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i))) (x y : X) :
    Measurable (kernelChainProduct F n x y) := by
  have hv : Measurable (fun v : Fin n → X =>
      (Fin.cons x (Fin.snoc v y) : Fin (n + 2) → X)) := by
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin n → X => x))
    · simp only [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using
          (measurable_const : Measurable (fun _ : Fin n → X => y))
      · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply i :
          Measurable (fun v : Fin n → X => v i))
  apply Finset.measurable_prod
  intro i _
  exact (hF i.val (Nat.le_of_lt_succ i.isLt)).comp
    (((measurable_pi_apply i.castSucc).comp hv).prodMk
      ((measurable_pi_apply i.succ).comp hv))

/-- Tonelli identifies the actual finite product-measure integral with the
iterated kernel density. The n=0 product measure has total mass one. -/
theorem lintegral_kernelChainProduct (μ : ℕ → Measure X) [∀ i, SigmaFinite (μ i)]
    (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i))) (x y : X) :
    (∫⁻ v : Fin n → X, kernelChainProduct F n x y v
      ∂Measure.pi (fun i : Fin n => μ (i.val + 1))) = kernelChainDensity μ F n x y := by
  induction n generalizing μ F x with
  | zero => simp [kernelChainProduct_zero, kernelChainDensity]
  | succ n ih =>
    let Ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have hp := measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) => μ (i.val + 1)) 0
    have hm := (measurable_kernelChainProduct F (n + 1) hF x y).comp Ψ.symm.measurable
    rw [← hp.symm.lintegral_comp_emb Ψ.symm.measurableEmbedding
      (kernelChainProduct F (n + 1) x y)]
    change (∫⁻ p : X × (Fin n → X), (kernelChainProduct F (n + 1) x y ∘ Ψ.symm) p
      ∂(μ 1).prod (Measure.pi (fun i : Fin n => μ (i.val + 1 + 1)))) = _
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [Function.comp_apply, Ψ, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero]
    change (∫⁻ z, ∫⁻ v : Fin n → X, kernelChainProduct F (n + 1) x y (Fin.cons z v)
      ∂Measure.pi (fun i : Fin n => μ (i.val + 1 + 1)) ∂μ 1) = _
    change _ = ∫⁻ z, F 0 x z *
      kernelChainDensity (fun i => μ (i + 1)) (fun i => F (i + 1)) n z y ∂μ 1
    apply lintegral_congr
    intro z
    simp_rw [kernelChainProduct_cons]
    rw [lintegral_const_mul _ (measurable_kernelChainProduct (fun i => F (i + 1)) n
      (fun i hi => hF (i + 1) (Nat.succ_le_succ hi)) z y)]
    rw [ih (fun i => μ (i + 1)) (fun i => F (i + 1))
      (fun i hi => hF (i + 1) (Nat.succ_le_succ hi)) z]

omit [MeasurableSpace X] in
/-- Replacing one factor by one is exactly the finite product with that edge erased. -/
theorem kernelChainProduct_update_one (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (x y : X) (v : Fin n → X) (j : Fin (n + 1)) :
    kernelChainProduct (Function.update F j.val (fun _ _ => 1)) n x y v =
      let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
      ∏ i ∈ Finset.univ.erase j, F i.val (z i.castSucc) (z i.succ) := by
  let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
  let G := fun i : Fin (n + 1) =>
    Function.update F j.val (fun _ _ => 1) i.val (z i.castSucc) (z i.succ)
  change (∏ i, G i) = _
  rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ j)]
  have hj : G j = 1 := by simp only [G, Function.update_self]
  rw [hj, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  have hij : i.val ≠ j.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  simp only [G, Function.update_of_ne hij, z]

/-- The original finite product-space integral of the broken chain is at
most A^n. Only the row and column bounds actually used by the chain are assumed. -/
theorem lintegral_kernelChainProduct_update_one_le
    (μ : ℕ → Measure X) [∀ i, SigmaFinite (μ i)]
    (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i)))
    (A : ℝ≥0∞) (hrow : ∀ i < n, ∀ x, ∫⁻ y, F i x y ∂μ (i + 1) ≤ A)
    (hcol : ∀ i, 0 < i → i ≤ n → ∀ y, ∫⁻ x, F i x y ∂μ i ≤ A)
    (j : ℕ) (hj : j ≤ n) (x y : X) :
    (∫⁻ v : Fin n → X, kernelChainProduct (Function.update F j (fun _ _ => 1)) n x y v
      ∂Measure.pi (fun i : Fin n => μ (i.val + 1))) ≤ A ^ n := by
  have hFu : ∀ i ≤ n, Measurable (Function.uncurry (Function.update F j (fun _ _ => 1) i)) := by
    intro i hi
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self, Function.uncurry_def] using
        (measurable_const : Measurable (fun _ : X × X => (1 : ℝ≥0∞)))
    · simpa only [Function.update_of_ne hij] using hF i hi
  rw [lintegral_kernelChainProduct μ _ n hFu x y]
  exact kernelChainDensity_update_one_le μ F n hF A hrow hcol j hj x y

end MeasureTheory
