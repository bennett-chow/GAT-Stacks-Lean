/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.SignedGaussianChain
import RicciFlow.Analysis.IntegralKernel.FiniteResolvent

/-!
# The actual finite products underlying recursive residual iterates

The signed finite product is identified with the original Bochner integral
iteration. Every product integrability claim follows from the residual bound.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped ENNReal BigOperators
namespace HeatKernel

/-- The zero-variable signed chain is its original single factor. -/
@[simp]
theorem realKernelChainProduct_zero {X : Type*} (F : ℕ → X → X → ℝ)
    (x y : X) (v : Fin 0 → X) : realKernelChainProduct F 0 x y v = F 0 x y := by
  have hy : (Fin.snoc v y : Fin 1 → X) 0 = y := by
    change (Fin.snoc v y : Fin 1 → X) (Fin.last 0) = y
    rw [Fin.snoc_last]
  simpa [realKernelChainProduct] using congrArg (F 0 x) hy

/-- Splitting the first intermediate vertex retains the actual signed tail product. -/
theorem realKernelChainProduct_cons {X : Type*} (F : ℕ → X → X → ℝ) (n : ℕ)
    (x y z : X) (v : Fin n → X) :
    realKernelChainProduct F (n + 1) x y (Fin.cons z v) =
      F 0 x z * realKernelChainProduct (fun i => F (i + 1)) n z y v := by
  simp [realKernelChainProduct, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]

/-- A bounded residual gives a uniform bound on every actual finite product. -/
theorem norm_realKernelChainProduct_const_le {X : Type*} (E : X → X → ℝ)
    {A : ℝ} (hbound : ∀ x y, ‖E x y‖ ≤ A) (n : ℕ) (x y : X) (v : Fin n → X) :
    ‖realKernelChainProduct (fun _ => E) n x y v‖ ≤ A ^ (n + 1) := by
  unfold realKernelChainProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : Fin (n + 1), A := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hbound _ _)
    _ = _ := by simp

/-- Every actual finite product of bounded measurable residual factors is
integrable against the original finite intermediate measure. -/
theorem integrable_realKernelChainProduct_of_bounded {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E : X → X → ℝ)
    (hE : Measurable (Function.uncurry E)) {A : ℝ}
    (hbound : ∀ x y, ‖E x y‖ ≤ A) (n : ℕ) (x y : X) :
    Integrable (realKernelChainProduct (fun _ => E) n x y)
      (Measure.pi (fun _ : Fin n => ν)) := by
  apply (integrable_const (A ^ (n + 1))).mono'
    (measurable_realKernelChainProduct (fun _ => E) n (fun _ _ => hE) x y).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_realKernelChainProduct_const_le E hbound n x y)

/-- Fubini identifies the actual finite signed residual product with the
original recursive Bochner iterate, with exactly n intermediate vertices. -/
theorem integral_realKernelChainProduct_eq_leftKernelIterate
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (E : X → X → ℝ) (hE : Measurable (Function.uncurry E))
    {A : ℝ} (hbound : ∀ x y, ‖E x y‖ ≤ A)
    (n : ℕ) (x y : X) :
    (∫ v : Fin n → X, realKernelChainProduct (fun _ => E) n x y v
      ∂Measure.pi (fun _ : Fin n => ν)) = leftKernelIterate ν E n x y := by
  induction n generalizing x with
  | zero =>
    rw [Measure.pi_of_empty]
    simp [leftKernelIterate]
  | succ n ih =>
    let Ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    have hfi := integrable_realKernelChainProduct_of_bounded ν E hE hbound (n + 1) x y
    have hprod := (hp.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hfi
    rw [← hp.symm.integral_comp Ψ.symm.measurableEmbedding
      (realKernelChainProduct (fun _ => E) (n + 1) x y)]
    change (∫ p : X × (Fin n → X),
      (realKernelChainProduct (fun _ => E) (n + 1) x y ∘ Ψ.symm) p
        ∂ν.prod (Measure.pi (fun _ : Fin n => ν))) = _
    rw [integral_prod _ hprod]
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero]
    change (∫ z, ∫ v : Fin n → X,
      realKernelChainProduct (fun _ => E) (n + 1) x y (Fin.cons z v)
        ∂Measure.pi (fun _ : Fin n => ν) ∂ν) = _
    change _ = ∫ z, E x z * leftKernelIterate ν E n z y ∂ν
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    simp_rw [realKernelChainProduct_cons]
    rw [integral_const_mul, ih z]

/-- A merely integrable seed row followed by bounded measurable residuals gives
genuine product and convolution integrability and the exact original iterate.
The seed does not need a global pointwise bound. -/
theorem integrable_seededChain_and_integral_eq
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (P E : X → X → ℝ) (hP : Measurable (Function.uncurry P))
    (hE : Measurable (Function.uncurry E)) {A : ℝ}
    (hbound : ∀ x y, ‖E x y‖ ≤ A) (n : ℕ) (x y : X) (hPx : Integrable (P x) ν) :
    Integrable (realKernelChainProduct (Function.update (fun _ => E) 0 P) (n + 1) x y)
      (Measure.pi (fun _ : Fin (n + 1) => ν)) ∧
    Integrable (fun z => P x z * leftKernelIterate ν E n z y) ν ∧
    (∫ v : Fin (n + 1) → X,
      realKernelChainProduct (Function.update (fun _ => E) 0 P) (n + 1) x y v
        ∂Measure.pi (fun _ : Fin (n + 1) => ν)) =
      ∫ z, P x z * leftKernelIterate ν E n z y ∂ν := by
  let F := Function.update (fun _ : ℕ => E) 0 P
  let f := realKernelChainProduct F (n + 1) x y
  let Ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) := by
    by_cases hi : i = 0
    · subst i
      exact hP
    · simpa only [F, Function.update_of_ne hi] using hE
  have hfm : Measurable f := measurable_realKernelChainProduct F (n + 1) (fun i _ => hFm i) x y
  have htail : (fun i => F (i + 1)) = (fun _ => E) := by
    funext i
    exact Function.update_of_ne (Nat.succ_ne_zero i) _ _
  have hsplit (z : X) (v : Fin n → X) : f (Fin.cons z v) =
      P x z * realKernelChainProduct (fun _ => E) n z y v := by
    dsimp only [f]
    rw [realKernelChainProduct_cons, htail]
    rfl
  have hprod : Integrable (f ∘ Ψ.symm) (ν.prod (Measure.pi (fun _ : Fin n => ν))) := by
    apply ((hPx.norm.mul_const (A ^ (n + 1))).comp_fst
      (Measure.pi (fun _ : Fin n => ν))).mono'
      (hfm.comp Ψ.symm.measurable).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    simp only [Function.comp_apply, Ψ, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero]
    change ‖f (Fin.cons p.1 p.2)‖ ≤ ‖P x p.1‖ * A ^ (n + 1)
    rw [hsplit, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_realKernelChainProduct_const_le E hbound n p.1 y p.2) (norm_nonneg _)
  have heq : (fun z => ∫ v : Fin n → X, (f ∘ Ψ.symm) (z, v)
      ∂Measure.pi (fun _ : Fin n => ν)) =
      (fun z => P x z * leftKernelIterate ν E n z y) := by
    funext z
    simp only [Function.comp_apply, Ψ, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero]
    change (∫ v : Fin n → X, f (Fin.cons z v) ∂Measure.pi (fun _ : Fin n => ν)) = _
    simp_rw [hsplit]
    rw [integral_const_mul, integral_realKernelChainProduct_eq_leftKernelIterate ν E hE hbound]
  refine ⟨(hp.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mp hprod,
    heq ▸ hprod.integral_prod_left, ?_⟩
  rw [← hp.symm.integral_comp Ψ.symm.measurableEmbedding f]
  change (∫ p : X × (Fin n → X), (f ∘ Ψ.symm) p
    ∂ν.prod (Measure.pi (fun _ : Fin n => ν))) = _
  rw [integral_prod _ hprod]
  exact congrArg (fun k : X → ℝ => ∫ z, k z ∂ν) heq

end HeatKernel
