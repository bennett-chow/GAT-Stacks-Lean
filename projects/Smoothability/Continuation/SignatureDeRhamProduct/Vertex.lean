import Continuation.SignatureDeRhamProduct.Functionals
import Continuation.SignatureDeRhamCone.Cone

/-! Positive-degree and degree-zero contraction at the actual simplex vertex. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

theorem contDiff_coneOp_zero {n p : ℕ} {A : MF n (p + 1)} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (coneOp 0 A) := by
  rw [← contDiffOn_univ] at hA ⊢
  exact contDiffOn_coneOp isOpen_univ (starConvex_univ 0) hA

theorem extDeriv_coneOp_zero {n p : ℕ} {A : MF n (p + 1)} (hA : ContDiff ℝ ∞ A)
    (x : Fin n → ℝ) : extDeriv (coneOp 0 A) x + coneOp 0 (extDeriv A) x = A x :=
  extDeriv_coneOp_add_coneOp_extDeriv isOpen_univ (starConvex_univ 0)
    ((hA.of_le (by simp)).contDiffOn) (Set.mem_univ x)

theorem extDeriv_const_zero_form {n : ℕ} (c : (Fin n → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) :
    extDeriv (fun _ : Fin n → ℝ => c) = 0 := by
  funext x
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

/-- For a `0`-form, the cone operator inverts `d` up to the value at the apex. -/
theorem coneOp_extDeriv_zero_form {n : ℕ} {f : MF n 0} (hf : ContDiff ℝ ∞ f)
    (x : Fin n → ℝ) : coneOp 0 (extDeriv f) x = f x - f 0 := by
  ext w
  have hdiff : ∀ y, DifferentiableAt ℝ (fun z => f z w) y := fun y =>
    ((ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ w).differentiable.comp
      (hf.differentiable (by simp))) y
  have hint : ∀ t : ℝ, ((t ^ 0 • (extDeriv f (0 + t • (x - 0))).curryLeft (x - 0)) w) =
      fderiv ℝ (fun z => f z w) (t • x) x := by
    intro t
    rw [zero_add, sub_zero, pow_zero, one_smul,
      ContinuousAlternatingMap.curryLeft_apply_apply,
      extDeriv_apply ((hf.differentiable (by simp)) _), Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
    congr 2
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s • x) w)
      (fderiv ℝ (fun z => f z w) (t • x) x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t h1
  have hγ : Continuous fun t : ℝ => (0 : Fin n → ℝ) + t • (x - 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Continuous fun t : ℝ => t ^ 0 • (extDeriv f (0 + t • (x - 0))).curryLeft (x - 0) :=
    (continuous_id.pow 0).smul (((insertLeftCLM (x - 0) 0).continuous.comp
      ((contDiff_extDeriv_model hf).continuous.comp hγ)).congr
      fun _ => insertLeftCLM_apply _ _ _)
  rw [coneOp_apply, ← ContinuousAlternatingMap.apply_apply (𝕜 := ℝ),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable 0 1)]
  simp only [ContinuousAlternatingMap.apply_apply, hint]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((continuous_iff_continuousAt.2 fun t => ?_).intervalIntegrable 0 1)]
  · simp
  · have := hcont.continuousAt (x := t)
    exact ((ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ w).continuous.continuousAt.comp
      this).congr (Filter.Eventually.of_forall fun s => hint s)

theorem coneOp_zero_add {n p : ℕ} {A A' : MF n (p + 1)} (hA : ContDiff ℝ ∞ A)
    (hA' : ContDiff ℝ ∞ A') : coneOp 0 (A + A') = coneOp 0 A + coneOp 0 A' := by
  funext x
  have hγ : Continuous fun t : ℝ => (0 : Fin n → ℝ) + t • (x - 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : ∀ {B : MF n (p + 1)}, ContDiff ℝ ∞ B → Continuous fun t : ℝ =>
      t ^ p • (B (0 + t • (x - 0))).curryLeft (x - 0) := fun {B} hB =>
    (continuous_id.pow p).smul (((insertLeftCLM (x - 0) p).continuous.comp
      (hB.continuous.comp hγ)).congr fun _ => insertLeftCLM_apply _ _ _)
  rw [Pi.add_apply, coneOp_apply, coneOp_apply, coneOp_apply,
    ← intervalIntegral.integral_add ((hc hA).intervalIntegrable 0 1)
      ((hc hA').intervalIntegrable 0 1)]
  congr 1
  funext t
  simp only [Pi.add_apply, ← insertLeftCLM_apply, map_add, smul_add]

theorem coneOp_zero_eqOn {n p : ℕ} {A A' : MF n (p + 1)}
    (h : Set.EqOn A A' (stdSimplexAff n)) :
    Set.EqOn (coneOp 0 A) (coneOp 0 A') (stdSimplexAff n) := by
  intro x hx
  rw [coneOp_apply, coneOp_apply]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hmem : (0 : Fin n → ℝ) + t • (x - 0) ∈ stdSimplexAff n := by
    rw [zero_add, sub_zero]
    exact (convex_stdSimplexAff n).smul_mem_of_zero_mem (zero_mem_stdSimplexAff n) hx ht
  simp only [h hmem]

/-- The wedge product of two `0`-forms is the product. -/
theorem wedge_zero_zero_apply {n : ℕ} (a b : (Fin n → ℝ) [⋀^Fin 0]→L[ℝ] ℝ)
    (v : Fin (0 + 0) → (Fin n → ℝ)) :
    (a ∧[ℝ] b) v = a (fun i => i.elim0) * b (fun i => i.elim0) := by
  rw [ContinuousAlternatingMap.wedge_product_eq_alternatization,
    MultilinearMap.alternatization_apply,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 + 0)))
      (fun σ _ hσ => absurd (Equiv.ext fun i => (Nat.not_lt_zero _ i.2).elim) hσ) (by simp)]
  simp only [Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_smul, Equiv.Perm.sign_one,
    MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    ContinuousAlternatingMap.tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · exact congrArg a (Subsingleton.elim _ _)
  · exact congrArg b (Subsingleton.elim _ _)

end IndexTheory.DeRham
