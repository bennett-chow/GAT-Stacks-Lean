/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.List.FinRange

/-!
# Symmetry of actual finite Frechet jets

Schwarz symmetry at order two propagates through finite lists of directional
derivatives. Thus the actual nth Frechet derivative of a real Cn function
is invariant under every permutation, without analytic or smooth input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace FiniteJetSymmetry
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated ordinary directional differentiation along a finite list. -/
def directionalList : List E → (E → F) → E → F
  | [], f => f
  | v :: l, f => fun x => fderiv ℝ (directionalList l f) x v

/-- A list of length l consumes exactly l derivatives. -/
theorem contDiffOn_directionalList {U : Set E} (hU : IsOpen U)
    (l : List E) {f : E → F} (n : ℕ)
    (hf : ContDiffOn ℝ (l.length + n : ℕ) f U) :
    ContDiffOn ℝ n (directionalList l f) U := by
  induction l generalizing n with
  | nil => simpa only [List.length_nil, Nat.zero_add, directionalList] using hf
  | cons v l ih =>
    have hc : ContDiffOn ℝ (n + 1 : ℕ) (directionalList l f) U :=
      ih (n + 1) (by simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using hf)
    exact (hc.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Reordering directional derivatives preserves their value at the exact
finite differentiability order. -/
theorem directionalList_perm {U : Set E} (hU : IsOpen U)
    {l k : List E} (hp : l.Perm k) {f : E → F}
    (hf : ContDiffOn ℝ l.length f U) :
    EqOn (directionalList l f) (directionalList k f) U := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | @cons v l k hp ih =>
    have hfl : ContDiffOn ℝ l.length f U := hf.of_le (by simp)
    intro x hx
    have he : directionalList l f =ᶠ[𝓝 x] directionalList k f :=
      eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih hfl hy)
    change fderiv ℝ (directionalList l f) x v = fderiv ℝ (directionalList k f) x v
    rw [he.fderiv_eq]
  | swap v w l =>
    have hc : ContDiffOn ℝ 2 (directionalList l f) U :=
      contDiffOn_directionalList hU l 2 (by simpa only [List.length_cons, Nat.add_assoc] using hf)
    intro x hx
    have hcx := hc.contDiffAt (hU.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ (directionalList l f)) x :=
      (hcx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    change fderiv ℝ (fun y => fderiv ℝ (directionalList l f) y v) x w =
      fderiv ℝ (fun y => fderiv ℝ (directionalList l f) y w) x v
    simp only [fderiv_clm_apply hd (differentiableAt_const v),
      fderiv_clm_apply hd (differentiableAt_const w), fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact hcx.isSymmSndFDerivAt (by simp) w v
  | @trans l k j hp hq ihp ihq =>
    exact (ihp hf).trans (ihq (by simpa only [← hp.length_eq] using hf))

/-- List differentiation agrees with the actual multilinear Frechet jet. -/
theorem directionalList_ofFn {U : Set E} (hU : IsOpen U) {f : E → F}
    {n : ℕ} (hf : ContDiffOn ℝ n f U) (v : Fin n → E) :
    ∀ x ∈ U, directionalList (List.ofFn v) f x = iteratedFDeriv ℝ n f x v := by
  induction n with
  | zero => intros; simp [directionalList, iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro x hx
    rw [List.ofFn_succ, directionalList]
    have he : directionalList (List.ofFn (Fin.tail v)) f =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) :=
      eventually_of_mem (hU.mem_nhds hx)
        (fun y hy => ih (hf.of_le (by simp)) (Fin.tail v) y hy)
    change fderiv ℝ (directionalList (List.ofFn (Fin.tail v)) f) x (v 0) = _
    rw [he.fderiv_eq]
    exact ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (by exact_mod_cast Nat.lt_succ_self n)).iteratedFDeriv_succ_apply_left'.symm

/-- Every actual nth jet of a real Cn map is symmetric; no higher
regularity, analyticity, completeness, or dimension hypothesis is used. -/
theorem iteratedFDeriv_comp_perm {U : Set E} (hU : IsOpen U) {f : E → F}
    {n : ℕ} (hf : ContDiffOn ℝ n f U) {x : E} (hx : x ∈ U)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  rw [← directionalList_ofFn hU hf (v ∘ σ) x hx,
    ← directionalList_ofFn hU hf v x hx]
  exact directionalList_perm hU (σ.ofFn_comp_perm v) (by simpa using hf) hx

end FiniteJetSymmetry
