/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper2, Claude-assisted)
-/
/-
Unit P1r: repair of P1b `PositiveCone.lean` (seal 629225a0…) from the
real compiler diagnostics of attempt P009 (8 errors, 19 warnings); elaborated in the final run. It
contains no `sorry`, `admit`, `axiom`, `native_decide` or placeholder proof, and no hypothesis
containing its conclusion. Same declaration names and statements as P1/P1b; nothing weakened.
See the project notes for one line per diagnostic.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback
import RicciFlow.LinearAlgebra.CompatibleTwoFormVolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.Alternating.Topology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant

/-!
# FC8/FC9 positivity: elementary positive forms and the strongly positive cone

§1 real linear algebra (wedges of one-forms, elementary positive forms, annihilation,
contraction, dual pair frames, hull membership); §2 the complex model `Jx v = I • v`
(Claim T, the generator lemma, the closed cone); §2′ private copies of the production Hermitian
normalization; §3 the manifold: pointwise positivity of `τ ∧ η` and strong positivity of `h^p`.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent.PositiveCone

open DifferentialGeometry

universe uE uM

/-! ## §1 Real linear algebra -/

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Right zero for the scalar wedge. -/
theorem wedge_zero_of_right {m n : ℕ} (g : V [⋀^Fin m]→L[ℝ] ℝ) :
    (g ∧[ℝ] (0 : V [⋀^Fin n]→L[ℝ] ℝ)) = 0 := by
  have h := ContinuousAlternatingMap.wedge_smul (0 : ℝ) g (0 : V [⋀^Fin n]→L[ℝ] ℝ)
    (ContinuousLinearMap.mul ℝ ℝ)
  rwa [zero_smul, zero_smul] at h

/-- Left zero for the scalar wedge. -/
theorem wedge_zero_of_left {m n : ℕ} (g : V [⋀^Fin n]→L[ℝ] ℝ) :
    ((0 : V [⋀^Fin m]→L[ℝ] ℝ) ∧[ℝ] g) = 0 := by
  have h := ContinuousAlternatingMap.smul_wedge (0 : ℝ) (0 : V [⋀^Fin m]→L[ℝ] ℝ) g
    (ContinuousLinearMap.mul ℝ ℝ)
  rwa [zero_smul, zero_smul] at h

/-- Reindexing the zero form gives zero (pointwise `ContinuousAlternatingMap` fact). -/
theorem domDomCongr_zero' {k l : ℕ} (σ : Fin k ≃ Fin l) :
    ContinuousAlternatingMap.domDomCongr σ (0 : V [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  ext v
  rfl

/-- Sum in the left factor of the scalar wedge. -/
theorem sum_wedge {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → V [⋀^Fin m]→L[ℝ] ℝ)
    (X : V [⋀^Fin n]→L[ℝ] ℝ) : ((∑ k ∈ s, f k) ∧[ℝ] X) = ∑ k ∈ s, (f k ∧[ℝ] X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge_zero_of_left]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ContinuousAlternatingMap.add_wedge, ih]

/-- The wedge of two one-forms on two vectors (copy of the private production proof
`KahlerEnergyNormalization.wedge_one_apply`, generalized from `Model n` to `V`). -/
theorem wedge_one_apply (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (u v : V) :
    (α ∧[ℝ] β) ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply, hp]
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert (by simpa using hn :
    (1 : Equiv.Perm (Fin 2)) ∉
      ({Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2)))), Finset.sum_singleton]
  simp only [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe]
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, inv_one, Nat.reduceAdd,
    Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul, Fin.isValue,
    Equiv.Perm.sign_swap', zero_ne_one, ↓reduceIte, Units.neg_smul, smul_eq_mul, one_mul]
  change tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) ![u, v] -
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) (![u, v] ∘ Equiv.swap 0 1) = _
  rw [tensorProductMap_apply, tensorProductMap_apply]
  have h0 : ![u, v] ∘ Fin.castAdd 1 = ![u] := by ext i; fin_cases i; rfl
  have h1 : ![u, v] ∘ Fin.natAdd 1 = ![v] := by ext i; fin_cases i; rfl
  have h2 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.castAdd 1 = ![v] := by
    ext i; fin_cases i; simp
  have h3 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.natAdd 1 = ![u] := by
    ext i; fin_cases i; simp
  rw [h0, h1, h2, h3]
  rfl

/-- (E1) Evaluation of the elementary positive form. -/
theorem elementaryPositive_apply (Jx : V →L[ℝ] V) (a : V →L[ℝ] ℝ) (u v : V) :
    elementaryPositive Jx a ![u, v] = a v * a (Jx u) - a u * a (Jx v) := by
  have hv : (![u, v] ∘ ⇑(finCongr (by omega : 1 + 1 = 2)) : Fin (1 + 1) → V) = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [elementaryPositive, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.domDomCongr_apply, hv, wedge_one_apply]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    ContinuousLinearMap.comp_apply]
  ring

/-- (E2) On a complex line the elementary form is a sum of squares. -/
theorem elementaryPositive_apply_self (Jx : V →L[ℝ] V) (hJ : ∀ v, Jx (Jx v) = -v)
    (a : V →L[ℝ] ℝ) (u : V) :
    elementaryPositive Jx a ![u, Jx u] = a u ^ 2 + a (Jx u) ^ 2 := by
  rw [elementaryPositive_apply, hJ, map_neg]
  ring

/-- (E2′) Semipositivity of the elementary form. -/
theorem elementaryPositive_apply_self_nonneg (Jx : V →L[ℝ] V) (hJ : ∀ v, Jx (Jx v) = -v)
    (a : V →L[ℝ] ℝ) (u : V) : 0 ≤ elementaryPositive Jx a ![u, Jx u] := by
  rw [elementaryPositive_apply_self Jx hJ]
  positivity

/-- (E3) `J`-invariance of the elementary form. -/
theorem elementaryPositive_invariant (Jx : V →L[ℝ] V) (hJ : ∀ v, Jx (Jx v) = -v)
    (a : V →L[ℝ] ℝ) (u v : V) :
    elementaryPositive Jx a ![Jx u, Jx v] = elementaryPositive Jx a ![u, v] := by
  rw [elementaryPositive_apply, elementaryPositive_apply, hJ, hJ, map_neg, map_neg]
  ring

/-! ### The annihilation predicate -/

/-- `x` annihilates `β`: the form vanishes on every tuple having `x` in some slot. -/
def Annihilates {k : ℕ} (β : V [⋀^Fin k]→L[ℝ] ℝ) (x : V) : Prop :=
  ∀ v : Fin k → V, ∀ i, v i = x → β v = 0

/-- (E4) An elementary form is annihilated by a common kernel vector of `a` and `a ∘ J`. -/
theorem annihilates_elementaryPositive (Jx : V →L[ℝ] V) (a : V →L[ℝ] ℝ) {x : V}
    (h0 : a x = 0) (h1 : a (Jx x) = 0) : Annihilates (elementaryPositive Jx a) x := by
  intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  refine Fin.forall_fin_two.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rw [hv, elementaryPositive_apply, h, h0, h1]
    ring
  · rw [hv, elementaryPositive_apply, h, h0, h1]
    ring

/-- Annihilation is invariant under reindexing. -/
theorem Annihilates.reindex {k l : ℕ} {β : V [⋀^Fin k]→L[ℝ] ℝ} {x : V} (σ : Fin k ≃ Fin l)
    (h : Annihilates β x) : Annihilates (ContinuousAlternatingMap.domDomCongr σ β) x := by
  intro v i hvi
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  exact h (v ∘ σ) (σ.symm i) (by simp [hvi])

/-- Annihilation passes to the wedge (every shuffle summand contains `x` in one factor). -/
theorem Annihilates.wedge {m n : ℕ} {g : V [⋀^Fin m]→L[ℝ] ℝ} {h : V [⋀^Fin n]→L[ℝ] ℝ}
    {x : V} (hg : Annihilates g x) (hh : Annihilates h x) : Annihilates (g ∧[ℝ] h) x := by
  intro v i hvi
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  have hz : ∑ σ : Equiv.Perm (Fin (m + n)), Equiv.Perm.sign σ •
      (tensorProductMap g h (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap.domDomCongr
        σ v = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    simp only [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
      tensorProductMap_apply, ContinuousLinearMap.mul_apply']
    obtain ⟨j, hj⟩ := σ.surjective i
    revert hj
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · rw [hg ((fun i => v (σ i)) ∘ Fin.castAdd n) j (by simp [hj, hvi]), zero_mul, smul_zero]
    · rw [hh ((fun i => v (σ i)) ∘ Fin.natAdd m) j (by simp [hj, hvi]), mul_zero, smul_zero]
  rw [hz, smul_zero]

/-! ### `wedgePow` unfolding, cons and pullback -/

/-- One unfolding step of `wedgePow` (definitional). -/
theorem wedgePow_succ {p : ℕ} (α : Fin (p + 1) → V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgePow (p + 1) α = ContinuousAlternatingMap.domDomCongr
      (finCongr (by omega : 2 + 2 * p = 2 * (p + 1))) (α 0 ∧[ℝ] wedgePow p (fun i => α i.succ)) :=
  rfl

/-- `wedgePow` of elementary forms of `Fin.cons a₀ a`. -/
theorem wedgePow_elementary_cons (Jx : V →L[ℝ] V) {p : ℕ} (a₀ : V →L[ℝ] ℝ)
    (a : Fin p → V →L[ℝ] ℝ) :
    wedgePow (p + 1)
        (fun i => elementaryPositive Jx ((Fin.cons a₀ a : Fin (p + 1) → V →L[ℝ] ℝ) i)) =
      ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 2 + 2 * p = 2 * (p + 1)))
        (ContinuousAlternatingMap.wedgeProduct (elementaryPositive Jx a₀)
          (wedgePow p fun i => elementaryPositive Jx (a i)) (ContinuousLinearMap.mul ℝ ℝ)) := by
  rw [wedgePow_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Evaluation of a reindexed `wedgePow (q + 1)`. -/
theorem domDomCongr_wedgePow_succ_apply {q N : ℕ} (h : 2 * (q + 1) = N)
    (α : Fin (q + 1) → V [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin N → V) :
    ContinuousAlternatingMap.domDomCongr (finCongr h) (wedgePow (q + 1) α) u =
      (α 0 ∧[ℝ] wedgePow q (fun i => α i.succ)) (u ∘ ⇑(finCongr (by omega : 2 + 2 * q = N))) := by
  rw [ContinuousAlternatingMap.domDomCongr_apply, wedgePow_succ,
    ContinuousAlternatingMap.domDomCongr_apply]
  have hcomp : (u ∘ ⇑(finCongr h)) ∘ ⇑(finCongr (by omega : 2 + 2 * q = 2 * (q + 1))) =
      u ∘ ⇑(finCongr (by omega : 2 + 2 * q = N)) := by
    funext i
    exact congrArg u (Fin.ext (by simp))
  rw [hcomp]

/-- Pullback commutes with `wedgePow`. -/
theorem wedgePow_compContinuousLinearMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] V) : ∀ (p : ℕ) (α : Fin p → V [⋀^Fin 2]→L[ℝ] ℝ),
      (wedgePow p α).compContinuousLinearMap L =
        wedgePow p (fun i => (α i).compContinuousLinearMap L)
  | 0, _ => DifferentialGeometry.DifferentialForm.constOfIsEmpty_compContinuousLinearMap 1 L
  | p + 1, α => by
    rw [wedgePow_succ, wedgePow_succ,
      DifferentialGeometry.DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap,
      wedgePow_compContinuousLinearMap L p (fun i => α i.succ)]

/-! ### Contraction (L1) and annihilation of elementary wedge powers (L2) -/

/-- (L1) Contraction: if `e` and `f` annihilate `β`, then
`(τ ∧ β)(e, f, w) = τ(e, f) · β(w)`; the degree-zero case is the scalar unit. -/
theorem wedge_append_pair_apply {n : ℕ} (τ : V [⋀^Fin 2]→L[ℝ] ℝ) (β : V [⋀^Fin n]→L[ℝ] ℝ)
    {e f : V} (he : Annihilates β e) (hf : Annihilates β f) (w : Fin n → V) :
    (τ ∧[ℝ] β) (Fin.append ![e, f] w) = τ ![e, f] * β w := by
  cases n with
  | zero =>
    obtain rfl : w = Fin.elim0 := Subsingleton.elim _ _
    have hβ : β = β Fin.elim0 • constOfIsEmpty ℝ V (Fin 0) 1 := by
      ext v
      change β v = β Fin.elim0 * 1
      rw [mul_one]
      congr 1
      exact Subsingleton.elim _ _
    have h1 : (τ ∧[ℝ] β) = β Fin.elim0 • τ := by
      conv_lhs => rw [hβ]
      rw [ContinuousAlternatingMap.wedge_smul, wedgeProduct_scalar_unit]
    have hz : (Fin.append ![e, f] (Fin.elim0 : Fin 0 → V) : Fin (2 + 0) → V) = ![e, f] := by
      funext i
      fin_cases i <;> rfl
    rw [h1, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm, hz]
  | succ k =>
    have hce : curryFin β e = 0 := by
      ext v
      rw [curryFin_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      exact he _ 0 (Fin.cons_zero _ _)
    have hcf : curryFin β f = 0 := by
      ext v
      rw [curryFin_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      exact hf _ 0 (Fin.cons_zero _ _)
    have hA := wedgeProduct_cons_addCases τ β e ![f] w
    rw [hce, wedge_zero_of_right, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero,
      add_zero] at hA
    have hB := wedgeProduct_cons_addCases (curryFin τ e) β f (Fin.elim0 : Fin 0 → V) w
    rw [hcf, wedge_zero_of_right, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero,
      add_zero] at hB
    have hC : (curryFin (curryFin τ e) f ∧[ℝ] β) (w ∘ ⇑(finCongr (Nat.zero_add (k + 1)))) =
        curryFin (curryFin τ e) f Fin.elim0 * β w :=
      congrArg (fun T => T w) (zeroForm_wedgeProduct (curryFin (curryFin τ e) f) β)
    have hw : (Fin.addCases (Fin.elim0 : Fin 0 → V) w : Fin (0 + (k + 1)) → V) =
        w ∘ ⇑(finCongr (Nat.zero_add (k + 1))) := by
      funext i
      refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
      rw [Fin.addCases_right, Function.comp_apply]
      exact congrArg w (Fin.ext (by simp))
    calc (τ ∧[ℝ] β) (Fin.append ![e, f] w)
        = (curryFin τ e ∧[ℝ] β) (Fin.addCases ![f] w) := hA
      _ = (curryFin (curryFin τ e) f ∧[ℝ] β) (Fin.addCases (Fin.elim0 : Fin 0 → V) w) := hB
      _ = (curryFin (curryFin τ e) f ∧[ℝ] β) (w ∘ ⇑(finCongr (Nat.zero_add (k + 1)))) := by
          rw [hw]
      _ = curryFin (curryFin τ e) f Fin.elim0 * β w := hC
      _ = τ ![e, f] * β w := rfl

/-- (L1′) Contraction read off the first two slots of an arbitrary tuple. -/
theorem wedge_apply_of_first_two {n : ℕ} (τ : V [⋀^Fin 2]→L[ℝ] ℝ) (β : V [⋀^Fin n]→L[ℝ] ℝ)
    (v : Fin (2 + n) → V) (he : Annihilates β (v (Fin.castAdd n 0)))
    (hf : Annihilates β (v (Fin.castAdd n 1))) :
    (τ ∧[ℝ] β) v =
      τ ![v (Fin.castAdd n 0), v (Fin.castAdd n 1)] * β (fun j => v (Fin.natAdd 2 j)) := by
  have h2 : (fun i : Fin 2 => v (Fin.castAdd n i)) =
      ![v (Fin.castAdd n 0), v (Fin.castAdd n 1)] := by
    funext i
    fin_cases i <;> rfl
  have hv : v = Fin.append ![v (Fin.castAdd n 0), v (Fin.castAdd n 1)]
      (fun j => v (Fin.natAdd 2 j)) := by
    rw [← h2]
    exact Fin.append_castAdd_natAdd.symm
  calc (τ ∧[ℝ] β) v
      = (τ ∧[ℝ] β) (Fin.append ![v (Fin.castAdd n 0), v (Fin.castAdd n 1)]
          (fun j => v (Fin.natAdd 2 j))) := congrArg _ hv
    _ = _ := wedge_append_pair_apply τ β he hf _

/-- (L2) Annihilation of elementary wedge powers by a common kernel vector. -/
theorem annihilates_wedgePow (Jx : V →L[ℝ] V) :
    ∀ (q : ℕ) (a : Fin q → V →L[ℝ] ℝ) (x : V), (∀ k, a k x = 0 ∧ a k (Jx x) = 0) →
      Annihilates (wedgePow q fun i => elementaryPositive Jx (a i)) x
  | 0, _, _, _ => fun _ i _ => Fin.elim0 i
  | q + 1, a, x, hx => by
    rw [wedgePow_succ]
    exact Annihilates.reindex _ (Annihilates.wedge
      (annihilates_elementaryPositive Jx (a 0) (hx 0).1 (hx 0).2)
      (annihilates_wedgePow Jx q (fun i => a i.succ) x fun k => hx k.succ))

/-- A top-degree alternating form is its value on a basis times the determinant. -/
theorem top_apply_eq_mul_det {N : ℕ} (T : V [⋀^Fin N]→L[ℝ] ℝ) (c : Module.Basis (Fin N) ℝ V)
    (v : Fin N → V) : T v = T c * c.det v := by
  have h := T.toAlternatingMap.eq_smul_basis_det c
  have h' := congrArg (fun f => f v) h
  change T v = T c * c.det v at h'
  exact h'

/-! ### Dual pair frames (L3) -/

/-- The pair frame `(u₀, J u₀, u₁, J u₁, …)` of a family `u`. -/
def pairFrame (Jx : V →L[ℝ] V) : (q : ℕ) → (Fin q → V) → Fin (2 * q) → V
  | 0, _ => Fin.elim0
  | q + 1, u => Fin.append ![u 0, Jx (u 0)] (pairFrame Jx q fun i => u i.succ) ∘
      ⇑(finCongr (by omega : 2 * (q + 1) = 2 + 2 * q))

/-- Closed form of the pair frame. -/
theorem pairFrame_apply (Jx : V →L[ℝ] V) : ∀ (q : ℕ) (u : Fin q → V) (i : Fin (2 * q)),
    pairFrame Jx q u i =
      if (i : ℕ) % 2 = 0 then u ⟨(i : ℕ) / 2, by have := i.isLt; omega⟩
      else Jx (u ⟨(i : ℕ) / 2, by have := i.isLt; omega⟩)
  | 0, _, i => Fin.elim0 i
  | q + 1, u, i => by
    obtain ⟨j, rfl⟩ := (finCongr (by omega : 2 * (q + 1) = 2 + 2 * q)).symm.surjective i
    have hpf : pairFrame Jx (q + 1) u ((finCongr (by omega : 2 * (q + 1) = 2 + 2 * q)).symm j) =
        Fin.append ![u 0, Jx (u 0)] (pairFrame Jx q fun i => u i.succ) j := by
      simp only [pairFrame, Function.comp_apply, Equiv.apply_symm_apply]
    rw [hpf]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left]
      fin_cases l <;> simp
    · rw [Fin.append_right, pairFrame_apply Jx q]
      have e1 : (2 + (l : ℕ)) % 2 = (l : ℕ) % 2 := by omega
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, e1]
      split_ifs
      · exact congrArg u (Fin.ext (by simp only [Fin.val_succ]; omega))
      · exact congrArg (fun t => Jx (u t)) (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- (L3) On the pair frame of a dual family the elementary wedge power equals one. -/
theorem wedgePow_elementary_pairFrame (Jx : V →L[ℝ] V) (hJ : ∀ v, Jx (Jx v) = -v) :
    ∀ (q : ℕ) (a : Fin q → V →L[ℝ] ℝ) (u : Fin q → V),
      (∀ k j, a k (u j) = if k = j then 1 else 0) → (∀ k j, a k (Jx (u j)) = 0) →
      wedgePow q (fun i => elementaryPositive Jx (a i)) (pairFrame Jx q u) = 1
  | 0, _, _, _, _ => rfl
  | q + 1, a, u, hδ, h0 => by
    have hann0 : Annihilates (wedgePow q fun i => elementaryPositive Jx (a i.succ)) (u 0) :=
      annihilates_wedgePow Jx q (fun i => a i.succ) (u 0) fun k =>
        ⟨by show a k.succ (u 0) = 0; rw [hδ]; exact ite_eq_right (Fin.succ_ne_zero k), h0 _ _⟩
    have hann1 : Annihilates (wedgePow q fun i => elementaryPositive Jx (a i.succ)) (Jx (u 0)) :=
      annihilates_wedgePow Jx q (fun i => a i.succ) (Jx (u 0)) fun k =>
        ⟨h0 _ _, by
          show a k.succ (Jx (Jx (u 0))) = 0
          rw [hJ, map_neg, hδ, ite_eq_right (Fin.succ_ne_zero k), neg_zero]⟩
    have ih := wedgePow_elementary_pairFrame Jx hJ q (fun i => a i.succ) (fun i => u i.succ)
      (fun k j => by
        show a k.succ (u j.succ) = if k = j then 1 else 0
        rw [hδ]
        simp only [Fin.succ_inj])
      (fun k j => h0 _ _)
    have hframe : pairFrame Jx (q + 1) u ∘ ⇑(finCongr (by omega : 2 + 2 * q = 2 * (q + 1))) =
        Fin.append ![u 0, Jx (u 0)] (pairFrame Jx q fun i => u i.succ) := by
      funext i
      simp only [pairFrame, Function.comp_apply]
      exact congrArg _ (Fin.ext (by simp))
    rw [wedgePow_succ, ContinuousAlternatingMap.domDomCongr_apply, hframe,
      wedge_append_pair_apply _ _ hann0 hann1, ih, mul_one,
      elementaryPositive_apply_self Jx hJ (a 0) (u 0), hδ, h0, ite_eq_left rfl]
    norm_num

/-! ### Hull membership of wedge powers of sums (L8) -/

/-- (L8) A wedge power of a sum of elementary forms lies in the pointed hull (no closure). -/
theorem wedgePow_const_sum_mem_hull (Jx : V →L[ℝ] V) {ι : Type*} [Fintype ι]
    (a : ι → V →L[ℝ] ℝ) : ∀ p : ℕ,
    wedgePow p (fun _ => ∑ k, elementaryPositive Jx (a k)) ∈
      PointedCone.hull ℝ (Set.range fun a' : Fin p → (V →L[ℝ] ℝ) =>
        wedgePow p fun i => elementaryPositive Jx (a' i))
  | 0 => PointedCone.subset_hull ⟨Fin.elim0, rfl⟩
  | p + 1 => by
    rw [wedgePow_succ]
    have ih := wedgePow_const_sum_mem_hull Jx a p
    generalize hX : wedgePow p (fun _ => ∑ k, elementaryPositive Jx (a k)) = X at ih ⊢
    clear hX
    induction ih using Submodule.span_induction with
    | mem X hX' =>
      obtain ⟨a', rfl⟩ := hX'
      rw [sum_wedge, ContinuousAlternatingMap.domDomCongr_sum]
      exact (PointedCone.hull ℝ _).sum_mem fun k _ =>
        PointedCone.subset_hull ⟨Fin.cons (a k) a', wedgePow_elementary_cons Jx (a k) a'⟩
    | zero =>
      rw [wedge_zero_of_right, domDomCongr_zero']
      exact (PointedCone.hull ℝ _).zero_mem
    | add X Y _ _ hX hY =>
      rw [ContinuousAlternatingMap.wedge_add, ContinuousAlternatingMap.domDomCongr_add]
      exact (PointedCone.hull ℝ _).add_mem hX hY
    | smul c X _ hX =>
      rw [← Nonneg.coe_smul, ContinuousAlternatingMap.wedge_smul,
        ContinuousAlternatingMap.domDomCongr_smul, Nonneg.coe_smul]
      exact Submodule.smul_mem (PointedCone.hull ℝ _) c hX

/-! ### The covector pair map -/

/-- `v ↦ ((a k v)_k, (a k (J v))_k)`. -/
def covectorPair (Jx : V →L[ℝ] V) {p : ℕ} (a : Fin p → V →L[ℝ] ℝ) :
    V →ₗ[ℝ] (Fin p → ℝ) × (Fin p → ℝ) :=
  (LinearMap.pi fun k => ((a k : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ)).prod
    (LinearMap.pi fun k => (((a k).comp Jx : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ))

/-- Evaluation of the covector pair `(a v, a (J v))`. -/
@[simp] theorem covectorPair_apply (Jx : V →L[ℝ] V) {p : ℕ} (a : Fin p → V →L[ℝ] ℝ) (v : V) :
    covectorPair Jx a v = (fun k => a k v, fun k => a k (Jx v)) := rfl

/-- The covector pair vanishes at `v` iff every `a k` vanishes at `v` and at `J v`. -/
theorem covectorPair_eq_zero_iff (Jx : V →L[ℝ] V) {p : ℕ} (a : Fin p → V →L[ℝ] ℝ) (v : V) :
    covectorPair Jx a v = 0 ↔ ∀ k, a k v = 0 ∧ a k (Jx v) = 0 := by
  rw [covectorPair_apply, Prod.mk_eq_zero, funext_iff, funext_iff]
  exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

/-! ### (P1b) Private bilinear helpers for the pointwise normalization -/

/-- (P1b, PRIVATE FAITHFUL COPY) Production `DifferentialGeometry.twoFormCurry`
(`RicciFlow/Analysis/Complex/PositiveReal11Metric.lean` l.42–48 at 2eb2095a), statement
`(E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ`, with `E` renamed `V`. The production file's
local normed instances on `V →L[ℝ] ℝ` and `V →L[ℝ] V →L[ℝ] ℝ` are Mathlib's global
`ContinuousLinearMap.toNormedAddCommGroup`/`toNormedSpace` and are omitted. -/
private def twoFormCurry :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V (V [×1]→L[ℝ] ℝ) (V →L[ℝ] ℝ)
    (continuousMultilinearCurryFin1 ℝ V ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin 2 => V) ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

/-- (P1b, PRIVATE FAITHFUL COPY) Production `DifferentialGeometry.twoFormCurry_apply`
(`PositiveReal11Metric.lean` l.50–55 at 2eb2095a), statement
`twoFormCurry a v w = a ![v, w]`. -/
private theorem twoFormCurry_apply
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) : twoFormCurry a v w = a ![v, w] := by
  change a (Fin.cons v (fun _ : Fin 1 => w)) = a ![v, w]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- (P1b, new private helper) The twisted bilinear form `v w ↦ T ![v, L w]`. -/
private def twistBilin (T : V [⋀^Fin 2]→L[ℝ] ℝ) (L : V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V V ℝ).flip L).comp (twoFormCurry T)

private theorem twistBilin_apply (T : V [⋀^Fin 2]→L[ℝ] ℝ) (L : V →L[ℝ] V) (v w : V) :
    twistBilin T L v w = T ![v, L w] := by
  change twoFormCurry T v (L w) = T ![v, L w]
  exact twoFormCurry_apply T v (L w)

/-- (P1b, new private helper) Linearity of a 2-form in its second slot, under negation. -/
private theorem pair_neg_right (T : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) :
    T ![a, -b] = -T ![a, b] := by
  rw [← twoFormCurry_apply, ← twoFormCurry_apply, map_neg]

/-- (P1b, new private helper) Skew-symmetry of a 2-form. -/
private theorem pair_skew (T : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) : T ![a, b] = -T ![b, a] := by
  have hsw : (![b, a] : Fin 2 → V) = ![a, b] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> simp
  have h := T.toAlternatingMap.map_swap ![a, b] (by decide : (0 : Fin 2) ≠ 1)
  rw [← hsw] at h
  change T ![b, a] = -T ![a, b] at h
  rw [h, neg_neg]

end Real

/-! ## §2 The complex model: `Jx v = I • v` -/

section Complex

-- (P1r) `[FiniteDimensional ℂ E]` is no longer a section variable (`unusedSectionVars`); it is
-- an explicit binder exactly of the lemmas that use it.
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiplication by `i` squares to `-1`. -/
theorem sq_of_eq_I_smul (Jx : E →L[ℝ] E) (hJx : ∀ v, Jx v = Complex.I • v) (v : E) :
    Jx (Jx v) = -v := by
  rw [hJx, hJx, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Real/imaginary decomposition of a complex scalar multiple (production private lemma,
re-proved). -/
theorem complex_smul_decompose (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

/-- A real-dual family is complex-linearly independent. -/
theorem linearIndependent_of_dual (Jx : E →L[ℝ] E) (hJx : ∀ v, Jx v = Complex.I • v) {q : ℕ}
    (a : Fin q → E →L[ℝ] ℝ) (u : Fin q → E)
    (hδ : ∀ k j, a k (u j) = if k = j then 1 else 0) (h0 : ∀ k j, a k (Jx (u j)) = 0) :
    LinearIndependent ℂ u := by
  have hJ2 := sq_of_eq_I_smul Jx hJx
  rw [Fintype.linearIndependent_iff]
  intro z hz k
  have h1 : ∀ j, a k (z j • u j) = (z j).re * (if k = j then 1 else 0) := by
    intro j
    rw [complex_smul_decompose]
    simp only [map_add, map_smul, smul_eq_mul, ← hJx, hδ, h0]
    ring
  have h2 : ∀ j, a k (Jx (z j • u j)) = -((z j).im * (if k = j then 1 else 0)) := by
    intro j
    rw [complex_smul_decompose]
    simp only [map_add, map_smul, map_neg, smul_eq_mul, ← hJx, hJ2, hδ, h0]
    ring
  have hre : (z k).re = 0 := by
    have := congrArg (a k) hz
    rw [_root_.map_sum, _root_.map_zero] at this
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at this
    exact this
  have him : (z k).im = 0 := by
    have := congrArg (fun y => a k (Jx y)) hz
    simp only [_root_.map_sum, _root_.map_zero] at this
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, neg_eq_zero] at this
    exact this
  exact Complex.ext hre him

/-- Completion of a nonzero vector to a complex basis with that vector first. -/
theorem exists_basis_cons [FiniteDimensional ℂ E] {e : E} (he : e ≠ 0) {q : ℕ}
    (hq : Module.finrank ℂ E = q + 1) :
    ∃ U : Module.Basis (Fin (q + 1)) ℂ E, U 0 = e := by
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (ℂ ∙ e)
  have hdim : Module.finrank ℂ N = q := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hN
    rw [finrank_span_singleton he, hq] at h1
    omega
  let bN : Module.Basis (Fin q) ℂ N := Module.finBasisOfFinrankEq ℂ N hdim
  have hli : ∀ (c : ℂ), ∀ x ∈ N, c • e + x = 0 → c = 0 := by
    intro c x hx hcx
    have hmem : c • e ∈ N := by
      rw [eq_neg_of_add_eq_zero_left hcx]
      exact N.neg_mem hx
    have hmem' : c • e ∈ ℂ ∙ e := Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e)
    have h0 : c • e = 0 := Submodule.disjoint_def.mp hN.disjoint _ hmem' hmem
    exact (smul_eq_zero.mp h0).resolve_right he
  have hsp : ∀ z : E, ∃ c : ℂ, z + c • e ∈ N := by
    intro z
    have hz : z ∈ (ℂ ∙ e) ⊔ N := by
      rw [hN.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨-c, ?_⟩
    have : c • e + x + (-c) • e = x := by
      rw [neg_smul]
      abel
    rw [this]
    exact hx
  exact ⟨Module.Basis.mkFinCons e bN hli hsp, by simp [Module.Basis.coe_mkFinCons]⟩

/-- The real basis induced by a complex basis, reindexed, is complex oriented. -/
theorem isComplexOriented_reindex_complexRealBasis {q N : ℕ} (U : Module.Basis (Fin q) ℂ E)
    (h : q * 2 = N) :
    ComplexManifold.IsComplexOriented
      ((ComplexManifold.complexRealBasis U).reindex (finCongr h)) :=
  ⟨q, h, U, by rw [Module.Basis.det_self]; exact one_pos⟩

/-- Value of the reindexed complex real basis at an index of given value `ε + 2 j`. -/
theorem reindex_complexRealBasis_apply_val {q N : ℕ} (U : Module.Basis (Fin q) ℂ E)
    (hcN : q * 2 = N) (k : Fin N) (j : Fin q) (ε : Fin 2) (hk : (k : ℕ) = ε + 2 * j) :
    (ComplexManifold.complexRealBasis U).reindex (finCongr hcN) k =
      Complex.basisOneI ε • U j := by
  rw [Module.Basis.reindex_apply]
  have hk' : (finCongr hcN).symm k = finProdFinEquiv (j, ε) := Fin.ext (by simp [hk])
  rw [hk', ComplexManifold.complexRealBasis_apply]

/-- Fewer covectors than the complex dimension: a common kernel vector exists. -/
theorem exists_ne_zero_covectorPair_eq_zero [FiniteDimensional ℂ E] (Jx : E →L[ℝ] E) {p : ℕ}
    (a : Fin p → E →L[ℝ] ℝ) (hlt : p < Module.finrank ℂ E) :
    ∃ e : E, e ≠ 0 ∧ ∀ k, a k e = 0 ∧ a k (Jx e) = 0 := by
  have hR : Module.finrank ℝ E = 2 * Module.finrank ℂ E := finrank_real_of_complex E
  have hP : Module.finrank ℝ ((Fin p → ℝ) × (Fin p → ℝ)) = p + p := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hker : LinearMap.ker (covectorPair Jx a) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [hR, hP]; omega)
  obtain ⟨e, he, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨e, hne, (covectorPair_eq_zero_iff Jx a e).mp (LinearMap.mem_ker.mp he)⟩

/-- (L4, Claim T) A full product of elementary positive forms is nonnegative on a complex
oriented basis. -/
theorem wedgePow_elementary_apply_nonneg [FiniteDimensional ℂ E] (Jx : E →L[ℝ] E)
    (hJx : ∀ v, Jx v = Complex.I • v)
    {n N : ℕ} (hn : Module.finrank ℂ E = n) (h : 2 * n = N) (a : Fin n → E →L[ℝ] ℝ)
    (b : Module.Basis (Fin N) ℝ E) (hb : ComplexManifold.IsComplexOriented b) :
    0 ≤ ContinuousAlternatingMap.domDomCongr (finCongr h)
      (wedgePow n fun i => elementaryPositive Jx (a i)) b := by
  have hJ2 : ∀ v, Jx (Jx v) = -v := sq_of_eq_I_smul Jx hJx
  cases n with
  | zero =>
    rw [ContinuousAlternatingMap.domDomCongr_apply]
    exact zero_le_one
  | succ q =>
    have hcN : (q + 1) * 2 = N := by omega
    have hR : Module.finrank ℝ E = 2 * (q + 1) := by
      rw [← hn]
      exact finrank_real_of_complex E
    have hP : Module.finrank ℝ ((Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ)) = (q + 1) + (q + 1) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]
    by_cases hinj : Function.Injective (covectorPair Jx a)
    · -- the complexified covectors are independent: evaluate on the dual pair frame
      have hsurj : Function.Surjective (covectorPair Jx a) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hR, hP]; omega)).mp hinj
      choose u hu using fun j : Fin (q + 1) =>
        hsurj ((Pi.single j (1 : ℝ), 0) : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ))
      have hδ : ∀ k j, a k (u j) = if k = j then 1 else 0 := by
        intro k j
        have := congrArg (fun z : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => z.1 k) (hu j)
        simp only [covectorPair_apply] at this
        rw [this, Pi.single_apply]
      have h0 : ∀ k j, a k (Jx (u j)) = 0 := by
        intro k j
        have := congrArg (fun z : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => z.2 k) (hu j)
        simpa only [covectorPair_apply, Prod.snd_zero, Pi.zero_apply] using this
      have hli : LinearIndependent ℂ u := linearIndependent_of_dual Jx hJx a u hδ h0
      let U : Module.Basis (Fin (q + 1)) ℂ E :=
        basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hn])
      have hUu : ⇑U = u := coe_basisOfLinearIndependentOfCardEqFinrank hli _
      let c := (ComplexManifold.complexRealBasis U).reindex (finCongr hcN)
      have hc : ComplexManifold.IsComplexOriented c :=
        isComplexOriented_reindex_complexRealBasis U hcN
      have hframe : (⇑c ∘ ⇑(finCongr h)) = pairFrame Jx (q + 1) u := by
        funext i
        rw [Function.comp_apply, pairFrame_apply]
        have hi : (i : ℕ) = (i : ℕ) % 2 + 2 * ((i : ℕ) / 2) := (Nat.mod_add_div _ _).symm
        rw [reindex_complexRealBasis_apply_val U hcN ((finCongr h) i)
          ⟨(i : ℕ) / 2, by have := i.isLt; omega⟩ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
          (by rw [finCongr_apply_coe]; exact hi), hUu]
        rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h2 | h2
        · rw [ite_eq_left h2,
            show (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 from Fin.ext h2]
          simp [Complex.coe_basisOneI]
        · rw [ite_eq_right (by omega), show (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 from
            Fin.ext h2, hJx]
          simp [Complex.coe_basisOneI]
      have hval : ContinuousAlternatingMap.domDomCongr (finCongr h)
          (wedgePow (q + 1) fun i => elementaryPositive Jx (a i)) c = 1 := by
        rw [ContinuousAlternatingMap.domDomCongr_apply, hframe]
        exact wedgePow_elementary_pairFrame Jx hJ2 (q + 1) a u hδ h0
      rw [top_apply_eq_mul_det (ContinuousAlternatingMap.domDomCongr (finCongr h)
        (wedgePow (q + 1) fun i => elementaryPositive Jx (a i))) c ⇑b, hval, one_mul]
      exact (ComplexManifold.IsComplexOriented.det_pos hc hb).le
    · -- a common kernel vector: the form vanishes identically
      have hker : LinearMap.ker (covectorPair Jx a) ≠ ⊥ := fun hbot =>
        hinj (LinearMap.ker_eq_bot.mp hbot)
      obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hea : ∀ k, a k e = 0 ∧ a k (Jx e) = 0 :=
        (covectorPair_eq_zero_iff Jx a e).mp (LinearMap.mem_ker.mp he)
      obtain ⟨U, hU0⟩ := exists_basis_cons he0 hn
      let c := (ComplexManifold.complexRealBasis U).reindex (finCongr hcN)
      have hN' : 2 + 2 * q = N := by omega
      have hc0 : (⇑c ∘ ⇑(finCongr hN')) (Fin.castAdd (2 * q) 0) = e := by
        rw [Function.comp_apply, reindex_complexRealBasis_apply_val U hcN
          ((finCongr hN') (Fin.castAdd (2 * q) 0)) 0 0 (by simp), hU0]
        simp [Complex.coe_basisOneI]
      have hc1 : (⇑c ∘ ⇑(finCongr hN')) (Fin.castAdd (2 * q) 1) = Jx e := by
        rw [Function.comp_apply, reindex_complexRealBasis_apply_val U hcN
          ((finCongr hN') (Fin.castAdd (2 * q) 1)) 0 1 (by simp), hU0, hJx]
        simp [Complex.coe_basisOneI]
      have hβ0 : Annihilates (wedgePow q fun i => elementaryPositive Jx (a i.succ))
          ((⇑c ∘ ⇑(finCongr hN')) (Fin.castAdd (2 * q) 0)) := by
        rw [hc0]
        exact annihilates_wedgePow Jx q (fun i => a i.succ) e fun k => hea k.succ
      have hβ1 : Annihilates (wedgePow q fun i => elementaryPositive Jx (a i.succ))
          ((⇑c ∘ ⇑(finCongr hN')) (Fin.castAdd (2 * q) 1)) := by
        rw [hc1]
        exact annihilates_wedgePow Jx q (fun i => a i.succ) (Jx e) fun k =>
          ⟨(hea k.succ).2, by rw [hJ2, map_neg, (hea k.succ).1, neg_zero]⟩
      have hval : ContinuousAlternatingMap.domDomCongr (finCongr h)
          (wedgePow (q + 1) fun i => elementaryPositive Jx (a i)) c = 0 := by
        rw [domDomCongr_wedgePow_succ_apply h]
        rw [wedge_apply_of_first_two (elementaryPositive Jx (a 0)) _ _ hβ0 hβ1, hc0, hc1,
          elementaryPositive_apply, (hea 0).1, (hea 0).2]
        ring
      have hzero : (ContinuousAlternatingMap.domDomCongr (finCongr h)
          (wedgePow (q + 1) fun i => elementaryPositive Jx (a i))).toAlternatingMap = 0 :=
        (AlternatingMap.map_basis_eq_zero_iff c _).mp hval
      have hb0 : ContinuousAlternatingMap.domDomCongr (finCongr h)
          (wedgePow (q + 1) fun i => elementaryPositive Jx (a i)) b = 0 := by
        have := congrArg (fun F => F ⇑b) hzero
        simpa using this
      exact le_of_eq hb0.symm

/-- (L5) Generator lemma: `τ ∧ (product of p elementary forms)` is nonnegative on a complex
oriented basis whenever `τ(v, Jv) ≥ 0` (no `J`-invariance of `τ` is needed). -/
theorem wedge_wedgePow_elementary_apply_nonneg [FiniteDimensional ℂ E] (Jx : E →L[ℝ] E)
    (hJx : ∀ v, Jx v = Complex.I • v) {p N : ℕ} (hN : 2 + 2 * p = N)
    (b : Module.Basis (Fin N) ℝ E) (hb : ComplexManifold.IsComplexOriented b)
    (τ : E [⋀^Fin 2]→L[ℝ] ℝ) (hτ : ∀ v, 0 ≤ τ ![v, Jx v]) (a : Fin p → E →L[ℝ] ℝ) :
    0 ≤ ContinuousAlternatingMap.domDomCongr (finCongr hN)
      (τ ∧[ℝ] wedgePow p fun i => elementaryPositive Jx (a i)) b := by
  have hJ2 : ∀ v, Jx (Jx v) = -v := sq_of_eq_I_smul Jx hJx
  have hdim : Module.finrank ℂ E = p + 1 := by
    have := ComplexManifold.two_mul_finrank_eq_of_basis b
    omega
  obtain ⟨e, he0, hea⟩ := exists_ne_zero_covectorPair_eq_zero Jx a (by omega)
  obtain ⟨U, hU0⟩ := exists_basis_cons he0 hdim
  have hcN : (p + 1) * 2 = N := by omega
  let c := (ComplexManifold.complexRealBasis U).reindex (finCongr hcN)
  have hc : ComplexManifold.IsComplexOriented c :=
    isComplexOriented_reindex_complexRealBasis U hcN
  have hc0 : (⇑c ∘ ⇑(finCongr hN)) (Fin.castAdd (2 * p) 0) = e := by
    rw [Function.comp_apply, reindex_complexRealBasis_apply_val U hcN
      ((finCongr hN) (Fin.castAdd (2 * p) 0)) 0 0 (by simp), hU0]
    simp [Complex.coe_basisOneI]
  have hc1 : (⇑c ∘ ⇑(finCongr hN)) (Fin.castAdd (2 * p) 1) = Jx e := by
    rw [Function.comp_apply, reindex_complexRealBasis_apply_val U hcN
      ((finCongr hN) (Fin.castAdd (2 * p) 1)) 0 1 (by simp), hU0, hJx]
    simp [Complex.coe_basisOneI]
  have hβ0 : Annihilates (wedgePow p fun i => elementaryPositive Jx (a i))
      ((⇑c ∘ ⇑(finCongr hN)) (Fin.castAdd (2 * p) 0)) := by
    rw [hc0]
    exact annihilates_wedgePow Jx p a e hea
  have hβ1 : Annihilates (wedgePow p fun i => elementaryPositive Jx (a i))
      ((⇑c ∘ ⇑(finCongr hN)) (Fin.castAdd (2 * p) 1)) := by
    rw [hc1]
    exact annihilates_wedgePow Jx p a (Jx e) fun k =>
      ⟨(hea k).2, by rw [hJ2, map_neg, (hea k).1, neg_zero]⟩
  have hev : ∀ τ₀ : E [⋀^Fin 2]→L[ℝ] ℝ,
      ContinuousAlternatingMap.domDomCongr (finCongr hN)
          (τ₀ ∧[ℝ] wedgePow p fun i => elementaryPositive Jx (a i)) c =
        τ₀ ![e, Jx e] * (wedgePow p fun i => elementaryPositive Jx (a i))
          (fun j => (⇑c ∘ ⇑(finCongr hN)) (Fin.natAdd 2 j)) := by
    intro τ₀
    rw [ContinuousAlternatingMap.domDomCongr_apply,
      wedge_apply_of_first_two τ₀ _ _ hβ0 hβ1, hc0, hc1]
  -- the real coordinate covector dual to `e`
  let a' : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (c.coord ((finCongr hN) (Fin.castAdd (2 * p) 0)))
  have ha'e : a' e = 1 := by
    rw [← hc0]
    simp [a', Module.Basis.coord_apply, Module.Basis.repr_self]
  have ha'f : a' (Jx e) = 0 := by
    rw [← hc1]
    simp [a', Module.Basis.coord_apply, Module.Basis.repr_self]
  -- Claim T at `c` for `Fin.cons a' a`
  have hT := wedgePow_elementary_apply_nonneg Jx hJx hdim (by omega : 2 * (p + 1) = N)
    (Fin.cons a' a) c hc
  rw [domDomCongr_wedgePow_succ_apply] at hT
  simp only [Fin.cons_zero, Fin.cons_succ] at hT
  have hβnonneg : 0 ≤ (wedgePow p fun i => elementaryPositive Jx (a i))
      (fun j => (⇑c ∘ ⇑(finCongr hN)) (Fin.natAdd 2 j)) := by
    have h1 := hev (elementaryPositive Jx a')
    rw [ContinuousAlternatingMap.domDomCongr_apply, elementaryPositive_apply_self Jx hJ2,
      ha'e, ha'f] at h1
    rw [h1] at hT
    simpa using hT
  rw [top_apply_eq_mul_det (ContinuousAlternatingMap.domDomCongr (finCongr hN)
    (τ ∧[ℝ] wedgePow p fun i => elementaryPositive Jx (a i))) c ⇑b, hev τ]
  exact mul_nonneg (mul_nonneg (hτ e) hβnonneg)
    (ComplexManifold.IsComplexOriented.det_pos hc hb).le

/-- (L6) The closed strongly positive cone: `τ ∧ η ≥ 0` on a complex oriented basis
(closure and `p = 0` included). -/
theorem wedge_apply_nonneg_of_mem_stronglyPositiveCone [FiniteDimensional ℂ E] (Jx : E →L[ℝ] E)
    (hJx : ∀ v, Jx v = Complex.I • v) {p N : ℕ} (hN : 2 + 2 * p = N)
    (b : Module.Basis (Fin N) ℝ E) (hb : ComplexManifold.IsComplexOriented b)
    (τ : E [⋀^Fin 2]→L[ℝ] ℝ) (hτ : ∀ v, 0 ≤ τ ![v, Jx v])
    {η : E [⋀^Fin (2 * p)]→L[ℝ] ℝ} (hη : η ∈ stronglyPositiveCone Jx p) :
    0 ≤ ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] η) b := by
  have hadd : ∀ X Y : E [⋀^Fin (2 * p)]→L[ℝ] ℝ,
      ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] (X + Y)) b =
        ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] X) b +
          ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] Y) b := by
    intro X Y
    rw [ContinuousAlternatingMap.wedge_add, ContinuousAlternatingMap.domDomCongr_add,
      ContinuousAlternatingMap.add_apply]
  have hsmul : ∀ (r : ℝ) (X : E [⋀^Fin (2 * p)]→L[ℝ] ℝ),
      ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] (r • X)) b =
        r * ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] X) b := by
    intro r X
    rw [ContinuousAlternatingMap.wedge_smul, ContinuousAlternatingMap.domDomCongr_smul,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hzero : ContinuousAlternatingMap.domDomCongr (finCongr hN)
      (τ ∧[ℝ] (0 : E [⋀^Fin (2 * p)]→L[ℝ] ℝ)) b = 0 := by
    simp [wedge_zero_of_right, domDomCongr_zero']
  have hcont : Continuous fun X : E [⋀^Fin (2 * p)]→L[ℝ] ℝ =>
      ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] X) b :=
    (continuous_eval_const (⇑b ∘ ⇑(finCongr hN))).comp
      (ContinuousAlternatingMap.wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) τ).continuous
  have hhull : ∀ X ∈ PointedCone.hull ℝ (Set.range fun a : Fin p → (E →L[ℝ] ℝ) =>
      wedgePow p fun i => elementaryPositive Jx (a i)),
      0 ≤ ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] X) b := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX' =>
      obtain ⟨a, rfl⟩ := hX'
      exact wedge_wedgePow_elementary_apply_nonneg Jx hJx hN b hb τ hτ a
    | zero => exact le_of_eq hzero.symm
    | add X Y _ _ hX hY =>
      rw [hadd]
      exact add_nonneg hX hY
    | smul r X _ hX =>
      rw [← Nonneg.coe_smul, hsmul]
      exact mul_nonneg r.2 hX
  have hη' : η ∈ closure ((PointedCone.hull ℝ (Set.range fun a : Fin p → (E →L[ℝ] ℝ) =>
      wedgePow p fun i => elementaryPositive Jx (a i)) : Set (E [⋀^Fin (2 * p)]→L[ℝ] ℝ))) := hη
  exact closure_minimal (fun X hX => hhull X hX) (isClosed_le continuous_const hcont) hη'

/-- (L6′) Cast-tolerant version for a test degree `k = 2p` (as `m = 2 (n - 1)`). -/
theorem wedge_apply_nonneg_of_cast_mem_stronglyPositiveCone [FiniteDimensional ℂ E]
    (Jx : E →L[ℝ] E)
    (hJx : ∀ v, Jx v = Complex.I • v) {k p N : ℕ} (hk : k = 2 * p) (hN : 2 + k = N)
    (b : Module.Basis (Fin N) ℝ E) (hb : ComplexManifold.IsComplexOriented b)
    (τ : E [⋀^Fin 2]→L[ℝ] ℝ) (hτ : ∀ v, 0 ≤ τ ![v, Jx v]) {η : E [⋀^Fin k]→L[ℝ] ℝ}
    (hη : ContinuousAlternatingMap.domDomCongr (finCongr hk) η ∈ stronglyPositiveCone Jx p) :
    0 ≤ ContinuousAlternatingMap.domDomCongr (finCongr hN) (τ ∧[ℝ] η) b := by
  subst hk
  have h1 : ContinuousAlternatingMap.domDomCongr (finCongr (rfl : 2 * p = 2 * p)) η = η := by
    ext v
    rfl
  rw [h1] at hη
  exact wedge_apply_nonneg_of_mem_stronglyPositiveCone Jx hJx hN b hb τ hτ hη

end Complex

/-! ## §2′ (P1b) Private faithful copies of the production Hermitian normalization -/

section Normalization

/-- (P1b, PRIVATE FAITHFUL COPY) Production
`DifferentialGeometry.ComplexDifferential.MixedTrace.normalize_core`
(`RicciFlow/Analysis/Complex/ComplexMixedTraceVolume.lean` l.115–124 at 2eb2095a), statement
`∃ e : V ≃ₗ[ℂ] Model d, ∀ v w, c.inner v w = inner ℂ (e v) (e w)`, with the abbreviation
`Model d := EuclideanSpace ℂ (Fin d)` unfolded. -/
private theorem normalize_core {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (hd : Module.finrank ℂ V = d)
    (c : InnerProductSpace.Core ℂ V) :
    ∃ e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d), ∀ v w, c.inner v w = inner ℂ (e v) (e w) := by
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ V)
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hd)
  exact ⟨b.repr.toLinearEquiv, fun v w => (b.repr.inner_map_map v w).symm⟩

/-- (P1b, PRIVATE FAITHFUL COPY) Production
`DifferentialGeometry.ComplexDifferential.MixedTrace.hermitian_normalizing`
(`ComplexMixedTraceVolume.lean` l.126–177 at 2eb2095a), statement
`∃ e : V ≃ₗ[ℂ] Model d, ∀ v w, B v w = inner ℝ (e v) (e w)` for a symmetric, positive,
`I`-invariant real bilinear form `B`. Changes: `Model d` is unfolded to
`EuclideanSpace ℂ (Fin d)`, and the production private `complex_smul_decompose` (l.107, same
statement) is replaced by this file's public `complex_smul_decompose` (§2). -/
private theorem hermitian_normalizing {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {d : ℕ}
    (hd : Module.finrank ℂ V = d) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hI : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) :
    ∃ e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d), ∀ v w, B v w = inner ℝ (e v) (e w) := by
  have hj (v w : V) : B (Complex.I • v) w = -B v (Complex.I • w) := by
    have h := hI v (Complex.I • w)
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  let c : InnerProductSpace.Core ℂ V := {
    inner := fun v w => ⟨B v w, B (Complex.I • v) w⟩
    conj_inner_symm := by
      intro v w
      apply Complex.ext
      · exact hs w v
      · change -B (Complex.I • w) v = B (Complex.I • v) w
        calc
          _ = -B v (Complex.I • w) := congrArg (fun r : ℝ => -r) (hs _ _)
          _ = _ := (hj v w).symm
    re_inner_nonneg := by
      intro v
      by_cases hv : v = 0
      · subst v; simp
      · exact (hp v hv).le
    add_left := by intro v w z; apply Complex.ext <;> simp [smul_add, map_add]
    smul_left := by
      intro v w z
      rw [complex_smul_decompose]
      apply Complex.ext
      · simp [map_add, map_smul]
      · have hIv : Complex.I • (z.re • v + z.im • (Complex.I • v)) =
            z.re • (Complex.I • v) - z.im • v := by
          rw [smul_add, smul_comm Complex.I z.re v,
            smul_comm Complex.I z.im (Complex.I • v), smul_smul,
            Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
        change B (Complex.I • (z.re • v + z.im • (Complex.I • v))) w = _
        rw [hIv]
        simp [map_sub, map_smul]
        ring
    definite := by
      intro v hv
      by_contra hn
      have h := congrArg Complex.re hv
      exact (ne_of_gt (hp v hn)) h }
  obtain ⟨e, he⟩ := normalize_core hd c
  refine ⟨e, fun v w => ?_⟩
  have hr : inner ℝ (e v) (e w) = (inner ℂ (e v) (e w)).re := by
    simp only [PiLp.inner_apply, Complex.re_sum]
    rfl
  rw [hr]
  exact congrArg Complex.re (he v w)

/-- (P1r, new private helper) The real part of the complex inner product on one coordinate,
in the elementary-form shape. -/
private theorem inner_I_mul_re (z₀ z₁ : ℂ) :
    (inner ℂ (Complex.I * z₀) z₁).re =
      z₁.re * (Complex.I * z₀).re - z₀.re * (Complex.I * z₁).re := by
  rw [RCLike.inner_apply]
  simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

end Normalization

/-! ## §3 The original complex manifold -/

section Manifold

-- (P1r) Only the binders these lemmas use (`unusedSectionVars`), as in the parent's P002 repair;
-- `[FiniteDimensional ℂ E]` is explicit where it is used.
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open DifferentialGeometry.DifferentialForm (wedge)

/-- POINTWISE FC8 LEMMA on forms (feeds Output 4(i)): a semipositive (1,1) form wedged with
a strongly positive form of degree `2 (n - 1)` has nonnegative coefficient on every complex
oriented basis, at every point. -/
theorem wedge_apply_nonneg_of_isSemipositive11 [FiniteDimensional ℂ E] {n m : ℕ}
    (hm : m + 2 = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : ComplexManifold.IsComplexOriented b)
    {τ : Form E M 2} (hτ : IsSemipositive11 τ) (hmp : m = 2 * (n - 1))
    {η : Form E M m} (hη : IsStronglyPositive (castForm hmp η)) (x : M) :
    0 ≤ castForm (by omega : 2 + m = n * 2) (wedge τ η) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  -- transport the data at `x` to the model `E` (as the contract's O3 does)
  let Jx : E →L[ℝ] E := J x
  let τx : E [⋀^Fin 2]→L[ℝ] ℝ := τ x
  let ηx : E [⋀^Fin m]→L[ℝ] ℝ := η x
  have hJx : ∀ v : E, Jx v = Complex.I • v := fun v => canonicalJ_isComplexI x v
  have hτx : ∀ v : E, 0 ≤ τx ![v, Jx v] := fun v => hτ.2 x v
  have hηx : ContinuousAlternatingMap.domDomCongr (finCongr hmp) ηx ∈
      stronglyPositiveCone Jx (n - 1) := hη x
  exact wedge_apply_nonneg_of_cast_mem_stronglyPositiveCone Jx hJx hmp (by omega) b hb
    τx hτx hηx

/-- `h^p` read at a point is the pointwise wedge power. -/
theorem formWedgePow_apply (h : Form E M 2) (x : M) : ∀ p : ℕ,
    (formWedgePow h p x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * p)]→L[ℝ] ℝ) =
      wedgePow p (fun _ => (h x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ))
  | 0 => by
    ext v
    rfl
  | p + 1 => by
    have ih := formWedgePow_apply h x p
    change ContinuousAlternatingMap.domDomCongr (finCongr _)
        ((h x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) ∧[ℝ] formWedgePow h p x) = _
    rw [ih]
    rfl

/-- (L7) A positive (1,1) form is, at each point, a sum of elementary positive forms.
(P1b) POINTWISE normalization: at `x`, the positive `J`-invariant real bilinear form
`B v w = h x ![v, J x w]` on the model is normalized by the private copy of the production
`hermitian_normalizing`; no metric of the manifold is built. (P1r) The final evaluation is
carried out after transporting the goal to the model `E`. -/
theorem exists_eq_sum_elementaryPositive [FiniteDimensional ℂ E] (h : Form E M 2)
    (hinv : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), h x ![J x v, J x w] = h x ![v, w])
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < h x ![v, J x v]) (x : M) :
    ∃ a : Fin (Module.finrank ℂ E) → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ),
      (h x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) =
        ∑ k, elementaryPositive (J x) (a k) := by
  -- O3 (parent L1): `J x` is multiplication by `i`
  have hJx : ∀ v : E, (J x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) v =
      Complex.I • v := fun v => canonicalJ_isComplexI x v
  -- the positive `J`-invariant bilinear form `B v w = h x ![v, J x w]` on the model `E`
  let B : E →L[ℝ] E →L[ℝ] ℝ := twistBilin (V := E) (h x) (J x)
  have hB : ∀ v w : E, B v w = h x ![v, J x w] := fun v w =>
    twistBilin_apply (V := E) (h x) (J x) v w
  have hs : ∀ v w : E, B v w = B w v := by
    intro v w
    calc B v w = h x ![v, J x w] := hB v w
      _ = h x ![J x v, J x (J x w)] := (hinv x v (J x w)).symm
      _ = h x ![J x v, -w] :=
          congrArg (fun u => h x ![J x v, u]) (ComplexManifold.canonicalRealTangentJ_sq x w)
      _ = -h x ![J x v, w] := pair_neg_right (h x) (J x v) w
      _ = h x ![w, J x v] :=
          (congrArg Neg.neg (pair_skew (h x) (J x v) w)).trans (neg_neg _)
      _ = B w v := (hB w v).symm
  have hp : ∀ v : E, v ≠ 0 → 0 < B v v := fun v hv =>
    lt_of_lt_of_eq (hpos x v hv) (hB v v).symm
  have hI : ∀ v w : E, B (Complex.I • v) (Complex.I • w) = B v w := by
    intro v w
    calc B (Complex.I • v) (Complex.I • w) = h x ![J x v, J x (J x w)] := by
          rw [hB, ← hJx v, ← hJx w]
      _ = h x ![v, J x w] := hinv x v (J x w)
      _ = B v w := (hB v w).symm
  obtain ⟨e, he⟩ :=
    hermitian_normalizing (rfl : Module.finrank ℂ E = Module.finrank ℂ E) B hs hp hI
  -- (P1r) transport the data at `x` to the model `E` (as the contract's O3 does)
  let hx : E [⋀^Fin 2]→L[ℝ] ℝ := h x
  let Jx : E →L[ℝ] E := J x
  have heJ : ∀ v : E, e (Jx v) = Complex.I • e v := fun v =>
    (congrArg e (hJx v)).trans (e.map_smul Complex.I v)
  have heg : ∀ v w : E, hx ![v, w] = inner ℝ (e (Jx v)) (e w) := fun v w =>
    ((hinv x v w).symm.trans (hB (J x v) w).symm).trans (he (J x v) w)
  let eR : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) :=
    ((e.restrictScalars ℝ).toContinuousLinearEquiv :
      E ≃L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))
  let a : Fin (Module.finrank ℂ E) → (E →L[ℝ] ℝ) := fun k =>
    (Complex.reCLM.comp
      ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] ℂ).restrictScalars
        ℝ)).comp eR
  have ha : ∀ k (v : E), a k v = (e v k).re := fun _ _ => rfl
  have hr : ∀ z w : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)),
      inner ℝ z w = (inner ℂ z w).re := fun z w => by
    simp only [PiLp.inner_apply, Complex.re_sum]
    rfl
  refine ⟨a, ?_⟩
  change hx = ∑ k, elementaryPositive Jx (a k)
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.sum_apply, heg (v 0) (v 1), heJ, hr, PiLp.inner_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [elementaryPositive_apply]
  simp only [ha, heJ, PiLp.smul_apply, smul_eq_mul]
  exact inner_I_mul_re (e (v 0) k) (e (v 1) k)

/-- FC9/FC8 (feeds Output 6(iii)): wedge powers of a positive real (1,1) form are strongly
positive at every point (in the hull itself). -/
theorem isStronglyPositive_formWedgePow [FiniteDimensional ℂ E] (h : Form E M 2)
    (hinv : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), h x ![J x v, J x w] = h x ![v, w])
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < h x ![v, J x v]) (p : ℕ) :
    IsStronglyPositive (formWedgePow h p) := by
  intro x
  obtain ⟨a, ha⟩ := exists_eq_sum_elementaryPositive h hinv hpos x
  rw [formWedgePow_apply h x p, ha]
  exact subset_closure (wedgePow_const_sum_mem_hull (J x) a p)

/-- The Output 6 hypothesis shape. -/
theorem isStronglyPositive_formWedgePow_of_isClosedReal11 [FiniteDimensional ℂ E]
    {h : Form E M 2} (hh : IsClosedReal11 h)
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < h x ![v, J x v]) (p : ℕ) :
    IsStronglyPositive (formWedgePow h p) :=
  isStronglyPositive_formWedgePow h hh.2 hpos p

end Manifold

end ComplexManifold.PotentialCurrent.PositiveCone
