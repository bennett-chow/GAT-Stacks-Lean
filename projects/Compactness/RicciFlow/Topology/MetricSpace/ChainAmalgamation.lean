/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.GeneralAmalgamation
import Mathlib.Topology.MetricSpace.Completion

/-!
# Finite chains of arbitrary metric spaces in one complete ambient

This file proves the finite-chain case of journal Lemma 2.12 ("Combining
isometric embeddings") of Bamler, *Compactness theory of the space of Super Ricci
flows* (Invent. Math. 233, 2023, p. 1132; arXiv label `Lem_combining_embeddings`)
for arbitrary metric spaces. No separability, completeness or nonemptiness is
imposed on the ambients or on the overlaps, and every overlap may be empty. One
complete target is chosen before all indices, and every entire original ambient
embeds into it isometrically.

## Source dictionary

The source chain has ambients `Z_{i,i+1}` (`0 ≤ i < N`), overlaps `X_i`
(`0 < i < N`) and isometric embeddings `φ_{i,+} : X_i → Z_{i-1,i}` and
`φ_{i,-} : X_i → Z_{i,i+1}`. Here `N = n + 1`; the ambient `Z_{k,k+1}` is `Z k`
for `k : Fin (n + 1)`, the overlap `X_{k+1}` is `X k` for `k : Fin n`, and
`φ_{k+1,+}`, `φ_{k+1,-}` are `plus k : X k → Z k.castSucc` and
`minus k : X k → Z k.succ`. The source case `N ≥ 2` is `n ≥ 1`; the theorems
also cover the trivial case `n = 0`.

## Index correction

The printed conclusion `φ̃_i = ψ_{i,i+1} ∘ φ_{i+1,-}` and
`φ̃_{i+1} = ψ_{i,i+1} ∘ φ_{i+1,+}` for all `0 ≤ i < N` is inconsistent:
`φ_{i+1,-}` takes values in `Z_{i+1,i+2}`, not in the domain `Z_{i,i+1}` of
`ψ_{i,i+1}`, and `φ̃_0`, `φ̃_N` do not exist. The corrected equations, for each
actual overlap `X_i` with `0 < i < N`, are `φ̃_i = ψ_{i-1,i} ∘ φ_{i,+}` and
`φ̃_i = ψ_{i,i+1} ∘ φ_{i,-}`; here `φ k = ψ k.castSucc ∘ plus k` and
`φ k = ψ k.succ ∘ minus k`.

## Main results

* `Metric.exists_complete_amalgam`: the case `N = 2`, in independent universes.
* `Metric.exists_chain_amalgam`: successive binary gluing of a finite chain.
* `Metric.exists_complete_chain_amalgam`: journal Lemma 2.12 for finite chains.
* `Metric.exists_complete_separable_restriction`: the closure of countably many
  separable isometric images is a complete separable subspace through which all
  maps factor.
* `Metric.exists_complete_separable_chain_amalgam`: the separable specialization.
-/

open Set Function TopologicalSpace

universe u v w

namespace Metric

/-- **Journal Lemma 2.12 for `N = 2`.** Two arbitrary metric spaces with an
isometrically embedded common overlap, possibly empty, embed isometrically into
one complete metric space, and the two embeddings of the overlap agree. The
three spaces may lie in independent universes. -/
theorem exists_complete_amalgam
    {X : Type u} {Y : Type v} {O : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace O]
    {f : O → X} {g : O → Y} (hf : Isometry f) (hg : Isometry g) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (_ : CompleteSpace Z)
      (i : X → Z) (j : Y → Z) (φ : O → Z),
      Isometry i ∧ Isometry j ∧ Isometry φ ∧ φ = i ∘ f ∧ φ = j ∘ g := by
  obtain ⟨Z, _, i, j, hi, hj, hij⟩ := exists_amalgam hf hg
  let c : Z → UniformSpace.Completion Z := UniformSpace.Completion.coe'
  have hc : Isometry c := UniformSpace.Completion.coe_isometry
  refine ⟨UniformSpace.Completion Z, inferInstance, inferInstance, c ∘ i, c ∘ j, c ∘ i ∘ f,
    hc.comp hi, hc.comp hj, hc.comp (hi.comp hf), rfl, ?_⟩
  rw [hij]
  rfl

/-- **Successive binary gluing of a finite chain.** Arbitrary metric spaces
`Z 0, …, Z n`, whose consecutive members `Z k.castSucc` and `Z k.succ` share an
isometrically embedded overlap `X k` (possibly empty), embed isometrically into
one metric space in the universe of the ambients. Both embeddings of every
overlap become the same map `φ k`. -/
theorem exists_chain_amalgam :
    ∀ (n : ℕ) (Z : Fin (n + 1) → Type u) (X : Fin n → Type v)
      [∀ k, MetricSpace (Z k)] [∀ k, MetricSpace (X k)]
      (plus : ∀ k, X k → Z k.castSucc) (minus : ∀ k, X k → Z k.succ),
      (∀ k, Isometry (plus k)) → (∀ k, Isometry (minus k)) →
      ∃ (W : Type u) (_ : MetricSpace W) (ψ : ∀ k, Z k → W) (φ : ∀ k, X k → W),
        (∀ k, Isometry (ψ k)) ∧ (∀ k, Isometry (φ k)) ∧
        (∀ k, φ k = ψ k.castSucc ∘ plus k) ∧ ∀ k, φ k = ψ k.succ ∘ minus k
  | 0, Z, X, _, _, _, _, _, _ => by
    refine ⟨Z (Fin.last 0), inferInstance,
      Fin.lastCases (motive := fun k => Z k → Z (Fin.last 0)) id (fun k => k.elim0),
      fun k => k.elim0, ?_, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
    intro k
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact isometry_id
    | cast k => exact k.elim0
  | n + 1, Z, X, _, _, plus, minus, hplus, hminus => by
    obtain ⟨W₀, _, ψ₀, φ₀, hψ₀, hφ₀, hp₀, hm₀⟩ := exists_chain_amalgam n
      (fun k => Z k.castSucc) (fun k => X k.castSucc)
      (fun k => plus k.castSucc) (fun k => minus k.castSucc)
      (fun k => hplus k.castSucc) (fun k => hminus k.castSucc)
    obtain ⟨W, _, i, j, hi, hj, hij⟩ :=
      exists_amalgam ((hψ₀ (Fin.last n)).comp (hplus (Fin.last n))) (hminus (Fin.last n))
    let ψ : ∀ k, Z k → W := Fin.lastCases (motive := fun k => Z k → W) j (fun k => i ∘ ψ₀ k)
    let φ : ∀ k, X k → W := Fin.lastCases (motive := fun k => X k → W)
      (i ∘ ψ₀ (Fin.last n) ∘ plus (Fin.last n)) (fun k => i ∘ φ₀ k)
    have hψlast : ψ (Fin.last n).succ = j := Fin.lastCases_last
    have hψcast (k : Fin (n + 1)) : ψ k.castSucc = i ∘ ψ₀ k := Fin.lastCases_castSucc k
    have hφlast : φ (Fin.last n) = i ∘ ψ₀ (Fin.last n) ∘ plus (Fin.last n) :=
      Fin.lastCases_last
    have hφcast (k : Fin n) : φ k.castSucc = i ∘ φ₀ k := Fin.lastCases_castSucc k
    refine ⟨W, inferInstance, ψ, φ, ?_, ?_, ?_, ?_⟩
    · intro k
      induction k using Fin.lastCases with
      | last => exact hψlast ▸ hj
      | cast k => exact (hψcast k).symm ▸ hi.comp (hψ₀ k)
    · intro k
      induction k using Fin.lastCases with
      | last => exact hφlast.symm ▸ hi.comp ((hψ₀ _).comp (hplus _))
      | cast k => exact (hφcast k).symm ▸ hi.comp (hφ₀ k)
    · intro k
      induction k using Fin.lastCases with
      | last => rw [hφlast, hψcast]; rfl
      | cast k => rw [hφcast, hψcast, hp₀ k]; rfl
    · intro k
      induction k using Fin.lastCases with
      | last => rw [hφlast, hψlast]; exact hij
      | cast k =>
        have hsucc : ψ k.castSucc.succ = i ∘ ψ₀ k.succ := hψcast k.succ
        rw [hφcast, hm₀ k, hsucc]
        rfl

/-- **Journal Lemma 2.12, finite chains (corrected indices).** Arbitrary metric
spaces `Z 0, …, Z n` (the source `Z_{k,k+1}`, with `N = n + 1`) whose consecutive
members share isometrically embedded overlaps `X k` (the source `X_{k+1}`,
possibly empty) embed into ONE complete metric space `W`, chosen before all
indices. Every entire ambient `Z k` embeds by an isometry `ψ k`, every overlap
by an isometry `φ k`, and `φ k = ψ k.castSucc ∘ plus k = ψ k.succ ∘ minus k`. -/
theorem exists_complete_chain_amalgam (n : ℕ) (Z : Fin (n + 1) → Type u)
    (X : Fin n → Type v) [∀ k, MetricSpace (Z k)] [∀ k, MetricSpace (X k)]
    (plus : ∀ k, X k → Z k.castSucc) (minus : ∀ k, X k → Z k.succ)
    (hplus : ∀ k, Isometry (plus k)) (hminus : ∀ k, Isometry (minus k)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompleteSpace W)
      (ψ : ∀ k, Z k → W) (φ : ∀ k, X k → W),
      (∀ k, Isometry (ψ k)) ∧ (∀ k, Isometry (φ k)) ∧
      (∀ k, φ k = ψ k.castSucc ∘ plus k) ∧ ∀ k, φ k = ψ k.succ ∘ minus k := by
  obtain ⟨W, _, ψ, φ, hψ, hφ, hp, hm⟩ := exists_chain_amalgam n Z X plus minus hplus hminus
  let c : W → UniformSpace.Completion W := UniformSpace.Completion.coe'
  have hc : Isometry c := UniformSpace.Completion.coe_isometry
  refine ⟨UniformSpace.Completion W, inferInstance, inferInstance, fun k => c ∘ ψ k,
    fun k => c ∘ φ k, fun k => hc.comp (hψ k), fun k => hc.comp (hφ k),
    fun k => congrArg (c ∘ ·) (hp k), fun k => congrArg (c ∘ ·) (hm k)⟩

/-- **Separable restriction.** Let countably many separable metric spaces embed
isometrically into a complete metric space `W`. The closure of the union of
their images is a complete separable metric space, in the universe of `W`,
through whose isometric inclusion every given embedding factors. This is the
step "pass to the completion of `⋃ φ_i(X_i)`" in the source. -/
theorem exists_complete_separable_restriction {ι : Type*} [Countable ι]
    {W : Type u} [MetricSpace W] [CompleteSpace W] (E : ι → Type v)
    [∀ i, MetricSpace (E i)] [∀ i, SeparableSpace (E i)]
    (ψ : ∀ i, E i → W) (hψ : ∀ i, Isometry (ψ i)) :
    ∃ (S : Type u) (_ : MetricSpace S) (_ : CompleteSpace S) (_ : SeparableSpace S)
      (e : S → W) (ψ' : ∀ i, E i → S),
      Isometry e ∧ (∀ i, Isometry (ψ' i)) ∧ ∀ i, e ∘ ψ' i = ψ i := by
  let s : Set W := closure (⋃ i, range (ψ i))
  have hsep : IsSeparable s :=
    (IsSeparable.iUnion fun i => isSeparable_range (hψ i).continuous).closure
  have hS : SeparableSpace s := hsep.separableSpace
  have hC : CompleteSpace s := IsClosed.completeSpace_coe (hs := isClosed_closure)
  refine ⟨s, inferInstance, hC, hS, Subtype.val,
    fun i x => ⟨ψ i x, subset_closure (mem_iUnion.2 ⟨i, mem_range_self x⟩)⟩,
    isometry_subtype_coe, fun i => Isometry.of_dist_eq fun x y => (hψ i).dist_eq x y,
    fun _ => rfl⟩

/-- **Separable specialization of the finite chain lemma.** If every ambient is
separable, the common complete target of `exists_complete_chain_amalgam` can
moreover be chosen separable, with the same commuting equations. -/
theorem exists_complete_separable_chain_amalgam (n : ℕ) (Z : Fin (n + 1) → Type u)
    (X : Fin n → Type v) [∀ k, MetricSpace (Z k)] [∀ k, MetricSpace (X k)]
    [∀ k, SeparableSpace (Z k)]
    (plus : ∀ k, X k → Z k.castSucc) (minus : ∀ k, X k → Z k.succ)
    (hplus : ∀ k, Isometry (plus k)) (hminus : ∀ k, Isometry (minus k)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompleteSpace W) (_ : SeparableSpace W)
      (ψ : ∀ k, Z k → W) (φ : ∀ k, X k → W),
      (∀ k, Isometry (ψ k)) ∧ (∀ k, Isometry (φ k)) ∧
      (∀ k, φ k = ψ k.castSucc ∘ plus k) ∧ ∀ k, φ k = ψ k.succ ∘ minus k := by
  obtain ⟨W, _, _, ψ, φ, hψ, -, hp, hm⟩ :=
    exists_complete_chain_amalgam n Z X plus minus hplus hminus
  obtain ⟨S, _, hC, hS, e, ψ', he, hψ', heψ⟩ := exists_complete_separable_restriction Z ψ hψ
  refine ⟨S, inferInstance, hC, hS, ψ', fun k => ψ' k.castSucc ∘ plus k, hψ',
    fun k => (hψ' _).comp (hplus k), fun _ => rfl, fun k => ?_⟩
  funext x
  apply he.injective
  have h₁ := congrFun (heψ k.castSucc) (plus k x)
  have h₂ := congrFun (heψ k.succ) (minus k x)
  have h₃ := congrFun ((hp k).symm.trans (hm k)) x
  simp only [comp_apply] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

end Metric
