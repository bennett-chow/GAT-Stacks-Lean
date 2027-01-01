/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Image
/-! # Diagonal subsequences of nested subsequences
Suppose that for every index `k`, every subsequence of the natural numbers has a further
subsequence with property `P k`, and that each `P k` survives passing to further subsequences.
The nested subsequences `φ₀ = id`, `φₖ₊₁ = φₖ ∘ ψₖ` with `P k (φₖ₊₁)` give the diagonal
subsequence `d j = φⱼ₊₁ j`, whose tail from `k` on is a subsequence of `φₖ₊₁`, hence has
property `P k`. This is the diagonal argument of journal Theorem 6.20 (Bamler, Invent. Math.
233, 2023, p. 1221).
-/
open Set
namespace StrictMono

/-- A strictly monotone sequence of natural numbers all of whose values lie in the range of
another strictly monotone sequence is a subsequence of it. -/
theorem exists_strictMono_comp_eq_of_forall_mem_range {f e : ℕ → ℕ} (hf : StrictMono f)
    (he : StrictMono e) (hrange : ∀ j, e j ∈ range f) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ e = f ∘ ρ := by
  choose ρ hρ using hrange
  refine ⟨ρ, fun i j hij => ?_, funext fun j => (hρ j).symm⟩
  rw [← hf.lt_iff_lt, hρ, hρ]
  exact he hij
end StrictMono

/-- The diagonal argument for nested subsequences. If for every index `k` every strictly
monotone sequence `g` has a further strictly monotone subsequence `g ∘ ψ` with property `P k`,
and each `P k` passes from a strictly monotone sequence to all its strictly monotone
subsequences, then one strictly monotone sequence `d` has, for every `k`, its tail from `k` on
with property `P k`. -/
theorem exists_strictMono_diagonal {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ k (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (g ∘ ψ))
    (hsub : ∀ k (f : ℕ → ℕ), StrictMono f → P k f →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → P k (f ∘ ψ)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ k, P k fun j => d (j + k) := by
  choose ψ hψ hP using hstep
  let θ : ℕ → {f : ℕ → ℕ // StrictMono f} := fun k =>
    Nat.rec (motive := fun _ => {f : ℕ → ℕ // StrictMono f}) ⟨id, strictMono_id⟩
      (fun k f => ⟨f.1 ∘ ψ k f.1 f.2, f.2.comp (hψ k f.1 f.2)⟩) k
  have hθ (k : ℕ) : (θ (k + 1)).1 = (θ k).1 ∘ ψ k (θ k).1 (θ k).2 := rfl
  have hPθ (k : ℕ) : P k (θ (k + 1)).1 := by
    rw [hθ k]
    exact hP k _ _
  have hrange (k m : ℕ) (hkm : k ≤ m) : range (θ m).1 ⊆ range (θ k).1 := by
    induction m, hkm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih =>
      refine subset_trans ?_ ih
      rintro _ ⟨i, rfl⟩
      exact ⟨ψ m (θ m).1 (θ m).2 i, by rw [hθ m]; rfl⟩
  let d : ℕ → ℕ := fun j => (θ (j + 1)).1 j
  have hd : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change (θ (j + 1)).1 j < (θ (j + 1 + 1)).1 (j + 1)
    rw [hθ (j + 1)]
    exact ((θ (j + 1)).2 (Nat.lt_succ_self j)).trans_le
      ((θ (j + 1)).2.monotone ((hψ _ _ _).id_le (j + 1)))
  refine ⟨d, hd, fun k => ?_⟩
  have htail : StrictMono fun j => d (j + k) := hd.comp fun a b hab => Nat.add_lt_add_right hab k
  obtain ⟨ρ, hρ, heq⟩ := (θ (k + 1)).2.exists_strictMono_comp_eq_of_forall_mem_range htail
    fun j => hrange (k + 1) (j + k + 1) (by omega) ⟨j + k, rfl⟩
  rw [heq]
  exact hsub k _ (θ (k + 1)).2 (hPθ k) ρ hρ
