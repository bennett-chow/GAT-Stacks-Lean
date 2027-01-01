/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Continuation.KirbySiebenmannKisterExhaustion.Preservation
public import Smoothability.Topology.StabilizedEmbeddingFamily

/-! # Recursive original Kister embedding stages

At stage n one continuous family over the entire original parameter space is
chosen, using radii n, n+1, n+1, n+2. The certified recursion retains all larger
integer-disk comparisons. No pointwise choice of a parameter-dependent family,
real-radius seed comparison, or final range-equality premise is used.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), pp.194--195, the first recursive exhaustion.
Primary scan: work/ks-references/Kister1964Microbundles.pdf.
This constructs the stages and their stabilized endpoint; it does not glue
the intervening time intervals or prove the complete microbundle reduction.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.KisterEngulfing

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The original recursive stages, one actual compact-open family at every
integer step, and their actual stabilized endpoint. All-time disk comparisons
are retained for every integer m ≥ n+2; the next-stage input only needs the
corresponding stage comparisons for m ≥ n+1. The surjectivity locus is preserved
at each finite stage and throughout every intervening step. At the stabilized
endpoint, equality with the original range of g follows from finite engulfing.

The hypotheses on the seed involve integer disks only. Both zero-dimensional
models and empty parameter spaces are allowed. -/
theorem exists_recursiveStages (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hh : ∀ p, IsOpenEmbedding (h p))
    (hgzero : ∀ p, g p 0 = 0) (hhzero : ∀ p, h p 0 = 0)
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hdisks : ∀ (m : ℕ) p, h p '' closedBall (0 : E) (m : ℝ) ⊆
      g p '' closedBall (0 : E) (m : ℝ)) :
    ∃ f : ℕ → C(P, C(E, E)), ∃ A : ℕ → C(P × I, C(E, E)),
      ∃ F : C(P, C(E, E)),
      f 0 = h ∧
      (∀ n p, IsOpenEmbedding (f n p) ∧ f n p 0 = 0 ∧
        range (f n p) ⊆ range (g p) ∧
        (Function.Surjective (f n p) ↔ Function.Surjective (h p))) ∧
      (∀ n p t, IsOpenEmbedding (A n (p, t)) ∧ A n (p, t) 0 = 0 ∧
        range (A n (p, t)) ⊆ range (g p) ∧
        (Function.Surjective (A n (p, t)) ↔ Function.Surjective (h p))) ∧
      (∀ n p, A n (p, 0) = f n p ∧ A n (p, 1) = f (n + 1) p) ∧
      (∀ n p t, Set.EqOn (A n (p, t)) (f n p)
        (closedBall (0 : E) (n : ℝ))) ∧
      (∀ n p, Set.EqOn (f (n + 1) p) (f n p)
        (closedBall (0 : E) (n : ℝ))) ∧
      (∀ (n m : ℕ), n + 1 ≤ m → ∀ p,
        f n p '' closedBall (0 : E) (m : ℝ) ⊆
          g p '' closedBall (0 : E) (m : ℝ)) ∧
      (∀ (n m : ℕ), n + 2 ≤ m → ∀ p t,
        A n (p, t) '' closedBall (0 : E) (m : ℝ) ⊆
          g p '' closedBall (0 : E) (m : ℝ)) ∧
      (∀ n p, g p '' closedBall (0 : E) ((n + 1 : ℕ) : ℝ) ⊆
        f (n + 1) p '' closedBall (0 : E) ((n + 1 : ℕ) : ℝ)) ∧
      (∀ p, IsOpenEmbedding (F p) ∧ F p 0 = 0 ∧ range (F p) = range (g p)) ∧
      (∀ n p, Set.EqOn (F p) (f n p) (closedBall (0 : E) (n : ℝ))) := by
  classical
  -- This is an internal subtype of constructed stages, not supplied data.
  let Stage (n : ℕ) := {k : C(P, C(E, E)) //
    (∀ p, IsOpenEmbedding (k p) ∧ k p 0 = 0 ∧ range (k p) ⊆ range (g p) ∧
      (Function.Surjective (k p) ↔ Function.Surjective (h p))) ∧
    (∀ m : ℕ, n + 1 ≤ m → ∀ p,
      k p '' closedBall (0 : E) (m : ℝ) ⊆
        g p '' closedBall (0 : E) (m : ℝ))}
  -- The single existential is over a continuous family on all of P × I.
  let StepCondition (n : ℕ) (k : C(P, C(E, E))) (B : C(P × I, C(E, E))) :=
    (∀ p t, IsOpenEmbedding (B (p, t)) ∧ B (p, t) 0 = 0) ∧
    (∀ p, B (p, 0) = k p) ∧
    (∀ p t, Set.EqOn (B (p, t)) (k p) (closedBall (0 : E) (n : ℝ))) ∧
    (∀ p t, range (B (p, t)) ⊆ range (g p)) ∧
    (∀ p, g p '' closedBall (0 : E) ((n + 1 : ℕ) : ℝ) ⊆
      B (p, 1) '' closedBall (0 : E) ((n + 1 : ℕ) : ℝ)) ∧
    (∀ p t R, ((n + 2 : ℕ) : ℝ) ≤ R →
      k p '' closedBall (0 : E) R ⊆ g p '' closedBall (0 : E) R →
      B (p, t) '' closedBall (0 : E) R ⊆ g p '' closedBall (0 : E) R) ∧
    (∀ p t, Function.Surjective (B (p, t)) ↔ Function.Surjective (k p))
  have hexists (n : ℕ) (s : Stage n) : ∃ B, StepCondition n s.val B := by
    exact exists_embeddingStep_surjective g s.val hg (fun p => (s.property.1 p).1)
      hgzero (fun p => (s.property.1 p).2.1) (fun p => (s.property.1 p).2.2.1)
      (ContinuousMap.const P (n : ℝ))
      (ContinuousMap.const P ((n + 1 : ℕ) : ℝ))
      (ContinuousMap.const P ((n + 1 : ℕ) : ℝ))
      (ContinuousMap.const P ((n + 2 : ℕ) : ℝ))
      (fun _ => Nat.cast_nonneg n)
      (fun _ => by
        change (n : ℝ) < ((n + 1 : ℕ) : ℝ)
        exact_mod_cast Nat.lt_succ_self n)
      (fun _ => by
        change ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ)
        exact_mod_cast Nat.lt_succ_self (n + 1))
      (s.property.2 (n + 1) le_rfl)
  let selected (n : ℕ) (s : Stage n) : C(P × I, C(E, E)) :=
    Classical.choose (hexists n s)
  have hselected (n : ℕ) (s : Stage n) : StepCondition n s.val (selected n s) :=
    Classical.choose_spec (hexists n s)
  let initial : Stage 0 :=
    ⟨h, ⟨fun p => ⟨hh p, hhzero p, hrange p, Iff.rfl⟩,
      fun m _ p => hdisks m p⟩⟩
  let next (n : ℕ) (s : Stage n) : Stage (n + 1) := by
    let k : C(P, C(E, E)) := (selected n s).comp
      (⟨fun p => (p, (1 : I)), continuous_id.prodMk continuous_const⟩ : C(P, P × I))
    have hs := hselected n s
    refine ⟨k, ?_, ?_⟩
    · intro p
      exact ⟨(hs.1 p 1).1, (hs.1 p 1).2, hs.2.2.2.1 p 1,
        (hs.2.2.2.2.2.2 p 1).trans ((s.property.1 p).2.2.2)⟩
    · intro m hnm p
      have hnm' : n + 2 ≤ m := by simpa [Nat.add_assoc] using hnm
      exact hs.2.2.2.2.2.1 p 1 (m : ℝ) (Nat.cast_le.mpr hnm')
        (s.property.2 m (by omega) p)
  let states : (n : ℕ) → Stage n := Nat.rec (motive := Stage) initial next
  let f : ℕ → C(P, C(E, E)) := fun n => (states n).val
  let A : ℕ → C(P × I, C(E, E)) := fun n => selected n (states n)
  have hA (n : ℕ) : StepCondition n (f n) (A n) := hselected n (states n)
  have hend (n : ℕ) (p : P) : A n (p, 1) = f (n + 1) p := rfl
  have hstage (n : ℕ) (p : P) :
      IsOpenEmbedding (f n p) ∧ f n p 0 = 0 ∧ range (f n p) ⊆ range (g p) ∧
        (Function.Surjective (f n p) ↔ Function.Surjective (h p)) :=
    (states n).property.1 p
  have hadjacent (n : ℕ) (p : P) : Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ)) := by
    rw [← hend]
    exact (hA n).2.2.1 p 1
  have hengulf (n : ℕ) (p : P) :
      g p '' closedBall (0 : E) (n : ℝ) ⊆
        f n p '' closedBall (0 : E) (n : ℝ) := by
    cases n with
    | zero =>
      rintro y ⟨x, hx, rfl⟩
      have hxzero : x = 0 := by simpa using hx
      subst x
      refine ⟨0, by simp, ?_⟩
      exact (hstage 0 p).2.1.trans (hgzero p).symm
    | succ n =>
      rw [← hend]
      exact (hA n).2.2.2.2.1 p
  let F : C(P, C(E, E)) := StabilizedEmbeddingFamily.family f hadjacent
  refine ⟨f, A, F, rfl, hstage, ?_, ?_, ?_, hadjacent, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p t
    exact ⟨((hA n).1 p t).1, ((hA n).1 p t).2, (hA n).2.2.2.1 p t,
      ((hA n).2.2.2.2.2.2 p t).trans ((hstage n p).2.2.2)⟩
  · intro n p
    exact ⟨(hA n).2.1 p, hend n p⟩
  · intro n p t
    exact (hA n).2.2.1 p t
  · intro n m hnm p
    exact (states n).property.2 m hnm p
  · intro n m hnm p t
    exact (hA n).2.2.2.2.2.1 p t (m : ℝ) (Nat.cast_le.mpr hnm)
      ((states n).property.2 m (by omega) p)
  · intro n p
    exact hengulf (n + 1) p
  · intro p
    exact ⟨StabilizedEmbeddingFamily.isOpenEmbedding_family f hadjacent
      (fun n q => (hstage n q).1) p,
      StabilizedEmbeddingFamily.family_zero f hadjacent (fun q => (hstage 0 q).2.1) p,
      StabilizedEmbeddingFamily.range_family_eq f hadjacent g
        (fun n q => (hstage n q).2.2.1) hengulf p⟩
  · intro n p
    exact StabilizedEmbeddingFamily.family_eqOn_closedBall f hadjacent n p

end Smoothability.KisterEngulfing
