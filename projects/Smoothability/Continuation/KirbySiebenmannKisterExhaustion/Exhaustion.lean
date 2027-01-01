/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Continuation.KirbySiebenmannKisterExhaustion.Gluing
public import Smoothability.Topology.StabilizedEmbeddingTime
public import Continuation.KirbySiebenmannKisterExhaustion.Recursive

/-! # The first actual Kister exhaustion on the closed time interval

Consecutive original embedding stages are glued at the dyadic cutoffs. Their
closed-disk stabilization proves continuity and open embedding at time one by
the accepted clamped-stage extension. The endpoint is identified with the
actual stabilized recursive endpoint, using its exact closed-disk equations.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), Proposition 5 on p.194 and the first exhaustion on
pp.194--195. Primary scan: work/ks-references/Kister1964Microbundles.pdf.
This constructs the first exhaustion, not the second radial deformation or
the full microbundle reduction theorem.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.StabilizedEmbeddingTime

/-- The actual dyadic cutoffs are strictly increasing. -/
theorem dyadicTime_strictMono : StrictMono dyadicTime := by
  apply strictMono_nat_of_lt_succ
  intro n
  change 1 - (1 / 2 : ℝ) ^ n < 1 - (1 / 2 : ℝ) ^ (n + 1)
  rw [pow_succ]
  have hp : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  linarith

/-- The first original dyadic cutoff is zero. -/
theorem dyadicTime_zero : (dyadicTime 0).val = 0 := by
  simp [dyadicTime]

end Smoothability.StabilizedEmbeddingTime

namespace Smoothability.SequentialTimeGluing

open StabilizedEmbeddingTime

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]

/-- Every original cutoff recovers the left endpoint of its actual stage. -/
theorem family_cutoff (τ : ℕ → BeforeOne) (hτ : StrictMono τ)
    (hzero : (τ 0).val = 0) (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n)
    (A : ℕ → C(P × I, Y))
    (hend : ∀ n p, A n (p, 1) = A (n + 1) (p, 0)) (n : ℕ) (p : P) :
    family τ hτ hzero hcofinal A hend (p, τ n) = A n (p, 0) := by
  rw [family_eq_piece τ hτ hzero hcofinal A hend n _
    ⟨le_rfl, hτ.monotone (Nat.le_succ n)⟩, localTime_left]

variable {E : Type*} [NormedAddCommGroup E]

/-- Actual agreement throughout each stage yields closed-disk stabilization
of the entire glued family. The shared-endpoint case is retained explicitly,
so no strict-cutoff or open-disk weakening is needed. -/
theorem family_stable (τ : ℕ → BeforeOne) (hτ : StrictMono τ)
    (hzero : (τ 0).val = 0) (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n)
    (f : ℕ → C(P, C(E, E))) (A : ℕ → C(P × I, C(E, E)))
    (hend : ∀ n p, A n (p, 1) = A (n + 1) (p, 0))
    (hstart : ∀ n p, A n (p, 0) = f n p)
    (hinner : ∀ n p t, Set.EqOn (A n (p, t)) (f n p)
      (closedBall (0 : E) (n : ℝ))) (n : ℕ) (p : P) (t : BeforeOne)
    (hnt : τ n ≤ t) :
    Set.EqOn (family τ hτ hzero hcofinal A hend (p, t))
      (family τ hτ hzero hcofinal A hend (p, τ n))
      (closedBall (0 : E) (n : ℝ)) := by
  have hadjacent (m : ℕ) (q : P) : Set.EqOn (f (m + 1) q) (f m q)
      (closedBall (0 : E) (m : ℝ)) := by
    rw [← hstart (m + 1) q, ← hend m q]
    exact hinner m q 1
  have hcut : family τ hτ hzero hcofinal A hend (p, τ n) = f n p :=
    (family_cutoff τ hτ hzero hcofinal A hend n p).trans (hstart n p)
  obtain ⟨m, hm⟩ := iUnion_eq_univ_iff.mp
    (strip_cover (P := P) τ hτ.monotone hzero hcofinal) (p, t)
  by_cases hnm : n ≤ m
  · rw [hcut, family_eq_piece τ hτ hzero hcofinal A hend m (p, t) hm]
    intro x hx
    exact (hinner m p (localTime τ m t)
      (closedBall_subset_closedBall (Nat.cast_le.mpr hnm) hx)).trans
      (StabilizedEmbeddingFamily.eqOn_closedBall_of_le f hadjacent n m hnm p hx)
  · have ht : t = τ n := le_antisymm
      (hm.2.trans (hτ.monotone (by omega))) hnt
    rw [ht]
    exact Set.eqOn_refl _ _

end Smoothability.SequentialTimeGluing

namespace Smoothability.KisterEngulfing

open StabilizedEmbeddingTime

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first actual Kister exhaustion. The original seed is retained at
time zero, the original comparison range is obtained at time one, and every
fibre is an origin-fixing open embedding in the original model. Before time
one the surjectivity locus is exactly that of the original seed; an onto seed
stays onto also at time one. The latter assertion uses the proved endpoint
range equality and the original seed range inclusion.

The returned stages are the actual selected recursive stages. Their cutoff
values and closed-disk tail equations hold including the limiting time. -/
theorem exists_firstExhaustion (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hh : ∀ p, IsOpenEmbedding (h p))
    (hgzero : ∀ p, g p 0 = 0) (hhzero : ∀ p, h p 0 = 0)
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (hdisks : ∀ (m : ℕ) p, h p '' closedBall (0 : E) (m : ℝ) ⊆
      g p '' closedBall (0 : E) (m : ℝ)) :
    ∃ f : ℕ → C(P, C(E, E)), ∃ α : C(P × I, C(E, E)),
      f 0 = h ∧
      (∀ n p, α (p, toUnit (dyadicTime n)) = f n p) ∧
      (∀ n p (t : I), (dyadicTime n).val ≤ (t : ℝ) →
        Set.EqOn (α (p, t)) (f n p) (closedBall (0 : E) (n : ℝ))) ∧
      (∀ p t, IsOpenEmbedding (α (p, t)) ∧ α (p, t) 0 = 0 ∧
        range (α (p, t)) ⊆ range (g p)) ∧
      (∀ p, α (p, 0) = h p) ∧
      (∀ p, range (α (p, 1)) = range (g p)) ∧
      (∀ p (t : I), (t : ℝ) < 1 →
        (Function.Surjective (α (p, t)) ↔ Function.Surjective (h p))) ∧
      (∀ p, Function.Surjective (h p) → ∀ t, Function.Surjective (α (p, t))) := by
  obtain ⟨f, A, F, hfzero, _hf, hA, hends, hinner, _hadjacent,
    _hdisks, _hAdisks, _hengulf, hF, hFdisk⟩ :=
    exists_recursiveStages g h hg hh hgzero hhzero hrange hdisks
  have hjoin (n : ℕ) (p : P) : A n (p, 1) = A (n + 1) (p, 0) :=
    (hends n p).2.trans (hends (n + 1) p).1.symm
  let B : C(P × BeforeOne, C(E, E)) := SequentialTimeGluing.family
    dyadicTime dyadicTime_strictMono dyadicTime_zero dyadicTime_cofinal A hjoin
  have hcut (n : ℕ) (p : P) : B (p, dyadicTime n) = f n p :=
    (SequentialTimeGluing.family_cutoff dyadicTime dyadicTime_strictMono
      dyadicTime_zero dyadicTime_cofinal A hjoin n p).trans (hends n p).1
  have hstable (n : ℕ) (p : P) (t : BeforeOne) (hnt : dyadicTime n ≤ t) :
      Set.EqOn (B (p, t)) (B (p, dyadicTime n))
        (closedBall (0 : E) (n : ℝ)) :=
    SequentialTimeGluing.family_stable dyadicTime dyadicTime_strictMono
      dyadicTime_zero dyadicTime_cofinal f A hjoin (fun n p => (hends n p).1)
      hinner n p t hnt
  have hB (p : P) (t : BeforeOne) :
      IsOpenEmbedding (B (p, t)) ∧ B (p, t) 0 = 0 ∧
        range (B (p, t)) ⊆ range (g p) ∧
        (Function.Surjective (B (p, t)) ↔ Function.Surjective (h p)) := by
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp
      (SequentialTimeGluing.strip_cover (P := P) dyadicTime dyadicTime_monotone
        dyadicTime_zero dyadicTime_cofinal) (p, t)
    have hpiece : B (p, t) = A n (p, SequentialTimeGluing.localTime dyadicTime n t) :=
      SequentialTimeGluing.family_eq_piece dyadicTime dyadicTime_strictMono
        dyadicTime_zero dyadicTime_cofinal A hjoin n (p, t) hn
    rw [hpiece]
    exact hA n p _
  let α : C(P × I, C(E, E)) := dyadicExtension B hstable
  have hbefore (p : P) (t : BeforeOne) : α (p, toUnit t) = B (p, t) :=
    dyadicExtension_beforeOne_eq B hstable p t
  have hendpoint (p : P) : α (p, 1) = F p := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (iUnion_closedBall_nat (0 : E)) x
    calc
      α (p, 1) x = B (p, dyadicTime n) x :=
        extension_endpoint_eqOn B dyadicTime dyadicTime_monotone hstable n p hn
      _ = f n p x := DFunLike.congr_fun (hcut n p) x
      _ = F p x := (hFdisk n p hn).symm
  have hαcut (n : ℕ) (p : P) : α (p, toUnit (dyadicTime n)) = f n p :=
    (hbefore p (dyadicTime n)).trans (hcut n p)
  have hαrange (p : P) : range (α (p, 1)) = range (g p) := by
    rw [hendpoint]
    exact (hF p).2.2
  have hsurj (p : P) (t : I) (ht : (t : ℝ) < 1) :
      Function.Surjective (α (p, t)) ↔ Function.Surjective (h p) := by
    let t' : BeforeOne := ⟨t.val, t.property.1, ht⟩
    have heq : toUnit t' = t := Subtype.ext rfl
    rw [← heq, hbefore]
    exact (hB p t').2.2.2
  refine ⟨f, α, hfzero, hαcut, ?_, ?_, ?_, hαrange, hsurj, ?_⟩
  · intro n p t hnt
    by_cases ht : (t : ℝ) < 1
    · let t' : BeforeOne := ⟨t.val, t.property.1, ht⟩
      have heq : toUnit t' = t := Subtype.ext rfl
      rw [← heq, hbefore]
      intro x hx
      exact (hstable n p t' hnt hx).trans (DFunLike.congr_fun (hcut n p) x)
    · have heq : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
      rw [heq, hendpoint]
      exact hFdisk n p
  · intro p t
    by_cases ht : (t : ℝ) < 1
    · let t' : BeforeOne := ⟨t.val, t.property.1, ht⟩
      have heq : toUnit t' = t := Subtype.ext rfl
      rw [← heq, hbefore]
      exact ⟨(hB p t').1, (hB p t').2.1, (hB p t').2.2.1⟩
    · have heq : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
      rw [heq, hendpoint]
      exact ⟨(hF p).1, (hF p).2.1, (hF p).2.2.subset⟩
  · intro p
    have hzero : toUnit (dyadicTime 0) = (0 : I) := by
      apply Subtype.ext
      exact dyadicTime_zero
    calc
      α (p, 0) = α (p, toUnit (dyadicTime 0)) := by rw [hzero]
      _ = f 0 p := hαcut 0 p
      _ = h p := congrArg (fun k : C(P, C(E, E)) => k p) hfzero
  · intro p honto t
    by_cases ht : (t : ℝ) < 1
    · exact (hsurj p t ht).mpr honto
    · have heq : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
      rw [heq]
      intro y
      have hy : y ∈ range (g p) := hrange p (honto y)
      rw [← hαrange p] at hy
      exact hy

end Smoothability.KisterEngulfing
