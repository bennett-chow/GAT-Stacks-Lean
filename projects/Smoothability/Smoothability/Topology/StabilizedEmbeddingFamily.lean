/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.StabilizedOpenEmbedding
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.CompactOpen

/-! # Stabilization on the original integer disks

Adjacent agreement on the original closed disk D_n implies agreement with
every later stage there. The open balls of integer radius give a uniform
cover of the original parameter-by-model product for joint continuity;
the closed-disk equations retain their actual boundaries. Currying gives
the original compact-open family C(P,C(E,E)).

Finite-stage range inclusion and finite engulfing imply equality with the
original comparison range. No final surjectivity or equality-of-ranges
hypothesis is supplied. The model may have dimension zero and the parameter
space need not be compact, locally compact, or Hausdorff.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), Proposition 5 on p.194 and the first exhaustion
on pp.194--195. Primary scan: work/ks-references/Kister1964Microbundles.pdf,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This is the stabilized sequence endpoint, not the intervening time gluing
or the complete microbundle reduction theorem.
-/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.StabilizedEmbeddingFamily

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E]

/-- Adjacent original closed-disk agreement gives every later stage's
agreement on that same closed disk, including its boundary and D_0. -/
theorem eqOn_closedBall_of_le (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ)))
    (n m : ℕ) (hnm : n ≤ m) (p : P) :
    Set.EqOn (f m p) (f n p) (closedBall (0 : E) (n : ℝ)) := by
  induction m, hnm using Nat.le_induction with
  | base => exact Set.eqOn_refl _ _
  | succ m hnm ih =>
    intro x hx
    exact (hstep m p (closedBall_subset_closedBall (Nat.cast_le.mpr hnm) hx)).trans (ih hx)

/-- The original stage equations hold uniformly on P times each open ball. -/
theorem eqOn_product_ball (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ)))
    (n m : ℕ) (hnm : n ≤ m) :
    Set.EqOn (fun z : P × E => f m z.1 z.2) (fun z => f n z.1 z.2)
      (Prod.snd ⁻¹' ball (0 : E) (n : ℝ)) := by
  intro z hz
  exact eqOn_closedBall_of_le f hstep n m hnm z.1 (ball_subset_closedBall hz)

/-- The actual joint endpoint, using the original functions and original open balls. -/
@[expose] def jointMap (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ))) : P × E → E :=
  StabilizedOpenEmbedding.jointMap (fun n z => f n z.1 z.2)
    (fun n => ball (0 : E) (n : ℝ))
    (eqOn_product_ball f hstep) (iUnion_ball_nat (0 : E))

variable [LocallyCompactSpace E]

/-- The endpoint is jointly continuous in the original parameter and vector. -/
theorem continuous_jointMap (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ))) : Continuous (jointMap f hstep) :=
  StabilizedOpenEmbedding.continuous_jointMap (fun n z => f n z.1 z.2)
    (fun n => ball (0 : E) (n : ℝ)) (eqOn_product_ball f hstep)
    (iUnion_ball_nat (0 : E)) (fun _ => isOpen_ball)
    (fun n => ContinuousMap.continuous_uncurry_of_continuous (f n))

/-- The limit in the original iterated compact-open mapping space. -/
@[expose] def family (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ))) : C(P, C(E, E)) :=
  (⟨jointMap f hstep, continuous_jointMap f hstep⟩ : C(P × E, E)).curry

/-- Currying retains the exact original joint endpoint evaluation. -/
theorem family_apply (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ))) (p : P) (x : E) :
    family f hstep p x = jointMap f hstep (p, x) := rfl

/-- Every original closed-disk equation holds for the actual compact-open
endpoint, not just on the smaller open-ball pieces used to prove continuity. -/
theorem family_eqOn_closedBall (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ))) (n : ℕ) (p : P) :
    Set.EqOn (family f hstep p) (f n p) (closedBall (0 : E) (n : ℝ)) := by
  intro x hx
  exact StabilizedOpenEmbedding.map_eqOn_of_tail (fun n (z : P × E) => f n z.1 z.2)
    (fun n => Prod.snd ⁻¹' ball (0 : E) (n : ℝ)) (eqOn_product_ball f hstep)
    (StabilizedOpenEmbedding.preimage_snd_cover (fun n => ball (0 : E) (n : ℝ))
      (iUnion_ball_nat (0 : E))) n (Prod.snd ⁻¹' closedBall (0 : E) (n : ℝ))
    (fun m hnm z hz => eqOn_closedBall_of_le f hstep n m hnm z.1 hz)
    (show (p, x) ∈ Prod.snd ⁻¹' closedBall (0 : E) (n : ℝ) from hx)

/-- Every original fibre is an open embedding, proved from the finite stages
by local agreement rather than an invariance-of-domain theorem. -/
theorem isOpenEmbedding_family (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ)))
    (hf : ∀ n p, IsOpenEmbedding (f n p)) (p : P) :
    IsOpenEmbedding (family f hstep p) :=
  StabilizedOpenEmbedding.isOpenEmbedding_jointMap_fiber (fun n z => f n z.1 z.2)
    (fun n => ball (0 : E) (n : ℝ)) (eqOn_product_ball f hstep)
    (iUnion_ball_nat (0 : E)) (fun _ => isOpen_ball) hf p

/-- The original zero is fixed if it is fixed at stage zero. Adjacent
stabilization already forces the same origin equation at all later stages. -/
theorem family_zero (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ)))
    (hzero : ∀ p, f 0 p 0 = 0) (p : P) : family f hstep p 0 = 0 := by
  calc
    family f hstep p 0 = f 0 p 0 := family_eqOn_closedBall f hstep 0 p (by simp)
    _ = 0 := hzero p

/-- Finite-stage range inclusion and finite engulfing give equality with
the original comparison range. No final range equality or surjectivity is
assumed, and the comparison map itself need not be an open embedding here. -/
theorem range_family_eq (f : ℕ → C(P, C(E, E)))
    (hstep : ∀ n p, Set.EqOn (f (n + 1) p) (f n p)
      (closedBall (0 : E) (n : ℝ))) (g : C(P, C(E, E)))
    (hinside : ∀ n p, range (f n p) ⊆ range (g p))
    (hengulf : ∀ (n : ℕ) p, g p '' closedBall (0 : E) (n : ℝ) ⊆
      f n p '' closedBall (0 : E) (n : ℝ)) (p : P) :
    range (family f hstep p) = range (g p) := by
  apply Subset.antisymm
  · rintro y ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_closedBall_nat (0 : E)) x
    rw [family_eqOn_closedBall f hstep n p hn]
    exact hinside n p ⟨x, rfl⟩
  · rintro y ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_closedBall_nat (0 : E)) x
    obtain ⟨z, hz, hfx⟩ := hengulf n p ⟨x, hn, rfl⟩
    exact ⟨z, (family_eqOn_closedBall f hstep n p hz).trans hfx⟩

end Smoothability.StabilizedEmbeddingFamily
