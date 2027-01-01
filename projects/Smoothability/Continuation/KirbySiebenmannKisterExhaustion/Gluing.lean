/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.StabilizedEmbeddingTime
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order.ProjIcc

/-! # Gluing consecutive original time families before their limiting time

Closed consecutive strips form a locally finite cover of the original half-open
interval. Affine rescaling of each actual unit-time family agrees on overlaps
by its original endpoint equation. The glued map is jointly continuous for an
arbitrary parameter space and target topology. No continuity at time one is
asserted here; stabilized time extension supplies that separate conclusion.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.SequentialTimeGluing

open StabilizedEmbeddingTime

variable (τ : ℕ → BeforeOne)

/-- The original closed strip between two consecutive cutoffs. -/
@[expose] def strip {P : Type*} (n : ℕ) : Set (P × BeforeOne) :=
  {q | τ n ≤ q.2 ∧ q.2 ≤ τ (n + 1)}

/-- Globally defined clamped affine time, agreeing with the original affine
coordinate on its strip. -/
@[expose] def localTime (n : ℕ) : C(BeforeOne, I) :=
  ⟨fun t => projIcc 0 1 zero_le_one
      ((t.val - (τ n).val) / ((τ (n + 1)).val - (τ n).val)),
    continuous_projIcc.comp
      ((continuous_subtype_val.sub continuous_const).div_const _)⟩

theorem localTime_left (n : ℕ) : localTime τ n (τ n) = 0 := by
  apply Subtype.ext
  simp [localTime]

theorem localTime_right (hτ : StrictMono τ) (n : ℕ) :
    localTime τ n (τ (n + 1)) = 1 := by
  have hpos : 0 < (τ (n + 1)).val - (τ n).val := sub_pos.mpr (hτ (Nat.lt_succ_self n))
  apply Subtype.ext
  simp [localTime, div_self hpos.ne']

theorem localTime_of_mem {P : Type*} (hτ : StrictMono τ) (n : ℕ)
    (q : P × BeforeOne) (hq : q ∈ strip τ n) :
    (localTime τ n q.2 : ℝ) =
      (q.2.val - (τ n).val) / ((τ (n + 1)).val - (τ n).val) := by
  have hpos : 0 < (τ (n + 1)).val - (τ n).val := sub_pos.mpr (hτ (Nat.lt_succ_self n))
  have hlo : 0 ≤ (q.2.val - (τ n).val) / ((τ (n + 1)).val - (τ n).val) :=
    div_nonneg (sub_nonneg.mpr hq.1) hpos.le
  have hhi : (q.2.val - (τ n).val) / ((τ (n + 1)).val - (τ n).val) ≤ 1 := by
    apply (div_le_one hpos).mpr
    exact sub_le_sub_right (show q.2.val ≤ (τ (n + 1)).val from hq.2) _
  change max 0 (min 1 _) = _
  rw [min_eq_right hhi, max_eq_right hlo]

theorem strip_cover {P : Type*} (hτ : Monotone τ) (hzero : (τ 0).val = 0)
    (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n) :
    ⋃ n : ℕ, strip (P := P) τ n = univ := by
  classical
  apply iUnion_eq_univ_iff.mpr
  intro q
  have hex : ∃ n : ℕ, q.2 ≤ τ (n + 1) := by
    obtain ⟨n, hn⟩ := hcofinal q.2
    exact ⟨n, hn.trans (hτ (Nat.le_succ n))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  generalize hn : Nat.find hex = n
  cases n with
  | zero =>
    change (τ 0).val ≤ q.2.val
    rw [hzero]
    exact q.2.property.1
  | succ k =>
    have hnot : ¬q.2 ≤ τ (k + 1) := Nat.find_min hex (by omega)
    exact (lt_of_not_ge hnot).le

theorem strip_locallyFinite {P : Type*} [TopologicalSpace P]
    (hτ : StrictMono τ) (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n) :
    LocallyFinite (strip (P := P) τ) := by
  intro q
  obtain ⟨k, hk⟩ := hcofinal q.2
  have ht : q.2.val < (τ (k + 1)).val := hk.trans_lt (hτ (Nat.lt_succ_self k))
  let U : Set (P × BeforeOne) := {z | z.2.val < (τ (k + 1)).val}
  have hU : IsOpen U := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  refine ⟨U, hU.mem_nhds ht, (Set.finite_Iio (k + 1)).subset ?_⟩
  rintro n ⟨z, hz, hzU⟩
  change n < k + 1
  by_contra hn
  have hle : (τ (k + 1)).val ≤ z.2.val := (hτ.monotone (le_of_not_gt hn)).trans hz.1
  exact (not_lt_of_ge hle) hzU

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]

/-- Each original stage evaluated at its clamped affine coordinate. -/
@[expose] def piece (A : ℕ → C(P × I, Y)) (n : ℕ) : C(P × BeforeOne, Y) :=
  (A n).comp ⟨fun q => (q.1, localTime τ n q.2),
    continuous_fst.prodMk ((localTime τ n).continuous.comp continuous_snd)⟩

theorem piece_left (A : ℕ → C(P × I, Y)) (n : ℕ) (p : P) :
    piece τ A n (p, τ n) = A n (p, 0) := by
  change A n (p, localTime τ n (τ n)) = _
  rw [localTime_left]

theorem piece_right (hτ : StrictMono τ) (A : ℕ → C(P × I, Y)) (n : ℕ) (p : P) :
    piece τ A n (p, τ (n + 1)) = A n (p, 1) := by
  change A n (p, localTime τ n (τ (n + 1))) = _
  rw [localTime_right τ hτ]

/-- Consecutive endpoint agreement gives agreement on every actual overlap.
Distinct strips only intersect at their shared original endpoint. -/
theorem overlap_eq (hτ : StrictMono τ) (A : ℕ → C(P × I, Y))
    (hend : ∀ n p, A n (p, 1) = A (n + 1) (p, 0))
    (n m : ℕ) (q : P × BeforeOne)
    (hn : q ∈ strip τ n) (hm : q ∈ strip τ m) : piece τ A n q = piece τ A m q := by
  have aux (i j : ℕ) (hij : i ≤ j) (hi : q ∈ strip τ i) (hj : q ∈ strip τ j) :
      piece τ A i q = piece τ A j q := by
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    · have hle : τ (i + 1) ≤ τ j := hτ.monotone (Nat.succ_le_of_lt hij)
      have ht : q.2 = τ (i + 1) := le_antisymm hi.2 (hle.trans hj.1)
      have heq : τ j = τ (i + 1) := le_antisymm (hj.1.trans hi.2) hle
      have hjidx : j = i + 1 := hτ.injective heq
      subst j
      rcases q with ⟨p, t⟩
      dsimp only at ht
      subst t
      rw [piece_right τ hτ, piece_left]
      exact hend i p
  rcases le_total n m with hnm | hmn
  · exact aux n m hnm hn hm
  · exact (aux m n hmn hm hn).symm

/-- Glue the literal original pieces on the actual half-open time interval.
The continuity proof uses the proved locally finite closed cover. -/
@[expose] def family (hτ : StrictMono τ) (hzero : (τ 0).val = 0)
    (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n) (A : ℕ → C(P × I, Y))
    (hend : ∀ n p, A n (p, 1) = A (n + 1) (p, 0)) : C(P × BeforeOne, Y) := by
  let f : P × BeforeOne → Y := Set.liftCover (strip τ)
    (fun n q => piece τ A n q.val) (overlap_eq τ hτ A hend)
    (strip_cover τ hτ.monotone hzero hcofinal)
  refine ⟨f, (strip_locallyFinite τ hτ hcofinal).continuous
    (strip_cover τ hτ.monotone hzero hcofinal) ?_ ?_⟩
  · intro n
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  · intro n
    apply (piece τ A n).continuous.continuousOn.congr
    intro q hq
    exact Set.liftCover_of_mem hq

/-- Exact recovery on every original strip, including both endpoints. -/
theorem family_eq_piece (hτ : StrictMono τ) (hzero : (τ 0).val = 0)
    (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n) (A : ℕ → C(P × I, Y))
    (hend : ∀ n p, A n (p, 1) = A (n + 1) (p, 0))
    (n : ℕ) (q : P × BeforeOne) (hq : q ∈ strip τ n) :
    family τ hτ hzero hcofinal A hend q = A n (q.1, localTime τ n q.2) := by
  change Set.liftCover (strip τ) (fun n q => piece τ A n q.val)
    (overlap_eq τ hτ A hend) (strip_cover τ hτ.monotone hzero hcofinal) q = piece τ A n q
  exact Set.liftCover_of_mem hq

/-- The initial original endpoint is retained as a literal equality. -/
theorem family_start (hτ : StrictMono τ) (hzero : (τ 0).val = 0)
    (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n) (A : ℕ → C(P × I, Y))
    (hend : ∀ n p, A n (p, 1) = A (n + 1) (p, 0)) (p : P) :
    family τ hτ hzero hcofinal A hend (p, τ 0) = A 0 (p, 0) := by
  rw [family_eq_piece τ hτ hzero hcofinal A hend 0 _
    ⟨le_rfl, hτ.monotone (Nat.zero_le 1)⟩, localTime_left]

end Smoothability.SequentialTimeGluing
