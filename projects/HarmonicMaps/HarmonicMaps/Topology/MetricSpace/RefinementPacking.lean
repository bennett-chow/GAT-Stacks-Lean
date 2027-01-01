/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Basic

/-!
# Packing in finite-depth refinements with arbitrary child sets

Available children may be infinite. For each finite test family, retain finitely
many genuine ancestry paths, inherit local packing and nonnegative child content
by subset, and use the finite charging argument. The bound uses the finite
geometric sum of the child-content factor. When that factor is less than one,
it is uniform in refinement depth. The extended-sum conclusion follows from
the supremum over finite test families.

This theorem supplies conditional refinement packing. The construction of
First Scale data or an annular covering is a separate application.
-/

open Set
open scoped BigOperators ENNReal
namespace Metric
variable {E V : Type*} [PseudoMetricSpace E]

/-- Markers after a finite-depth refinement with arbitrary available children.
Terminal markers persist; unprocessed leaves contribute their centers. -/
def refinementMarkers (children : V → Set V) (p : V → E) (Z : V → Set E) :
    ℕ → V → Set E
  | 0, v => {p v}
  | n + 1, v => Z v ∪ ⋃ w ∈ children v, refinementMarkers children p Z n w

/-- The finite set of depth-labelled nodes used by a truncated refinement. -/
private def refinementNodes [DecidableEq V] (children : V → Finset V) : ℕ → V → Finset (ℕ × V)
  | 0, v => {(0, v)}
  | n + 1, v => insert (n + 1, v) ((children v).biUnion (refinementNodes children n))

/-- The genuine local packing markers at a processed node are its terminal
markers and child centers. At an unprocessed leaf there is just one center. -/
private def refinementLocalMarkers (children : V → Finset V) (p : V → E) (Z : V → Set E) :
    ℕ × V → Set E
  | (0, v) => {p v}
  | (_ + 1, v) => Z v ∪ p '' (↑(children v) : Set V)

/-- All markers of one finite descendant branch lie in the ancestor's 3r-ball.
The factor 3 includes the child-center displacement and the later descendants. -/
private theorem refinementMarkers_subset_ball_three_mul
    (children : V → Finset V) (p : V → E) (r : V → ℝ) (Z : V → Set E)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    (n : ℕ) (v : V) :
    refinementMarkers (fun v => (children v : Set V)) p Z n v ⊆ ball (p v) (3 * r v) := by
  induction n generalizing v with
  | zero =>
      intro y hy
      have hy' : y = p v := by simpa only [refinementMarkers, mem_singleton_iff] using hy
      subst y
      exact mem_ball_self (by linarith only [hr v])
  | succ n ih =>
      intro y hy
      rcases hy with hy | hy
      · exact ball_subset_ball (by linarith only [hr v]) (hZ v hy)
      · obtain ⟨w, hw⟩ := mem_iUnion.mp hy
        obtain ⟨hwchild, hyw⟩ := mem_iUnion.mp hw
        have hnear : dist y (p w) < 3 * r w := ih w hyw
        have hstep := hchild v w hwchild
        have hscale := hshrink v w hwchild
        change dist y (p v) < 3 * r v
        calc
          dist y (p v) ≤ dist y (p w) + dist (p w) (p v) := dist_triangle _ _ _
          _ < 3 * r w + 2 * r v := add_lt_add hnear hstep
          _ < 3 * r v := by linarith only [hscale, hr v]

private theorem recentered_ball_subset_of_half_ball
    {x y z : E} {s : ℝ} (hs : 0 < s)
    (hy : y ∈ ball x (s / 2)) (hz : dist y z < 3 * (s / 16)) :
    ball z (s / 16) ⊆ ball x s := by
  intro a ha
  change dist a x < s
  have ht : dist a x ≤ dist a z + dist z y + dist y x :=
    (dist_triangle a z x).trans (by
      simpa only [add_assoc] using add_le_add le_rfl (dist_triangle z y x))
  rw [dist_comm z y] at ht
  change dist y x < s / 2 at hy
  change dist a z < s / 16 at ha
  linarith only [ht, ha, hy, hz, hs]

private theorem recentered_ball_subset_of_local_marker
    {x z : E} {s R : ℝ} (hs : s / 16 < R)
    (hz : z ∈ ball x (2 * R)) :
    ball z (s / 16) ⊆ ball x (4 * R) := by
  intro a ha
  change dist a x < 4 * R
  change dist a z < s / 16 at ha
  change dist z x < 2 * R at hz
  have hdist : 0 ≤ dist z x := dist_nonneg
  have hR : 0 < R := by linarith only [hz, hdist]
  have ht := dist_triangle a z x
  linarith only [ht, ha, hz, hs, hR]

/-- A test whose root is already small contains a positive ball centered at
that root. Consequently disjoint tests can be assigned to a given large-test
root at most once. No ambient radius bound is asserted here. -/
private theorem ball_subset_of_small_refinement_root
    (children : V → Finset V) (p : V → E) (r : V → ℝ) (Z : V → Set E)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {n : ℕ} {v : V} {x y : E} {s : ℝ} (hs : 0 < s)
    (hy : y ∈ refinementMarkers (fun v => (children v : Set V)) p Z n v)
    (hyhalf : y ∈ ball x (s / 2)) (hsmall : r v ≤ s / 16) :
    ball (p v) (s / 16) ⊆ ball x s := by
  have hl := refinementMarkers_subset_ball_three_mul
    children p r Z hr hZ hchild hshrink n v hy
  exact recentered_ball_subset_of_half_ball hs hyhalf
    (hl.trans_le (mul_le_mul_of_nonneg_left hsmall (by norm_num)))

variable [DecidableEq V]

/-- A non-large test can be assigned once to a depth-labelled ancestor. The
new ball has radius s/16, stays inside the original test, and is a valid local
packing test at that ancestor. Recursion leaves the original test unchanged. -/
private theorem exists_recentered_refinement_test
    (children : V → Finset V) (p : V → E) (r : V → ℝ) (Z : V → Set E)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    (n : ℕ) (v : V) {x y : E} {s : ℝ} (hs : 0 < s)
    (hy : y ∈ refinementMarkers (fun v => (children v : Set V)) p Z n v)
    (hyhalf : y ∈ ball x (s / 2)) (hlarge : s / 16 < r v) :
    ∃ a ∈ refinementNodes children n v, s / 16 < r a.2 ∧
      ∃ z ∈ refinementLocalMarkers children p Z a,
        ball z (s / 16) ⊆ ball x s ∧
        ball z (s / 16) ⊆ ball (p a.2) (4 * r a.2) := by
  induction n generalizing v with
  | zero =>
      have hy' : y = p v := by simpa only [refinementMarkers, mem_singleton_iff] using hy
      subst y
      refine ⟨(0, v), by simp [refinementNodes], hlarge, p v,
        by simp [refinementLocalMarkers], ?_, ?_⟩
      · exact recentered_ball_subset_of_half_ball hs hyhalf
          (by simpa only [dist_self] using (by positivity : (0 : ℝ) < 3 * (s / 16)))
      · exact recentered_ball_subset_of_local_marker hlarge
          (mem_ball_self (by linarith only [hr v]))
  | succ n ih =>
      rcases hy with hy | hy
      · refine ⟨(n + 1, v), by simp [refinementNodes], hlarge, y,
          Or.inl hy, ?_, ?_⟩
        · exact recentered_ball_subset_of_half_ball hs hyhalf
            (by simpa only [dist_self] using (by positivity : (0 : ℝ) < 3 * (s / 16)))
        · exact recentered_ball_subset_of_local_marker hlarge (hZ v hy)
      · obtain ⟨w, hw⟩ := mem_iUnion.mp hy
        obtain ⟨hwchild, hyw⟩ := mem_iUnion.mp hw
        by_cases hsmall : r w ≤ s / 16
        · refine ⟨(n + 1, v), by simp [refinementNodes], hlarge, p w,
            Or.inr ⟨w, hwchild, rfl⟩, ?_, ?_⟩
          · exact ball_subset_of_small_refinement_root children p r Z hr hZ hchild hshrink
              hs hyw hyhalf hsmall
          · exact recentered_ball_subset_of_local_marker hlarge (hchild v w hwchild)
        · obtain ⟨a, ha, har, z, hz, hsub, hlocal⟩ :=
            ih w hyw (lt_of_not_ge hsmall)
          refine ⟨a, ?_, har, z, hz, hsub, hlocal⟩
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hwchild, ha⟩)

private theorem refinement_sum_union_le {I : Type*} [DecidableEq I]
    (s t : Finset I) (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ s ∪ t, w a ≤ (∑ a ∈ s, w a) + ∑ a ∈ t, w a := by
  have heq := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  have hnonneg : 0 ≤ ∑ a ∈ s ∩ t, w a := Finset.sum_nonneg fun a _ => hw a
  linarith only [heq, hnonneg]

private theorem refinement_sum_biUnion_le {I J : Type*}
    [DecidableEq J]
    (s : Finset I) (A : I → Finset J) (w : J → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ s.biUnion A, w a ≤ ∑ i ∈ s, ∑ a ∈ A i, w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (refinement_sum_union_le (A i) (s.biUnion A) w hw).trans
        (add_le_add le_rfl ih)

private theorem refinement_sum_insert_le {I : Type*} [DecidableEq I]
    (a : I) (s : Finset I) (w : I → ℝ) (hw : 0 ≤ w a) :
    ∑ b ∈ insert a s, w b ≤ w a + ∑ b ∈ s, w b := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    exact le_add_of_nonneg_left hw
  · rw [Finset.sum_insert ha]

/-- The actual finite node content satisfies the geometric-generation bound.
Shared descendants may occur in multiple child branches: finite union only
reduces a nonnegative sum, so no disjoint-child hypothesis is required. -/
private theorem sum_refinementNodes_pow_le_geom_sum
    (children : V → Finset V) (r : V → ℝ) (k : ℕ)
    (hr : ∀ v, 0 ≤ r v) {η : ℝ} (hη : 0 ≤ η)
    (hcontent : ∀ v, ∑ w ∈ children v, r w ^ k ≤ η * r v ^ k)
    (n : ℕ) (v : V) :
    ∑ a ∈ refinementNodes children n v, r a.2 ^ k ≤
      r v ^ k * ∑ j ∈ Finset.range (n + 1), η ^ j := by
  induction n generalizing v with
  | zero => simp [refinementNodes]
  | succ n ih =>
      have hw : ∀ a : ℕ × V, 0 ≤ r a.2 ^ k := fun a => pow_nonneg (hr a.2) k
      have hS : 0 ≤ ∑ j ∈ Finset.range (n + 1), η ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg hη j
      calc
        _ ≤ r v ^ k +
            ∑ w ∈ children v, ∑ a ∈ refinementNodes children n w, r a.2 ^ k := by
          exact (refinement_sum_insert_le (n + 1, v)
            ((children v).biUnion (refinementNodes children n))
            (fun a => r a.2 ^ k) (hw (n + 1, v))).trans
              (add_le_add le_rfl (refinement_sum_biUnion_le (children v)
                (refinementNodes children n) (fun a => r a.2 ^ k) hw))
        _ ≤ r v ^ k + ∑ w ∈ children v,
            r w ^ k * ∑ j ∈ Finset.range (n + 1), η ^ j :=
          add_le_add le_rfl (Finset.sum_le_sum fun w _ => ih w)
        _ = r v ^ k + (∑ w ∈ children v, r w ^ k) *
            ∑ j ∈ Finset.range (n + 1), η ^ j := by rw [Finset.sum_mul]
        _ ≤ r v ^ k + (η * r v ^ k) *
            ∑ j ∈ Finset.range (n + 1), η ^ j :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcontent v) hS)
        _ = r v ^ k * ∑ j ∈ Finset.range (n + 1 + 1), η ^ j := by
          rw [geom_sum_succ (n := n + 1) (x := η)]
          ring

/-- The same bound for a finite forest; repeated depth-labelled nodes are
merged, so overlap between root branches does not need to be excluded. -/
private theorem sum_refinementForest_pow_le_geom_sum
    (children : V → Finset V) (roots : Finset V) (r : V → ℝ) (k : ℕ)
    (hr : ∀ v, 0 ≤ r v) {η : ℝ} (hη : 0 ≤ η)
    (hcontent : ∀ v, ∑ w ∈ children v, r w ^ k ≤ η * r v ^ k)
    (n : ℕ) :
    ∑ a ∈ roots.biUnion (refinementNodes children n), r a.2 ^ k ≤
      (∑ v ∈ roots, r v ^ k) * ∑ j ∈ Finset.range (n + 1), η ^ j := by
  calc
    _ ≤ ∑ v ∈ roots, ∑ a ∈ refinementNodes children n v, r a.2 ^ k :=
      refinement_sum_biUnion_le roots (refinementNodes children n)
        (fun a => r a.2 ^ k) (fun a => pow_nonneg (hr a.2) k)
    _ ≤ ∑ v ∈ roots, r v ^ k * ∑ j ∈ Finset.range (n + 1), η ^ j :=
      Finset.sum_le_sum fun v _ =>
        sum_refinementNodes_pow_le_geom_sum children r k hr hη hcontent n v
    _ = _ := by rw [Finset.sum_mul]

/-- Conditional packing stability for a finite refinement forest. The local
packing premise is required only at processed node occurrences and only for
actual parent markers. The global test family is charged to these occurrences
by the preceding geometric theorem. A fixed radius cap controls the at most
one large test per root; a normed-space ball window supplies that cap. -/
private theorem sum_pow_le_refinementForest_content
    {I : Type*} [Fintype I]
    (children : V → Finset V) (roots : Finset V)
    (p : V → E) (r : V → ℝ) (Z : V → Set E) (n k : ℕ) (C : ℝ)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    (hlocal : ∀ m v, (m + 1, v) ∈ roots.biUnion (refinementNodes children n) →
      ∀ (J : Finset I) (z : I → E) (t : I → ℝ),
        (∀ i ∈ J, 0 < t i) →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
        (∀ i ∈ J, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
        (∀ i ∈ J, (ball (z i) (t i / 2) ∩
          (Z v ∪ p '' (↑(children v) : Set V))).Nonempty) →
        ∑ i ∈ J, t i ^ k ≤ C * r v ^ k)
    (x : I → E) (s : I → ℝ) {S : ℝ} (hS : 0 ≤ S)
    (hs : ∀ i, 0 < s i) (hcap : ∀ i, s i ≤ S)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
      ⋃ v ∈ roots, refinementMarkers (fun v => (children v : Set V)) p Z n v).Nonempty) :
    ∑ i, s i ^ k ≤ (roots.card : ℝ) * S ^ k +
      (16 : ℝ) ^ k * max C 1 *
        ∑ a ∈ roots.biUnion (refinementNodes children n), r a.2 ^ k := by
  classical
  have hchoose : ∀ i, ∃ v ∈ roots, ∃ y : E,
      y ∈ ball (x i) (s i / 2) ∧ y ∈ refinementMarkers (fun v => (children v : Set V)) p Z n v := by
    intro i
    obtain ⟨y, hyhalf, hym⟩ := hmeet i
    obtain ⟨v, hv⟩ := mem_iUnion.mp hym
    obtain ⟨hvroot, hyv⟩ := mem_iUnion.mp hv
    exact ⟨v, hvroot, y, hyhalf, hyv⟩
  choose root hroot y hyhalf hym using hchoose
  let A := Finset.univ.filter (fun i => r (root i) ≤ s i / 16)
  let B := Finset.univ.filter (fun i => ¬r (root i) ≤ s i / 16)
  let T := roots.biUnion (refinementNodes children n)
  have hrootInside (i : I) (hi : i ∈ A) : p (root i) ∈ ball (x i) (s i) := by
    have hsmall : r (root i) ≤ s i / 16 := (Finset.mem_filter.mp hi).2
    exact ball_subset_of_small_refinement_root children p r Z hr hZ hchild hshrink
      (hs i) (hym i) (hyhalf i) hsmall (mem_ball_self (div_pos (hs i) (by norm_num)))
  have hinj : Set.InjOn root (↑A : Set I) := by
    intro i hi j hj hij
    by_contra hne
    have hpi := hrootInside i hi
    have hpj : p (root i) ∈ ball (x j) (s j) := by rw [hij]; exact hrootInside j hj
    exact Set.disjoint_left.mp (hdisjoint i j hne) hpi hpj
  have hcard : A.card ≤ roots.card :=
    Finset.card_le_card_of_injOn root (fun i _ => hroot i) hinj
  have hlarge : (∑ i ∈ A, s i ^ k) ≤ (roots.card : ℝ) * S ^ k := by
    calc
      _ ≤ ∑ _i ∈ A, S ^ k := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (hs i).le (hcap i) k
      _ = (A.card : ℝ) * S ^ k := by simp
      _ ≤ (roots.card : ℝ) * S ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hS k)
  have hchooseSmall : ∀ i : I, ∃ a : ℕ × V, ∃ z : E,
      s i / 16 < r (root i) →
        a ∈ refinementNodes children n (root i) ∧ s i / 16 < r a.2 ∧
        z ∈ refinementLocalMarkers children p Z a ∧
        ball z (s i / 16) ⊆ ball (x i) (s i) ∧
        ball z (s i / 16) ⊆ ball (p a.2) (4 * r a.2) := by
    intro i
    by_cases hi : s i / 16 < r (root i)
    · obtain ⟨a, ha, har, z, hz, hsub, hwindow⟩ :=
        exists_recentered_refinement_test children p r Z hr hZ hchild hshrink
          n (root i) (hs i) (hym i) (hyhalf i) hi
      exact ⟨a, z, fun _ => ⟨ha, har, hz, hsub, hwindow⟩⟩
    · exact ⟨(0, root i), y i, fun h => False.elim (hi h)⟩
  choose node z hcharge using hchooseSmall
  have hdata : ∀ i ∈ B, node i ∈ T ∧ s i / 16 < r (node i).2 ∧
      z i ∈ refinementLocalMarkers children p Z (node i) ∧
      ball (z i) (s i / 16) ⊆ ball (x i) (s i) ∧
      ball (z i) (s i / 16) ⊆ ball (p (node i).2) (4 * r (node i).2) := by
    intro i hi
    have hi' : s i / 16 < r (root i) := lt_of_not_ge (Finset.mem_filter.mp hi).2
    obtain ⟨ha, har, hz, hsub, hwindow⟩ := hcharge i hi'
    exact ⟨Finset.mem_biUnion.mpr ⟨root i, hroot i, ha⟩, har, hz, hsub, hwindow⟩
  have hfiber : ∀ a ∈ T,
      (∑ i ∈ B with node i = a, (s i / 16) ^ k) ≤ max C 1 * r a.2 ^ k := by
    rintro ⟨m, v⟩ haT
    let J := B.filter (fun i => node i = (m, v))
    have hJ (i : I) (hi : i ∈ J) : i ∈ B ∧ node i = (m, v) := Finset.mem_filter.mp hi
    have hsub (i : I) (hi : i ∈ J) :
        ball (z i) (s i / 16) ⊆ ball (x i) (s i) := (hdata i (hJ i hi).1).2.2.2.1
    cases m with
    | zero =>
        have hcenter (i : I) (hi : i ∈ J) : z i = p v := by
          have hz := (hdata i (hJ i hi).1).2.2.1
          simpa only [(hJ i hi).2, refinementLocalMarkers, mem_singleton_iff] using hz
        have hJcard : J.card ≤ 1 := Finset.card_le_one.mpr (by
          intro i hi j hj
          by_contra hij
          have hpi : p v ∈ ball (x i) (s i) := by
            rw [← hcenter i hi]
            exact hsub i hi (mem_ball_self (div_pos (hs i) (by norm_num)))
          have hpj : p v ∈ ball (x j) (s j) := by
            rw [← hcenter j hj]
            exact hsub j hj (mem_ball_self (div_pos (hs j) (by norm_num)))
          exact Set.disjoint_left.mp (hdisjoint i j hij) hpi hpj)
        calc
          _ ≤ ∑ _i ∈ J, r v ^ k := by
            apply Finset.sum_le_sum
            intro i hi
            have hri := (hdata i (hJ i hi).1).2.1
            rw [(hJ i hi).2] at hri
            exact pow_le_pow_left₀ (div_nonneg (hs i).le (by norm_num)) hri.le k
          _ = (J.card : ℝ) * r v ^ k := by simp
          _ ≤ 1 * r v ^ k :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJcard) (pow_nonneg (hr v).le k)
          _ ≤ max C 1 * r v ^ k :=
            mul_le_mul_of_nonneg_right (le_max_right C 1) (pow_nonneg (hr v).le k)
    | succ m =>
        have hbound := hlocal m v haT J z (fun i => s i / 16)
          (fun i _ => div_pos (hs i) (by norm_num))
          (fun i hi j hj hij => (hdisjoint i j hij).mono (hsub i hi) (hsub j hj))
          (fun i hi => by
            simpa only [(hJ i hi).2] using (hdata i (hJ i hi).1).2.2.2.2)
          (fun i hi => by
            refine ⟨z i, mem_ball_self (div_pos (div_pos (hs i) (by norm_num)) (by norm_num)), ?_⟩
            simpa only [(hJ i hi).2, refinementLocalMarkers] using
              (hdata i (hJ i hi).1).2.2.1)
        exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
          (pow_nonneg (hr v).le k))
  have hmaps : ∀ i ∈ B, node i ∈ T := fun i hi => (hdata i hi).1
  have hsumSmall : (∑ i ∈ B, (s i / 16) ^ k) ≤ max C 1 * ∑ a ∈ T, r a.2 ^ k := by
    calc
      _ = ∑ a ∈ T, ∑ i ∈ B with node i = a, (s i / 16) ^ k :=
        (Finset.sum_fiberwise_of_maps_to hmaps (fun i => (s i / 16) ^ k)).symm
      _ ≤ ∑ a ∈ T, max C 1 * r a.2 ^ k := Finset.sum_le_sum hfiber
      _ = _ := by rw [Finset.mul_sum]
  have hsmall : (∑ i ∈ B, s i ^ k) ≤ (16 : ℝ) ^ k * max C 1 * ∑ a ∈ T, r a.2 ^ k := by
    have hscale : ∀ i, s i ^ k = (16 : ℝ) ^ k * (s i / 16) ^ k := by
      intro i
      rw [← mul_pow]
      congr 1
      ring
    calc
      _ = (16 : ℝ) ^ k * ∑ i ∈ B, (s i / 16) ^ k := by
        simp_rw [hscale]
        rw [Finset.mul_sum]
      _ ≤ (16 : ℝ) ^ k * (max C 1 * ∑ a ∈ T, r a.2 ^ k) :=
        mul_le_mul_of_nonneg_left hsumSmall (pow_nonneg (by norm_num) k)
      _ = _ := by ring
  have hsplit : (∑ i, s i ^ k) = (∑ i ∈ A, s i ^ k) + ∑ i ∈ B, s i ^ k := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => r (root i) ≤ s i / 16) (fun i => s i ^ k)).symm
  rw [hsplit]
  exact add_le_add hlarge hsmall


section NormedWindow
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- A finite disjoint test family in a fixed ambient ball is bounded by the
actual finite geometric sum, allowing child content to grow. In the Chapter9
normalization the ambient radius is R=4. No First Scale producer is asserted. -/
private theorem sum_pow_le_of_finset_refinementForest_geom_sum
    {I : Type*} [Fintype I]
    (children : V → Finset V) (roots : Finset V)
    (p : V → X) (r : V → ℝ) (Z : V → Set X) (n k : ℕ) (C : ℝ)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {η : ℝ} (hη : 0 ≤ η)
    (hcontent : ∀ v, ∑ w ∈ children v, r w ^ k ≤ η * r v ^ k)
    (hlocal : ∀ m v, (m + 1, v) ∈ roots.biUnion (refinementNodes children n) →
      ∀ (J : Finset I) (z : I → X) (t : I → ℝ),
        (∀ i ∈ J, 0 < t i) →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
        (∀ i ∈ J, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
        (∀ i ∈ J, (ball (z i) (t i / 2) ∩
          (Z v ∪ p '' (↑(children v) : Set V))).Nonempty) →
        ∑ i ∈ J, t i ^ k ≤ C * r v ^ k)
    (x : I → X) (s : I → ℝ) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i, ball (x i) (s i) ⊆ ball o R)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
      ⋃ v ∈ roots, refinementMarkers (fun v => (children v : Set V)) p Z n v).Nonempty) :
    ∑ i, s i ^ k ≤ (roots.card : ℝ) * R ^ k +
      (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) * ∑ j ∈ Finset.range (n + 1), η ^ j := by
  have hs (i : I) : 0 < s i := by
    obtain ⟨y, hy, _⟩ := hmeet i
    change dist y (x i) < s i / 2 at hy
    linarith only [hy, dist_nonneg (x := y) (y := x i)]
  have hcap (i : I) : s i ≤ R := by
    have hd := diam_mono (hwindow i) isBounded_ball
    rw [diam_ball_eq (x i) (hs i).le, diam_ball_eq o hR] at hd
    linarith only [hd]
  have hfinite := sum_pow_le_refinementForest_content children roots p r Z n k C
    hr hZ hchild hshrink hlocal x s hR hs hcap hdisjoint hmeet
  have hnodes := sum_refinementForest_pow_le_geom_sum children roots r k
    (fun v => (hr v).le) hη hcontent n
  have hcoeff : 0 ≤ (16 : ℝ) ^ k * max C 1 := by
    exact mul_nonneg (pow_nonneg (by norm_num) k) ((by norm_num : (0 : ℝ) ≤ 1).trans
      (le_max_right C 1))
  calc
    _ ≤ (roots.card : ℝ) * R ^ k +
        (16 : ℝ) ^ k * max C 1 *
          ∑ a ∈ roots.biUnion (refinementNodes children n), r a.2 ^ k := hfinite
    _ ≤ (roots.card : ℝ) * R ^ k +
        (16 : ℝ) ^ k * max C 1 * ((∑ v ∈ roots, r v ^ k) * ∑ j ∈ Finset.range (n + 1), η ^ j) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hnodes hcoeff)
    _ = _ := by ring

end NormedWindow

end Metric

open Set
open scoped BigOperators ENNReal
namespace Metric
variable {E V : Type*}

private theorem refinementMarkers_mono_children
    {children children' : V → Finset V}
    (hchildren : ∀ v, children v ⊆ children' v)
    (p : V → E) (Z : V → Set E) (n : ℕ) (v : V) :
    refinementMarkers (fun v => (children v : Set V)) p Z n v ⊆
      refinementMarkers (fun v => (children' v : Set V)) p Z n v := by
  induction n generalizing v with
  | zero => exact Subset.rfl
  | succ n ih =>
      intro y hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨w, hw⟩ := mem_iUnion.mp hy
        obtain ⟨hwc, hyw⟩ := mem_iUnion.mp hw
        exact Or.inr (mem_iUnion.mpr ⟨w,
          mem_iUnion.mpr ⟨hchildren v hwc, ih w hyw⟩⟩)

private def refinementChildrenFromEdges [DecidableEq V]
    (edges : Finset (V × V)) (v : V) : Finset V :=
  (edges.filter (fun e => e.1 = v)).image Prod.snd

private theorem mem_refinementChildrenFromEdges [DecidableEq V]
    (edges : Finset (V × V)) (v w : V) :
    w ∈ refinementChildrenFromEdges edges v ↔ (v, w) ∈ edges := by
  simp only [refinementChildrenFromEdges, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨he, ha⟩, hb⟩
    dsimp only at ha hb
    subst a
    subst b
    exact he
  · intro he
    exact ⟨(v, w), ⟨he, rfl⟩, rfl⟩

private theorem refinementChildrenFromEdges_mono [DecidableEq V]
    {edges edges' : Finset (V × V)} (h : edges ⊆ edges') (v : V) :
    refinementChildrenFromEdges edges v ⊆ refinementChildrenFromEdges edges' v := by
  intro w hw
  exact (mem_refinementChildrenFromEdges edges' v w).mpr
    (h ((mem_refinementChildrenFromEdges edges v w).mp hw))

/-- A membership requires at most one ancestry path. The retained edges are
legal in the original child relation, even if that relation has infinite fibers. -/
private theorem exists_edges_of_mem_refinementMarkers [DecidableEq V]
    (children : V → Set V) (p : V → E) (Z : V → Set E)
    (n : ℕ) (v : V) {y : E} (hy : y ∈ refinementMarkers children p Z n v) :
    ∃ edges : Finset (V × V),
      (∀ e ∈ edges, e.2 ∈ children e.1) ∧
      y ∈ refinementMarkers (fun v => (refinementChildrenFromEdges edges v : Set V)) p Z n v := by
  classical
  induction n generalizing v with
  | zero =>
      exact ⟨∅, by simp, hy⟩
  | succ n ih =>
      rcases hy with hy | hy
      · exact ⟨∅, by simp, Or.inl hy⟩
      · obtain ⟨w, hw⟩ := mem_iUnion.mp hy
        obtain ⟨hwc, hyw⟩ := mem_iUnion.mp hw
        obtain ⟨edges, hvalid, hmem⟩ := ih w hyw
        let edges' := insert (v, w) edges
        refine ⟨edges', ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with he | he
          · subst e
            exact hwc
          · exact hvalid e he
        · apply Or.inr
          refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨?_, ?_⟩⟩
          · exact (mem_refinementChildrenFromEdges edges' v w).mpr
              (Finset.mem_insert_self _ _)
          · exact refinementMarkers_mono_children
              (refinementChildrenFromEdges_mono (Finset.subset_insert _ _)) p Z n w hmem

/-- Finitely many possibly different depths, roots and marker witnesses can
be retained by one child subfamily with finitely many nonempty fibers. Shared
labels do not require disjoint paths: finite edge union preserves membership. -/
theorem exists_finset_children_preserving_refinement_witnesses
    {I : Type*} [Finite I]
    (children : V → Set V) (p : V → E) (Z : V → Set E)
    (n : I → ℕ) (v : I → V) (y : I → E)
    (hy : ∀ i, y i ∈ refinementMarkers children p Z (n i) (v i)) :
    ∃ selected : V → Finset V,
      (∀ v, (selected v : Set V) ⊆ children v) ∧
      {v | selected v ≠ ∅}.Finite ∧
      ∀ i, y i ∈ refinementMarkers (fun v => (selected v : Set V)) p Z (n i) (v i) := by
  classical
  let := Fintype.ofFinite I
  have hpaths : ∀ i, ∃ edges : Finset (V × V),
      (∀ e ∈ edges, e.2 ∈ children e.1) ∧
      y i ∈ refinementMarkers (fun v => (refinementChildrenFromEdges edges v : Set V))
        p Z (n i) (v i) :=
    fun i => exists_edges_of_mem_refinementMarkers children p Z (n i) (v i) (hy i)
  choose edges hvalid hmem using hpaths
  let allEdges := Finset.univ.biUnion edges
  have hedge (i : I) : edges i ⊆ allEdges := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩
  refine ⟨refinementChildrenFromEdges allEdges, ?_, ?_, ?_⟩
  · intro v w hw
    have he := (mem_refinementChildrenFromEdges allEdges v w).mp hw
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact hvalid i (v, w) hi
  · apply (allEdges.image Prod.fst).finite_toSet.subset
    intro v hv
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hv
    exact Finset.mem_image.mpr ⟨(v, w),
      (mem_refinementChildrenFromEdges allEdges v w).mp hw, rfl⟩
  · intro i
    exact refinementMarkers_mono_children (refinementChildrenFromEdges_mono (hedge i))
      p Z (n i) (v i) (hmem i)

/-- In particular, every finite family of actual incidences with the full
refined forest is retained. The sets U may be the original half-test-balls;
the points and roots selected here are their actual incidence witnesses. -/
private theorem exists_finset_children_preserving_refinement_intersections
    {I : Type*} [Finite I]
    (children : V → Set V) (roots : Finset V) (p : V → E) (Z : V → Set E)
    (n : ℕ) (U : I → Set E)
    (hmeet : ∀ i, (U i ∩ ⋃ v ∈ roots,
      refinementMarkers children p Z n v).Nonempty) :
    ∃ selected : V → Finset V,
      (∀ v, (selected v : Set V) ⊆ children v) ∧
      {v | selected v ≠ ∅}.Finite ∧
      ∀ i, (U i ∩ ⋃ v ∈ roots,
        refinementMarkers (fun v => (selected v : Set V)) p Z n v).Nonempty := by
  classical
  have hchoose : ∀ i, ∃ v ∈ roots, ∃ y : E,
      y ∈ U i ∧ y ∈ refinementMarkers children p Z n v := by
    intro i
    obtain ⟨y, hyU, hym⟩ := hmeet i
    obtain ⟨v, hv⟩ := mem_iUnion.mp hym
    obtain ⟨hvr, hyv⟩ := mem_iUnion.mp hv
    exact ⟨v, hvr, y, hyU, hyv⟩
  choose v hv y hyU hym using hchoose
  obtain ⟨selected, hsub, hfinite, hy⟩ :=
    exists_finset_children_preserving_refinement_witnesses
      children p Z (fun _ => n) v y hym
  refine ⟨selected, hsub, hfinite, ?_⟩
  intro i
  exact ⟨y i, hyU i, mem_iUnion.mpr ⟨v i, mem_iUnion.mpr ⟨hv i, hy i⟩⟩⟩

/-- Removing available children only removes genuine local markers. Thus a
local packing statement for the full marker set applies to every retained test
family with the same centers, radii, constant and ambient window. -/
private theorem local_refinement_markers_subset
    (children : V → Set V) (selected : V → Finset V)
    (hsub : ∀ v, (selected v : Set V) ⊆ children v)
    (p : V → E) (Z : V → Set E) (v : V) :
    Z v ∪ p '' (selected v : Set V) ⊆ Z v ∪ p '' children v := by
  exact union_subset_union Subset.rfl (image_mono (hsub v))

/-- Retained node occurrences preserve their exact original generation. With
identity centers and no terminal markers, the same marker recursion is simply
the set of vertices reached in exactly the specified number of child steps. -/
private theorem refinementNodes_original_generation [DecidableEq V]
    (children : V → Set V) (selected : V → Finset V)
    (hsub : ∀ v, (selected v : Set V) ⊆ children v)
    (n : ℕ) (root : V) {m : ℕ} {v : V}
    (hv : (m, v) ∈ refinementNodes selected n root) :
    m ≤ n ∧ v ∈ refinementMarkers children (id : V → V) (fun _ => ∅)
      (n - m) root := by
  induction n generalizing root with
  | zero =>
      have heq : (m, v) = (0, root) := by
        simpa only [refinementNodes, Finset.mem_singleton] using hv
      have hm : m = 0 := congrArg Prod.fst heq
      have hvroot : v = root := congrArg Prod.snd heq
      subst m
      subst v
      exact ⟨le_rfl, by simp [refinementMarkers]⟩
  | succ n ih =>
      rcases Finset.mem_insert.mp hv with htop | hchild
      · have hm : m = n + 1 := congrArg Prod.fst htop
        have hvroot : v = root := congrArg Prod.snd htop
        subst m
        subst v
        exact ⟨le_rfl, by simp [refinementMarkers]⟩
      · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hchild
        obtain ⟨hm, hvgen⟩ := ih w hvw
        refine ⟨hm.trans (Nat.le_succ n), ?_⟩
        rw [Nat.succ_sub hm]
        apply Or.inr
        exact mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hsub root hw, hvgen⟩⟩

/-- The extended sum over an arbitrary child set bounds every finite child
subfamily. It implies finite content estimates, not finite branching. -/
private theorem sum_child_pow_le_of_tsum_subtype_le
    (children : Set V) (selected : Finset V) (hsub : (selected : Set V) ⊆ children)
    (r : V → ℝ) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ v, 0 ≤ r v)
    (hcontent : ∑' w : children, ENNReal.ofReal (r w) ^ k ≤ ENNReal.ofReal B) :
    ∑ w ∈ selected, r w ^ k ≤ B := by
  have hh := (ENNReal.tsum_mono_subtype (fun w => ENNReal.ofReal (r w) ^ k) hsub).trans
    hcontent
  have hfinite : (∑ w ∈ selected, ENNReal.ofReal (r w) ^ k) ≤ ENNReal.ofReal B := by
    rw [← Finset.tsum_subtype selected (fun w => ENNReal.ofReal (r w) ^ k)]
    exact hh
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  calc
    ENNReal.ofReal (∑ w ∈ selected, r w ^ k) =
        ∑ w ∈ selected, ENNReal.ofReal (r w) ^ k := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => pow_nonneg (hr w) k)]
      exact Finset.sum_congr rfl fun w _ => ENNReal.ofReal_pow (hr w) k
    _ ≤ ENNReal.ofReal B := hfinite

section NormedWindow
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- The finite-depth geometric-sum estimate applies to arbitrary available children.
The child content factor need only be nonnegative, and may exceed one. Only
finite test witnesses are retained, so nonnegative child content and genuine
local packing descend by subset without any finite-branching hypothesis. -/
theorem sum_pow_le_of_refinementForest_geom_sum
    {I : Type*} [Fintype I]
    (children : V → Set V) (roots : Finset V)
    (p : V → X) (r : V → ℝ) (Z : V → Set X) (n k : ℕ) (C : ℝ)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {η : ℝ} (hη : 0 ≤ η)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hlocal : ∀ m v, (∃ root ∈ roots, m + 1 ≤ n ∧
      v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) (n - (m + 1)) root) →
      ∀ (J : Finset I) (z : I → X) (t : I → ℝ),
        (∀ i ∈ J, 0 < t i) →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
        (∀ i ∈ J, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
        (∀ i ∈ J, (ball (z i) (t i / 2) ∩
          (Z v ∪ p '' children v)).Nonempty) →
        ∑ i ∈ J, t i ^ k ≤ C * r v ^ k)
    (x : I → X) (s : I → ℝ) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i, ball (x i) (s i) ⊆ ball o R)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
      ⋃ v ∈ roots, refinementMarkers children p Z n v).Nonempty) :
    ∑ i, s i ^ k ≤ (roots.card : ℝ) * R ^ k +
      (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) * ∑ j ∈ Finset.range (n + 1), η ^ j := by
  classical
  obtain ⟨selected, hsub, _, hmeet'⟩ :=
    exists_finset_children_preserving_refinement_intersections children roots p Z n
      (fun i => ball (x i) (s i / 2)) hmeet
  apply sum_pow_le_of_finset_refinementForest_geom_sum selected roots p r Z n k C hr hZ
    (fun v w hw => hchild v w (hsub v hw))
    (fun v w hw => hshrink v w (hsub v hw)) hη
    (fun v => sum_child_pow_le_of_tsum_subtype_le (children v) (selected v) (hsub v)
      r k (mul_nonneg hη (pow_nonneg (hr v).le k)) (fun w => (hr w).le) (hcontent v))
    ?_ x s o hR hwindow hdisjoint hmeet'
  intro m v hv F z t ht hd hw hm
  obtain ⟨root, hroot, hnode⟩ := Finset.mem_biUnion.mp hv
  have hgen := refinementNodes_original_generation children selected hsub n root hnode
  apply hlocal m v ⟨root, hroot, hgen⟩ F z t ht hd hw
  intro i hi
  obtain ⟨y, hy, hym⟩ := hm i hi
  exact ⟨y, hy, local_refinement_markers_subset children selected hsub p Z v hym⟩


/-- Contracting child content gives the depth-independent specialization. -/
theorem sum_pow_le_of_refinementForest
    {I : Type*} [Fintype I]
    (children : V → Set V) (roots : Finset V)
    (p : V → X) (r : V → ℝ) (Z : V → Set X) (n k : ℕ) (C : ℝ)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {η : ℝ} (hη : 0 ≤ η) (hηone : η < 1)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hlocal : ∀ m v, (∃ root ∈ roots, m + 1 ≤ n ∧
      v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) (n - (m + 1)) root) →
      ∀ (J : Finset I) (z : I → X) (t : I → ℝ),
        (∀ i ∈ J, 0 < t i) →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
        (∀ i ∈ J, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
        (∀ i ∈ J, (ball (z i) (t i / 2) ∩
          (Z v ∪ p '' children v)).Nonempty) →
        ∑ i ∈ J, t i ^ k ≤ C * r v ^ k)
    (x : I → X) (s : I → ℝ) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i, ball (x i) (s i) ⊆ ball o R)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
      ⋃ v ∈ roots, refinementMarkers children p Z n v).Nonempty) :
    ∑ i, s i ^ k ≤ (roots.card : ℝ) * R ^ k +
      (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) / (1 - η) := by
  have hfinite := sum_pow_le_of_refinementForest_geom_sum children roots p r Z n k C
    hr hZ hchild hshrink hη hcontent hlocal x s o hR hwindow hdisjoint hmeet
  have hgeom : (∑ j ∈ Finset.range (n + 1), η ^ j) ≤ 1 / (1 - η) := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hη hηone)
  have hcoef : 0 ≤ (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) k)
      (le_trans (by norm_num) (le_max_right C 1)))
      (Finset.sum_nonneg fun v _ => pow_nonneg (hr v).le k)
  exact hfinite.trans (by
    simpa only [mul_one_div] using
      add_le_add (show (roots.card : ℝ) * R ^ k ≤ (roots.card : ℝ) * R ^ k from le_rfl)
        (mul_le_mul_of_nonneg_left hgeom hcoef))

end NormedWindow

universe u
section ArbitraryIndex
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- The same finite-depth geometric-sum bound holds for an arbitrary index type.
The local
hypothesis is genuine finite-family packing at each processed parent marker
set; the global extended sum is derived by taking the supremum of finite tests.
There is no countability, global packing premise or assumed selected limit. -/
theorem tsum_pow_le_of_refinementForest_geom_sum
    {I : Type u}
    (children : V → Set V) (roots : Finset V)
    (p : V → X) (r : V → ℝ) (Z : V → Set X) (n k : ℕ) (C : ℝ)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {η : ℝ} (hη : 0 ≤ η)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hlocal : ∀ m v, (∃ root ∈ roots, m + 1 ≤ n ∧
      v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) (n - (m + 1)) root) →
      ∀ (J : Type u) [Fintype J] [DecidableEq J]
        (F : Finset J) (z : J → X) (t : J → ℝ),
        (∀ i ∈ F, 0 < t i) →
        (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
        (∀ i ∈ F, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
        (∀ i ∈ F, (ball (z i) (t i / 2) ∩
          (Z v ∪ p '' children v)).Nonempty) →
        ∑ i ∈ F, t i ^ k ≤ C * r v ^ k)
    (x : I → X) (s : I → ℝ) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i, ball (x i) (s i) ⊆ ball o R)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
      ⋃ v ∈ roots, refinementMarkers children p Z n v).Nonempty) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      ENNReal.ofReal ((roots.card : ℝ) * R ^ k +
        (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) * ∑ j ∈ Finset.range (n + 1), η ^ j) := by
  classical
  have hs (i : I) : 0 < s i := by
    obtain ⟨y, hy, _⟩ := hmeet i
    change dist y (x i) < s i / 2 at hy
    linarith only [hy, dist_nonneg (x := y) (y := x i)]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have hfinite := sum_pow_le_of_refinementForest_geom_sum (I := F) children roots p r Z n k C
    hr hZ hchild hshrink hη hcontent
    (fun m v hmv => hlocal m v hmv F)
    (fun i => x (i : I)) (fun i => s (i : I)) o hR
    (fun i => hwindow i)
    (fun i j hij => hdisjoint i j (fun heq => hij (Subtype.ext heq)))
    (fun i => hmeet i)
  have hsum : (∑ i ∈ F, s i ^ k) ≤ (roots.card : ℝ) * R ^ k +
      (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) * ∑ j ∈ Finset.range (n + 1), η ^ j := by
    rw [← Finset.sum_coe_sort F (fun i => s i ^ k)]
    exact hfinite
  calc
    (∑ i ∈ F, ENNReal.ofReal (s i) ^ k) = ENNReal.ofReal (∑ i ∈ F, s i ^ k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hs i).le k)]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_pow (hs i).le k).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum


/-- Arbitrary-index packing with contracting content is uniform in depth. -/
theorem tsum_pow_le_of_refinementForest
    {I : Type u}
    (children : V → Set V) (roots : Finset V)
    (p : V → X) (r : V → ℝ) (Z : V → Set X) (n k : ℕ) (C : ℝ)
    (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {η : ℝ} (hη : 0 ≤ η) (hηone : η < 1)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hlocal : ∀ m v, (∃ root ∈ roots, m + 1 ≤ n ∧
      v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) (n - (m + 1)) root) →
      ∀ (J : Type u) [Fintype J] [DecidableEq J]
        (F : Finset J) (z : J → X) (t : J → ℝ),
        (∀ i ∈ F, 0 < t i) →
        (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
        (∀ i ∈ F, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
        (∀ i ∈ F, (ball (z i) (t i / 2) ∩
          (Z v ∪ p '' children v)).Nonempty) →
        ∑ i ∈ F, t i ^ k ≤ C * r v ^ k)
    (x : I → X) (s : I → ℝ) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i, ball (x i) (s i) ⊆ ball o R)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
      ⋃ v ∈ roots, refinementMarkers children p Z n v).Nonempty) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      ENNReal.ofReal ((roots.card : ℝ) * R ^ k +
        (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) / (1 - η)) := by
  have hfinite := tsum_pow_le_of_refinementForest_geom_sum children roots p r Z n k C
    hr hZ hchild hshrink hη hcontent hlocal x s o hR hwindow hdisjoint hmeet
  have hgeom : (∑ j ∈ Finset.range (n + 1), η ^ j) ≤ 1 / (1 - η) := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hη hηone)
  have hcoef : 0 ≤ (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) k)
      (le_trans (by norm_num) (le_max_right C 1)))
      (Finset.sum_nonneg fun v _ => pow_nonneg (hr v).le k)
  exact hfinite.trans (ENNReal.ofReal_le_ofReal (by
    simpa only [mul_one_div] using
      add_le_add (show (roots.card : ℝ) * R ^ k ≤ (roots.card : ℝ) * R ^ k from le_rfl)
        (mul_le_mul_of_nonneg_left hgeom hcoef)))

end ArbitraryIndex
end Metric
