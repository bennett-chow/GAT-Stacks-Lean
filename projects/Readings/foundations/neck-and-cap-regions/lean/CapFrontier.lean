/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCoverClassification
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Max
import Mathlib.Tactic.Linarith

/-!
# Two cap regions at the end of a chain of necks

On a proper metric space choose a starting cap by a finite cover. A
second core reaching the frontier of an extended region cannot lie
on the same side of the common sphere, subject to the stated level
conditions. The result "close" proves that the two closed sides cover
the component. The result "classify" applies the cap classification and
free product argument in DifferentialGeometry to the resulting cover.

For the geometric argument see Morgan and Tian, Ricci Flow and the Poincare
Conjecture, Definition 9.72 and Claims 19.22 to 19.24. The construction of
the chain, the supply of the common sphere and the two smooth CapCore
structures are geometric inputs. The three numerical estimates for the
overlap appear separately below.
-/

open Metric Set Topology

noncomputable section
namespace RicciFlow.Topology.CapFrontier

section Selection
variable {X : Type*} [PseudoMetricSpace X] {r : ℝ} {A B K T : Set X}

-- BEGIN READER buffer
theorem buffer (h : ∀ y ∈ A, ball y r ⊆ B) (x : X) (hx : x ∈ closure A) :
    ball x r ⊆ B := by
  intro z hz
  have dz := mem_ball.mp hz
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp hx (r - dist z x) (sub_pos.mpr dz)
  exact h y hy (mem_ball.mpr (by linarith [dist_triangle z x y]))
-- END READER buffer

def full (T : Set X) (r : ℝ) (A : Set X) := {p ∈ T | ball p (r / 2) ⊆ A}

-- BEGIN READER larger
theorem larger (cover : K ⊆ ⋃ p ∈ T, ball p (r / 2)) (sub : A ⊆ B)
    {x : X} (inside : x ∈ K) (miss : x ∉ A) (new : ball x r ⊆ B) :
    full T r A ⊂ full T r B := by
  refine ⟨fun p h => ⟨h.1, h.2.trans sub⟩, ?_⟩
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp (cover inside)
  have eq := mem_ball.mp h
  have incl : ball p (r / 2) ⊆ B := by
    intro y hy
    apply new
    apply mem_ball.mpr
    rw [dist_comm] at eq
    linarith [dist_triangle y p x, mem_ball.mp hy]
  exact fun rev => miss ((rev (show p ∈ full T r B from ⟨hp, incl⟩)).2 h)
-- END READER larger

variable {ι : Type*} {U core : ι → Set X}

-- BEGIN READER choice
theorem choice (hc : IsCompact K) (hr : 0 < r) {L : Set ι} (hn : L.Nonempty)
    (o : ∀ i ∈ L, IsOpen (U i))
    (contained : ∀ i ∈ L, closure (core i) ⊆ K)
    (width : ∀ i ∈ L, ∀ x ∈ core i, ball x r ⊆ U i) :
    ∃ i ∈ L, ∀ j ∈ L, U i ⊆ U j → Disjoint (closure (core j)) (frontier (U i)) := by
  obtain ⟨T, _, fin, cov⟩ := hc.finite_cover_balls (half_pos hr)
  let f : ι → Set X := fun i => full T r (U i)
  have hfin : (f '' L).Finite := by
    apply fin.powerset.subset
    rintro _ ⟨i, _, rfl⟩
    exact fun _ h => h.1
  obtain ⟨i, hi, max⟩ := Set.Finite.exists_maximalFor' f L hfin hn
  refine ⟨i, hi, fun j hj sub => disjoint_left.mpr ?_⟩
  intro x hx bd
  have out : x ∉ U i := by
    intro h
    have e : x ∈ U i ∩ frontier (U i) := ⟨h, bd⟩
    rw [(o i hi).inter_frontier_eq] at e
    exact e
  have lt := larger cov sub (contained j hj hx) out (buffer (width j hj) x hx)
  exact lt.2 (max hj lt.1)
-- END READER choice

-- BEGIN READER bounded
theorem bounded [ProperSpace X] (x : X) {D : ℝ} (hr : 0 < r)
    (has : ∃ i, x ∈ U i) (o : ∀ i, IsOpen (U i))
    (bound : ∀ i, x ∈ U i → ∀ y ∈ U i, dist y x ≤ D)
    (width : ∀ i, x ∈ U i → ∀ y ∈ core i, ball y r ⊆ U i) :
    ∃ i, x ∈ U i ∧ ∀ j, U i ⊆ U j → Disjoint (closure (core j)) (frontier (U i)) := by
  let L := {i | x ∈ U i}
  have contained : ∀ i ∈ L, closure (core i) ⊆ closedBall x D := by
    intro i hi y hy
    have mem := buffer (width i hi) y hy (mem_ball_self hr)
    exact mem_closedBall.mpr (bound i hi y mem)
  obtain ⟨i, hi, done⟩ := choice (isCompact_closedBall x D) hr (show L.Nonempty from has)
    (fun i _ => o i) contained width
  exact ⟨i, hi, fun j sub => done j (sub hi) sub⟩
-- END READER bounded

end Selection

section Regions

universe u
variable {X : Type u} [TopologicalSpace X] {A B K T : Set X}

-- BEGIN READER stay
theorem stay (conn : IsPreconnected K) (meet : (K ∩ A).Nonempty)
    (openA : IsOpen A) (avoid : Disjoint K (frontier A)) : K ⊆ A := by
  have cov : K ⊆ A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases c : x ∈ closure A
    · left
      by_contra out
      exact disjoint_left.mp avoid hx ⟨c, fun h => out (interior_subset h)⟩
    · exact Or.inr c
  have dis : Disjoint A (closure A)ᶜ :=
    disjoint_left.mpr fun _ h e => e (subset_closure h)
  rcases conn.subset_or_subset openA isClosed_closure.isOpen_compl dis cov with h | h
  · exact h
  · obtain ⟨x, h₁, h₂⟩ := meet
    exact False.elim (h h₁ (subset_closure h₂))
-- END READER stay

variable {P V : Set X}

-- BEGIN READER reach
theorem reach (openP : IsOpen P) (openA : IsOpen A) (incl : P ⊆ A)
    (conn : IsPreconnected K) (meet : (K ∩ P).Nonempty)
    (outer : (K ∩ frontier A).Nonempty)
    (blocked : P ⊆ V → Disjoint (closure K) (frontier P)) : ¬ P ⊆ V := by
  intro sub
  have inside := stay conn meet openP ((blocked sub).mono_left subset_closure)
  obtain ⟨x, hx, bd⟩ := outer
  have h : x ∈ A ∩ frontier A := ⟨incl (inside hx), bd⟩
  rw [openA.inter_frontier_eq] at h
  exact h
-- END READER reach

-- BEGIN READER facing
theorem facing {L R : Set X} (openP : IsOpen P) (openA : IsOpen A) (incl : P ⊆ A)
    (conn : IsPreconnected K) (outer : (K ∩ frontier A).Nonempty)
    (blocked : P ⊆ V → Disjoint (closure K) (frontier P))
    (left : closure L ⊆ A) (right : R ⊆ V)
    (level : K ⊆ closure R ∨ ((L ∩ P).Nonempty ∧ R ⊆ K ∧ A \ L ⊆ V)) : L ≠ R := by
  rintro rfl
  rcases level with h | ⟨base, h, tail⟩
  · obtain ⟨x, hx, bd⟩ := outer
    have e : x ∈ A ∩ frontier A := ⟨left (h hx), bd⟩
    rw [openA.inter_frontier_eq] at e
    exact e
  · obtain ⟨x, hx, hp⟩ := base
    apply reach openP openA incl conn ⟨x, h hx, hp⟩ outer blocked
    intro y hy
    by_cases hl : y ∈ L
    · exact right hl
    · exact tail ⟨incl hy, hl⟩
-- END READER facing

-- BEGIN READER sides
theorem sides (oa : IsOpen A) (ob : IsOpen B) (ca : IsConnected A) (cb : IsConnected B)
    (fa : frontier A = T) (fb : frontier B = T) (ne : A ≠ B) : Disjoint A B := by
  by_contra h
  have meets : (A ∩ B).Nonempty := not_disjoint_iff_nonempty_inter.mp h
  have da : Disjoint A (frontier B) := by
    rw [fb, ← fa, disjoint_iff_inter_eq_empty]
    exact oa.inter_frontier_eq
  have db : Disjoint B (frontier A) := by
    rw [fa, ← fb, disjoint_iff_inter_eq_empty]
    exact ob.inter_frontier_eq
  exact ne ((stay ca.isPreconnected meets ob da).antisymm
    (stay cb.isPreconnected (inter_comm A B ▸ meets) oa db))
-- END READER sides

-- BEGIN READER outer_band
theorem outer_band {L m a d : ℝ} (length : 1000 ≤ L) (s : 1 / 2 ≤ m)
    (height : 87 / 100 * L ≤ a) (estimate : d ≤ 7 + 2 * (L - a)) :
    d < 99 / 100 * (L * m) := by
  have h := mul_le_mul_of_nonneg_left s (show 0 ≤ L by linarith)
  linarith
-- END READER outer_band

-- BEGIN READER leaf
theorem leaf {L m d : ℝ} (length : 1000 ≤ L) (s : m ≤ 2) (estimate : d ≤ 7 * m) :
    d < (1 / 2) * (L - 9 / 10 * L) := by
  linarith
-- END READER leaf

-- BEGIN READER oscillation
theorem oscillation {L m a : ℝ} (length : 1000 ≤ L) (s : m ≤ 2)
    (change : |a - 9 / 10 * L| ≤ 2 * (7 * m)) :
    87 / 100 * L < a ∧ a < 93 / 100 * L := by
  obtain ⟨h, h'⟩ := abs_le.mp change
  constructor <;> linarith
-- END READER oscillation

-- BEGIN READER meet
theorem meet (a : IsPreconnected A) (p : IsOpen P) (pne : P.Nonempty) (oa : IsOpen A) (incl : P ⊆ A)
    (k : IsOpen K) (ck : IsPreconnected K) (sub : K ⊆ V)
    (outer : (K ∩ frontier A).Nonempty)
    (blocked : P ⊆ V → Disjoint (closure K) (frontier P)) :
    (A ∩ frontier K).Nonempty := by
  obtain ⟨x, hx, bd⟩ := outer
  obtain ⟨y, hy, ay⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure bd) K (k.mem_nhds hx)
  by_contra h
  rw [← not_disjoint_iff_nonempty_inter, not_not] at h
  have ak := stay a ⟨y, ay, hy⟩ k h
  obtain ⟨v, hv⟩ := pne
  exact reach p oa incl ck ⟨v, ak (incl hv), hv⟩ ⟨x, hx, bd⟩ blocked
    (incl.trans (ak.trans sub))
-- END READER meet

def TwoHalves (T : Set X) : Prop :=
  ∃ U V : Set X, IsPreconnected U ∧ IsPreconnected V ∧
    Disjoint U T ∧ Disjoint V T ∧ ∀ x ∈ T, T ∪ (U ∪ V) ∈ 𝓝 x

-- BEGIN READER occupies
theorem occupies {U W : Set X} (a : IsOpen A) (fa : frontier A = T)
    (cu : IsPreconnected U) (cw : IsPreconnected W) (du : Disjoint U T) (dw : Disjoint W T)
    {x : X} (hx : x ∈ T) (n : T ∪ (U ∪ W) ∈ 𝓝 x) :
    (U.Nonempty ∧ U ⊆ A) ∨ (W.Nonempty ∧ W ⊆ A) := by
  have h : x ∈ frontier A := fa.symm ▸ hx
  obtain ⟨y, hy, ha⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure h) _ n
  rcases hy with ht | hu | hw
  · rw [← fa, a.frontier_eq] at ht
    exact False.elim (ht.2 ha)
  · exact Or.inl ⟨⟨y, hu⟩, stay cu ⟨y, hu, ha⟩ a (by rwa [fa])⟩
  · exact Or.inr ⟨⟨y, hw⟩, stay cw ⟨y, hw, ha⟩ a (by rwa [fa])⟩
-- END READER occupies

-- BEGIN READER cover
theorem cover [PreconnectedSpace X] (oa : IsOpen A) (ob : IsOpen B) (ne : A.Nonempty)
    (fa : frontier A = T) (fb : frontier B = T) (dis : Disjoint A B) (collar : TwoHalves T) :
    closure A ∪ closure B = univ := by
  obtain ⟨U, W, cu, cw, du, dw, n⟩ := collar
  have interior : IsOpen (closure A ∪ closure B) := by
    rw [closure_eq_self_union_frontier, closure_eq_self_union_frontier B, fa, fb]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have around (h : x ∈ T) : (A ∪ T) ∪ (B ∪ T) ∈ 𝓝 x := by
      apply Filter.mem_of_superset (n _ h)
      have a := occupies oa fa cu cw du dw h (n _ h)
      have b := occupies ob fb cu cw du dw h (n _ h)
      intro y hy
      rcases hy with t | u | w
      · exact Or.inl (Or.inr t)
      · rcases a with au | aw
        · exact Or.inl (Or.inl (au.2 u))
        · rcases b with bu | bw
          · exact Or.inr (Or.inl (bu.2 u))
          · obtain ⟨v, hv⟩ := aw.1
            exact False.elim (disjoint_left.mp dis (aw.2 hv) (bw.2 hv))
      · rcases a with au | aw
        · rcases b with bu | bw
          · obtain ⟨v, hv⟩ := au.1
            exact False.elim (disjoint_left.mp dis (au.2 hv) (bu.2 hv))
          · exact Or.inr (Or.inl (bw.2 w))
        · exact Or.inl (Or.inl (aw.2 w))
    rcases hx with (h | h) | (h | h)
    · exact Filter.mem_of_superset (oa.mem_nhds h) fun _ y => Or.inl (Or.inl y)
    · exact around h
    · exact Filter.mem_of_superset (ob.mem_nhds h) fun _ y => Or.inr (Or.inl y)
    · exact around h
  exact IsClopen.eq_univ ⟨isClosed_closure.union isClosed_closure, interior⟩
    ((ne.mono subset_closure).inl)
-- END READER cover

-- BEGIN READER close
theorem close [PreconnectedSpace X] {L R : Set X}
    (openP : IsOpen P) (openA : IsOpen A) (incl : P ⊆ A)
    (conn : IsPreconnected K) (outer : (K ∩ frontier A).Nonempty)
    (blocked : P ⊆ V → Disjoint (closure K) (frontier P))
    (left : closure L ⊆ A) (right : closure R ⊆ V)
    (level : K ⊆ closure R ∨ ((L ∩ P).Nonempty ∧ R ⊆ K ∧ A \ L ⊆ V))
    (ol : IsOpen L) (or' : IsOpen R) (cl : IsConnected L) (cr : IsConnected R)
    (fl : frontier L = T) (fr : frontier R = T) (collar : TwoHalves T) :
    Disjoint L R ∧ closure L ∪ closure R = univ ∧ A ∪ V = univ := by
  have different := facing openP openA incl conn outer blocked left
    (subset_closure.trans right) level
  have d := sides ol or' cl cr fl fr different
  have all := cover ol or' cl.nonempty fl fr d collar
  exact ⟨d, all, Set.eq_univ_of_univ_subset (all ▸ union_subset_union left right)⟩
-- END READER close

-- BEGIN READER border
theorem border (oa : IsOpen A) (ob : IsOpen B) (d : Disjoint A B)
    (fa : frontier A = T) (fb : frontier B = T) :
    closure B ∩ closure A = frontier (closure A) := by
  have da : Disjoint (closure A) B := d.closure_left ob
  have both : Disjoint (interior (closure A)) (closure B) :=
    (da.mono_left interior_subset).closure_right isOpen_interior
  rw [isClosed_closure.frontier_eq]
  ext x
  constructor
  · exact fun h => ⟨h.2, fun hx => disjoint_left.mp both hx h.1⟩
  · rintro ⟨hx, no⟩
    have edge : x ∈ frontier A := by
      rw [oa.frontier_eq]
      exact ⟨hx, fun h => no ((interior_maximal subset_closure oa) h)⟩
    rw [fa, ← fb] at edge
    exact ⟨frontier_subset_closure edge, hx⟩
-- END READER border

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

-- BEGIN READER classify
theorem classify [PreconnectedSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold I3 ∞ X] [T2Space X] {L R : Set X}
    (openP : IsOpen P) (openA : IsOpen A) (incl : P ⊆ A)
    (conn : IsPreconnected K) (outer : (K ∩ frontier A).Nonempty)
    (blocked : P ⊆ V → Disjoint (closure K) (frontier P))
    (left : closure L ⊆ A) (right : closure R ⊆ V)
    (level : K ⊆ closure R ∨ ((L ∩ P).Nonempty ∧ R ⊆ K ∧ A \ L ⊆ V))
    (ol : IsOpen L) (or' : IsOpen R) (cl : IsConnected L) (cr : IsConnected R)
    (fl : frontier L = T) (fr : frontier R = T) (collar : TwoHalves T)
    (capL : CapCore (closure L)) (capR : CapCore (closure R)) :
    isPoincareStandard X ∧ (SimplyConnectedSpace X →
      Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)) := by
  obtain ⟨d, all, _⟩ :=
    close openP openA incl conn outer blocked left right level ol or' cl cr fl fr collar
  have presentation := isPoincareStandard_of_capCore_cover capL capR
    (border ol or' d fl fr) all
  refine ⟨presentation, ?_⟩
  intro simply
  exact exists_diffeomorph_standardThreeSphere_of_isPoincareStandard presentation
-- END READER classify

end Regions
end RicciFlow.Topology.CapFrontier
