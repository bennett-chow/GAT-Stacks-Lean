/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Ambient inverse Lipschitz control on finitely many disjoint marked compact cores -/
open Filter Metric Set
open scoped Topology
namespace BryantBlueprint.SphericalEnd

private theorem eventually_forall_compactSpace_of_locally {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y, P i y := by
  classical
  choose U hopen hmem hlocal using h
  obtain ⟨T,hcover⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x,hmem x⟩)
  filter_upwards [T.eventually_all.mpr (fun i _ => hlocal i)] with n hn y
  obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
  exact hn j hj y hy

/-- The compact cores may have different parameter spaces. Uniform convergence
in a common ambient metric and local inverse control on each lift yield a
single inverse Lipschitz estimate for all cross-chart physical point pairs. -/
theorem eventually_inverse_lipschitz_finite_cores {κ Z ι : Type*} [Finite κ]
    {X : κ → Type*} [∀ a, TopologicalSpace (X a)] [∀ a, CompactSpace (X a)]
    [MetricSpace Z] {l : Filter ι} (j : ∀ a, X a → Z) (jₙ : ι → ∀ a, X a → Z)
    (hj : ∀ a, Continuous (j a)) (hinj : ∀ a, Function.Injective (j a))
    (hdis : Pairwise (fun a b => Disjoint (range (j a)) (range (j b))))
    (hclose : ∀ a, ∀ ε > 0, ∀ᶠ n in l, ∀ x, dist (jₙ n a x) (j a x) < ε)
    (hloc : ∀ a x, ∃ U : Set (X a), IsOpen U ∧ x ∈ U ∧ ∀ᶠ n in l,
      ∀ y ∈ U, ∀ z ∈ U, dist (j a y) (j a z) ≤ 2 * dist (jₙ n a y) (jₙ n a z)) :
    ∀ᶠ n in l, ∀ a b x y, dist (j a x) (j b y) ≤ 2 * dist (jₙ n a x) (jₙ n b y) := by
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  have h := eventually_forall_compactSpace_of_locally (l := l) (X := X a × X b)
    (P := fun n z => dist (j a z.1) (j b z.2) ≤ 2 * dist (jₙ n a z.1) (jₙ n b z.2)) (fun z => ?_)
  · exact h.mono fun n hn x y => hn (x,y)
  by_cases he : j a z.1 = j b z.2
  · have hab : a = b := by
      by_contra hab
      exact Set.disjoint_left.mp (hdis hab) (mem_range_self z.1) ⟨z.2,he.symm⟩
    subst b
    obtain ⟨U,hopen,hmem,hU⟩ := hloc a z.1
    refine ⟨U ×ˢ U,hopen.prod hopen,⟨hmem,hinj a he ▸ hmem⟩,?_⟩
    exact hU.mono fun n hn y hy => hn _ hy.1 _ hy.2
  · let d := dist (j a z.1) (j b z.2) / 2
    have hd : 0 < d := half_pos (dist_pos.mpr he)
    let U : Set (X a × X b) := {p | d < dist (j a p.1) (j b p.2)}
    have hopen : IsOpen U := isOpen_lt continuous_const
      (((hj a).comp continuous_fst).dist ((hj b).comp continuous_snd))
    refine ⟨U,hopen,by change d < _; exact half_lt_self (dist_pos.mpr he),?_⟩
    filter_upwards [hclose a (d/4) (by positivity),hclose b (d/4) (by positivity)]
      with n ha hb (x,y) hy
    change d < dist (j a x) (j b y) at hy
    have htri := dist_triangle4 (j a x) (jₙ n a x) (jₙ n b y) (j b y)
    rw [dist_comm (j a x) (jₙ n a x)] at htri
    change dist (j a x) (j b y) ≤ _
    linarith [ha x,hb y]

end BryantBlueprint.SphericalEnd
