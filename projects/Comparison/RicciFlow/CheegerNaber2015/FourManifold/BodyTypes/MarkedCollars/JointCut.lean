import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith

/-! One regular scalar cut for a finite family of separated boundary collars. -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
variable {J X : Type*} [Fintype J] [TopologicalSpace X]

/-- Each individual end function equals −1 on the retained side away from its collar.
Only one end may vary locally. -/
def jointBodyCut (f : J → X → ℝ) (x : X) : ℝ := -1 + ∑ j, (f j x + 1)

/-- Pairwise disjoint closed supports of the deviations from each retained plateau. -/
def SeparatedBodyEnds (f : J → X → ℝ) : Prop :=
  Pairwise fun i j => Disjoint (tsupport (fun x => f i x + 1)) (tsupport (fun x => f j x + 1))

variable {f : J → X → ℝ}

omit [Fintype J] in
theorem SeparatedBodyEnds.other_plateaus [Finite J] (h : SeparatedBodyEnds f) {x : X} {j : J}
    (hx : x ∈ tsupport (fun y => f j y + 1)) :
    ∀ᶠ y in 𝓝 x, ∀ k, k ≠ j → f k y = -1 := by
  apply Filter.eventually_all.mpr
  intro k
  by_cases he : k = j
  · exact Eventually.of_forall (fun _ hn => (hn he).elim)
  have hnot : x ∉ tsupport (fun y => f k y + 1) := fun hy => Set.disjoint_left.mp (h he) hy hx
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy _
  change f k y + 1 = 0 at hy
  linarith

omit [TopologicalSpace X] in
private theorem joint_eq_of_other_plateaus (f : J → X → ℝ) (j : J) (x : X)
    (h : ∀ k, k ≠ j → f k x = -1) : jointBodyCut f x = f j x := by
  classical
  rw [jointBodyCut,Finset.sum_eq_single j (fun k _ hk => by rw [h k hk]; norm_num)
    (fun hn => (hn (Finset.mem_univ _)).elim)]
  ring

/-- On the actual support of end j the combined cut agrees with it in a full neighborhood. -/
theorem SeparatedBodyEnds.germ_at_end (h : SeparatedBodyEnds f) {j : J} {x : X}
    (hx : x ∈ tsupport (fun y => f j y + 1)) : jointBodyCut f =ᶠ[𝓝 x] f j := by
  filter_upwards [h.other_plateaus hx] with y hy using joint_eq_of_other_plateaus f j y hy

/-- Every point, including boundary points of the support and points in the unmarked
core, has a neighborhood where only one of the original formulas is used. -/
theorem SeparatedBodyEnds.germ (h : SeparatedBodyEnds f) (x : X) :
    (jointBodyCut f =ᶠ[𝓝 x] fun _ => -1) ∨
      ∃ j, (jointBodyCut f =ᶠ[𝓝 x] f j) ∧ x ∈ tsupport (fun y => f j y + 1) := by
  classical
  by_cases hh : ∃ j, x ∈ tsupport (fun y => f j y + 1)
  · obtain ⟨j,hj⟩ := hh
    exact Or.inr ⟨j,h.germ_at_end hj,hj⟩
  left
  have H := Filter.eventually_all.mpr (fun j =>
    notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (fun y => f j y + 1) from
      fun hx => hh ⟨j,hx⟩))
  filter_upwards [H] with y hy
  change -1 + ∑ j, (f j y + 1) = -1
  rw [Finset.sum_eq_zero (fun j _ => hy j),add_zero]

/-- The simultaneous body sublevel is the intersection of the retained sides of every end. -/
theorem SeparatedBodyEnds.sublevel_eq (h : SeparatedBodyEnds f) :
    {x | jointBodyCut f x ≤ 0} = ⋂ j, {x | f j x ≤ 0} := by
  ext x
  simp only [mem_ofPred_eq,mem_iInter]
  constructor
  · intro hx j
    by_cases hj : x ∈ tsupport (fun y => f j y + 1)
    · exact (h.germ_at_end hj).self_of_nhds ▸ hx
    · have hh := (notMem_tsupport_iff_eventuallyEq.mp hj).self_of_nhds
      change f j x + 1 = 0 at hh
      linarith
  · intro hx
    rcases h.germ x with hc | ⟨j,hj,_⟩
    · rw [hc.self_of_nhds]; norm_num
    · rw [hj.self_of_nhds]; exact hx j

/-- Each original zero boundary carries a unique end label. -/
theorem SeparatedBodyEnds.zero_iff_existsUnique (h : SeparatedBodyEnds f) (x : X) :
    jointBodyCut f x = 0 ↔ ∃! j, f j x = 0 := by
  have mem (j : J) (hj : f j x = 0) : x ∈ tsupport (fun y => f j y + 1) :=
    subset_closure (show x ∈ support (fun y => f j y + 1) from by simp [hj,mem_support])
  constructor
  · intro hx
    rcases h.germ x with hc | ⟨j,hj,hm⟩
    · linarith [hc.self_of_nhds]
    refine ⟨j,hj.self_of_nhds.symm.trans hx,fun k hk => ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (h hn) (mem k hk) hm
  · rintro ⟨j,hj,_⟩
    exact (h.germ_at_end (mem j hj)).self_of_nhds.trans hj

theorem contMDiff_jointBodyCut {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
    (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) :
    ContMDiff I 𝓘(ℝ) ∞ (jointBodyCut f) := by
  exact contMDiff_const.add
    (contMDiff_finsetSum (t := Finset.univ) fun j _ => (hf j).add contMDiff_const)

end DifferentialGeometry.FourManifold
