/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SphericalCollarSides

/-!
# Escape of the parameters of concentration balls containing distant points

The center of an H-ball need not vary continuously. Local overlap still bounds its
movement on neighborhoods, and compact parameter ranges therefore sweep out bounded
sets even when the observation balls have a different continuous radius. In particular,
sampled collars containing points at spatial infinity leave every compact scale range.
-/

open Set Filter Metric Bornology
open scoped Topology
namespace BryantBlueprint.SphericalEnd
variable {T X : Type*} [TopologicalSpace T] [MetricSpace X]

/-- The observation balls over a compact parameter set have bounded union.
Overlap is required only for the concentration balls of radius `r`. -/
theorem isBounded_biUnion_of_center_overlap (z : T → X) (r R : T → ℝ) (hr : Continuous r)
    (hR : Continuous R) (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty)
    {K : Set T} (hK : IsCompact K) : IsBounded (⋃ j ∈ K, ball (z j) (R j)) := by
  apply hK.induction_on (p := fun K => IsBounded (⋃ j ∈ K, ball (z j) (R j)))
  · simp
  · intro A B hAB hB
    exact hB.subset (iUnion₂_mono' fun j hj => ⟨j,hAB hj,Subset.rfl⟩)
  · intro A B hA hB
    simpa only [biUnion_union] using hA.union hB
  · intro i _
    let B := R i + 2 * r i + 2
    let U := {j | ball (z j) (R j) ⊆ ball (z i) B}
    have hU : U ∈ 𝓝 i := by
      filter_upwards [ho i,hr.continuousAt.eventually_lt_const (lt_add_one (r i)),
        hR.continuousAt.eventually_lt_const (lt_add_one (R i))] with j hj h₁ h₂ x hx
      obtain ⟨y,hy,hy'⟩ := hj
      have h₃ := dist_triangle (z j) y (z i)
      rw [dist_comm (z j) y] at h₃
      have h₄ := dist_triangle x (z j) (z i)
      change dist y (z i) < r i at hy
      change dist y (z j) < r j at hy'
      change dist x (z j) < R j at hx
      change dist x (z i) < R i + 2*r i + 2
      linarith
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,
      isBounded_ball.subset (iUnion₂_subset fun j hj => hj)⟩

/-- Any choice of collar parameters for escaping points must leave each compact parameter
set. This supplies the scale regime in the canonical neighborhood argument. -/
theorem tendsto_parameters_of_escaping_center_balls [ProperSpace X] {ι : Type*} {L : Filter ι}
    (z : T → X) (r R : T → ℝ) (hr : Continuous r) (hR : Continuous R)
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty)
    {x : ι → X} (hx : Tendsto x L (cocompact X)) {j : ι → T}
    (hm : ∀ᶠ i in L, x i ∈ ball (z (j i)) (R (j i))) :
    Tendsto j L (cocompact T) := by
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  let S := ⋃ j ∈ K, ball (z j) (R j)
  have hs : IsCompact (closure S) := (isBounded_biUnion_of_center_overlap z r R hr hR ho hK
    ).isCompact_closure
  filter_upwards [hx.eventually hs.compl_mem_cocompact,hm] with i hi hmem
  exact fun hj => hi (subset_closure (mem_iUnion₂.mpr ⟨j i,hj,hmem⟩))

end BryantBlueprint.SphericalEnd
