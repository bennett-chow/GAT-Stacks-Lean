/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Smooth coordinate inverses lifted into an actual open spatial patch -/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- Extend the prescribed coordinate inverse arbitrarily outside its open
domain while retaining its exact values and smoothness inside the same
physical open patch. No global coordinate extension is assumed. -/
theorem exists_smooth_coordinate_lift_to_open
    {f : V → M} {O : Set V} (openO : IsOpen O)
    (smooth : ContMDiffOn 𝓘(ℝ, V) I ∞ f O)
    (U : TopologicalSpace.Opens M) (base : U) (maps : MapsTo f O U) :
    ∃ F : V → U, ContMDiffOn 𝓘(ℝ, V) I ∞ F O ∧
      ∀ x ∈ O, (F x : M) = f x := by
  classical
  let F : V → U := fun x => if hx : x ∈ O then ⟨f x,maps hx⟩ else base
  have agree (x : V) (hx : x ∈ O) : (F x : M) = f x := by
    simp only [F,dite_eq_left hx]
  refine ⟨F,?_,agree⟩
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff U F x).mp
  apply (smooth.contMDiffAt (openO.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [openO.mem_nhds hx] with y hy
  exact agree y hy
end RicciFlow.VolumeDichotomy
