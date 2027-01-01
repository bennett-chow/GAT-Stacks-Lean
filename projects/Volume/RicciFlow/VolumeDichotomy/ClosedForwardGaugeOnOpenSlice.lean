/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph

/-! # Restricting the fixed physical gauge to the common open slice -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Restrict the inverse coordinate gauge to the open forward domain while retaining
its Euclidean parameterization on an actual open neighborhood of the center. -/
theorem closedForward_gauge_in_open_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (D : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) V E ∞)
    {U : Set E} (op : IsOpen U) (toD : U ⊆ D.target) {z₀ : E} (center : z₀ ∈ U)
    (W : Opens V) (inW : D.symm z₀ ∈ W) :
    ∃ (B : Opens E) (j : B → W) (J : E → W), z₀ ∈ B ∧ (B : Set E) ⊆ U ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j ∧ Injective j ∧
      (∀ z : B, J z.val = j z) ∧ (∀ z ∈ B, (J z).val = D.symm z) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ J B := by
  classical
  let B : Opens E := ⟨U ∩ D.symm ⁻¹' (W : Set V),
    (D.contMDiffOn_invFun.continuousOn.mono toD).isOpen_inter_preimage op W.isOpen⟩
  let j (z : B) : W := ⟨D.symm z,z.2.2⟩
  let J (z : E) := if hz : z ∈ B then j ⟨z,hz⟩ else (⟨D.symm z₀,inW⟩ : W)
  have eq (z : B) : J z.val = j z := dite_eq_left z.property
  have localMap : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j := by
    intro z
    apply isLocalDiffeomorphAt_subtypeCodRestrict
    exact (isLocalDiffeomorph_subtype_val B z).comp (K := 𝓘(ℝ, F)) (P := V)
      (D.symm.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (toD z.2.1))
  refine ⟨B,j,J,⟨center,inW⟩,inter_subset_left,localMap,?_,eq,?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact D.toOpenPartialHomeomorph.symm.injOn (toD x.2.1) (toD y.2.1) (congrArg Subtype.val h)
  · exact fun z hz => congrArg Subtype.val (eq ⟨z,hz⟩)
  · intro z hz
    have sm := localMap.contMDiff.contMDiffAt (x := (⟨z,hz⟩ : B))
    have ext : (fun x : B => J x.val) = j := funext eq
    rw [← ext] at sm
    exact (contMDiffAt_subtype_iff.mp sm).contMDiffWithinAt

end RicciFlow.VolumeDichotomy
