/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import ModelPullback

/-! # The endpoint form in the supplied regular atlas -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open Filter FCapacityReferenceVolumeRicciProof
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open private bc_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

/-- The endpoint in the new atlas has the same potential at each
identified center. Its pullback to the original atlas is exactly
the given form, including the normalization of the complex Hessian. -/
theorem atlas_endpoint_form [T2Space V] (b : V ≃ₘ⟮II, II⟯ U)
    (hi : ContMDiff IC IC ∞ b.symm)
    {H : V → V → ℝ} {A : Form E V 2} (ha : nativeDiscPointModel H A) :
    let P := pullback b.symm b.symm.contMDiff A
    nativeDiscPointModel (fun x => H (b.symm x) ∘ b.symm) P ∧
      A = pullback b b.contMDiff P := by
  intro P
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold P
    rw [← exteriorDerivative_pullback, ha.1.1]
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · intro x u v
    have hJ := canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) x)
    unfold P
    rw [pluri_pair, pluri_pair, hJ u, hJ v]
    exact ha.1.2 (b.symm x) _ _
  · intro x
    obtain ⟨hs, he⟩ := ha.2 (b.symm x)
    refine ⟨?_, ?_⟩
    · filter_upwards [b.symm.continuous.continuousAt.eventually hs] with y hy
      exact hy.comp y (b.symm.contMDiff y)
    intro u v
    unfold P
    rw [pluri_pair, he]
    exact bc_transport b.symm hi x _ _ hs EventuallyEq.rfl u v
  · unfold P
    simp only [← pullback_comp, show (b.symm : U → V) ∘ b = id from funext b.symm_apply_apply,
      pullback_id]

end MMPCheck
end
