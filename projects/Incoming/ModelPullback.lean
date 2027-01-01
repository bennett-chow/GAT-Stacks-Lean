/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the endpoint forms in the prescribed atlas.
-/
import AtlasChartSlope
import AmbientCoverForm

/-! # Pullback of the form of an ambient cover

The same potential gives the form in both atlases on the whole inverse
image of each patch. The space carrying the cover may be singular.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open private bc_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V Z : Type*} [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace F V] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ Z] [T2Space V]
    {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ}

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- A holomorphic change of atlas pulls back the closed real (1,1)-form
and its local potential identity on every incident patch. -/
theorem models_cover_pullback (b : Z ≃ₘ⟮II, II⟯ V) (hb : ContMDiff IC IC ∞ b)
    {A : KahlerCover w ι} {q : V → Y} (hq : Continuous q)
    {P : Form F V 2} (hP : ModelsCover A q P) :
    ModelsCover A (q ∘ b) (pullback b b.contMDiff P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← exteriorDerivative_pullback, hP.1.1]
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · intro x u v
    have hJ := canonicalRealTangentJ_mfderiv (hb.mdifferentiable (by simp) x)
    rw [pluri_pair, pluri_pair, hJ u, hJ v]
    exact hP.1.2 (b x) _ _
  intro j x hx
  obtain ⟨hs, he⟩ := hP.2 j (b x) hx
  refine ⟨hs.comp x (b.contMDiff x), ?_⟩
  intro u v
  have hnear : ∀ᶠ y in 𝓝 (b x), ContMDiffAt II 𝓘(ℝ) ∞ (A.potential j ∘ q) y := by
    filter_upwards [hq.continuousAt.eventually ((A.isOpen j).eventually_mem
      (show q (b x) ∈ A.domain j from hx))] with y hy
    exact (hP.2 j y hy).1
  rw [pluri_pair, he]
  exact bc_transport b hb x (A.potential j ∘ (q ∘ b)) (A.potential j ∘ q)
    hnear EventuallyEq.rfl u v

end MMPCheck.Projective
end
