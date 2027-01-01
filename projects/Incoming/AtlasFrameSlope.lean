/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the endpoint and curvature forms in two atlases.
-/
import ClassCurvature
import AmbientCoverForm
import AtlasForms

/-! # Pullback of the forms specified by local potentials and frame weights

Use the same patch at corresponding points in the two atlases. The
tangent vectors in the curvature test are allowed to vary after the
frame has been chosen.
-/

noncomputable section
open Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof MMPCheck.Projective
open scoped Manifold ContDiff Topology
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open private bc_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U] [T2Space U]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Two forms given by the same ambient potentials agree under the
change of atlas, including for potentials pulled back from the target. -/
theorem atlas_cover_endpoint (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ} {A : KahlerCover w ι} {q : U → Y}
    {a : Form F U 2} {c : Form F V 2} (hq : Continuous q)
    (ha : ModelsCover A q a) (hc : ModelsCover A (q ∘ b) c) :
    c = pullback b b.contMDiff a :=
  atlas_endpoint b hb (cover_centered hq ha) (cover_centered (hq.comp hb.continuous) hc)
    (fun _ => EventuallyEq.rfl)

/-- Pull back the curvature identity on a single incident frame at each
point. No smoothness is needed away from that frame's patch. -/
theorem atlas_frame_slope (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {X : Scheme.{0}} {κ : Type*} {r : U → (Sℂ ⟶ X)} {W : κ → X.Opens}
    {H : κ → (Sℂ ⟶ X) → ℝ} {ℓ : ℕ} {χ : Form F U 2}
    (hs : ∀ j y, r y (IsLocalRing.closedPoint ℂ) ∈ W j →
      ∀ᶠ z in 𝓝 y, ContMDiffAt II 𝓘(ℝ) ∞ (fun t => Real.log (H j (r t))) z)
    (hχ : FrameSlope r W H ℓ χ) :
    FrameSlope (r ∘ b) W H ℓ (pullback b b.contMDiff χ) := by
  intro x
  obtain ⟨j, hj, h⟩ := hχ (b x)
  refine ⟨j, hj, ?_⟩
  intro u w
  rw [pluri_pair, h]
  exact congrArg ((-2 / (ℓ : ℝ)) * ·)
    (bc_transport b hb x (fun t => Real.log (H j (r (b t)))) _ (hs j (b x) hj)
      EventuallyEq.rfl u w)

end MMPCheck
end
