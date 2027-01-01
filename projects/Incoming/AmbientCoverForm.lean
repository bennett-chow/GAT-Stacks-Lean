/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming reference forms.
-/
import AmbientChange
import AmbientFormUnique
import AmbientCover

/-! # The form given by all patches of an ambient cover

Only the source of q needs to be a complex manifold. In the application
q is either the inclusion of the regular locus or its composite with the
given projective morphism.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- The actual potential in each patch gives the prescribed closed
real (1,1)-form in both real tangent slots. -/
def ModelsCover (A : KahlerCover w ι) (q : V → Y) (B : Form F V 2) : Prop :=
  IsClosedReal11 B ∧ ∀ j x, q x ∈ A.domain j →
    ContMDiffAt II 𝓘(ℝ) ∞ (A.potential j ∘ q) x ∧
    ∀ u v : TangentSpace II x, B x ![u, v] = localDdc (A.potential j ∘ q) x u v

/-- Any model on all patches gives the centered form. -/
theorem cover_centered {A : KahlerCover w ι} {q : V → Y} (hc : Continuous q)
    {B : Form F V 2} (hB : ModelsCover A q B) :
    nativeDiscPointModel (fun x => A.atCenter (q x) ∘ q) B := by
  refine ⟨hB.1, fun x => ⟨?_, (hB.2 _ _ (A.covers (q x)).choose_spec).2⟩⟩
  filter_upwards [hc.continuousAt.eventually
    ((A.isOpen _).eventually_mem (A.covers (q x)).choose_spec)] with y hy
  exact (hB.2 _ y hy).1

/-- Pull back the holomorphic overlap germ to the source. This compares
all the supplied local potentials with the single one used at each center. -/
theorem cover_form (A : KahlerCover w ι) (q : V → Y) (hc : Continuous q)
    (hh : ∀ x g, ProjectiveGerm w (q x) g → ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) x)
    {B : Form F V 2} (hB : nativeDiscPointModel (fun x => A.atCenter (q x) ∘ q) B) :
    ModelsCover A q B := by
  refine ⟨hB.1, ?_⟩
  intro i x hx
  obtain ⟨g, hg, he⟩ := A.overlap i _ (q x) hx (A.covers (q x)).choose_spec
  have h := ambient_change_ddc (K := A.potential i ∘ q)
    (H := A.atCenter (q x) ∘ q) (g := g ∘ q)
    (hB.2 x).1.self_of_nhds (hh x g hg) (hc.continuousAt.eventually he)
  exact ⟨h.1, fun u v => ((hB.2 x).2 u v).trans (h.2 u v).symm⟩

/-- No choice of covering patch or of a local extension can change the
resulting form on this manifold. -/
theorem cover_form_unique {A : KahlerCover w ι} {q : V → Y} (hc : Continuous q)
    {B C : Form F V 2} (hB : ModelsCover A q B) (hC : ModelsCover A q C) :
    B = C :=
  ambient_model_unique (cover_centered hc hB) (cover_centered hc hC)

end MMPCheck.Projective
end
