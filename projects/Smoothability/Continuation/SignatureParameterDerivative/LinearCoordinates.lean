import Continuation.SignatureOrientationDerivative.Transition

/-!
# Naturality of the normalized original local map under linear coordinates

Postcomposing an actual local chart with a continuous linear equivalence
commutes with its local homology map and translation to zero. All maps
are the original relative singular homology maps.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set ContinuousMap
open DifferentialGeometry.Topology
open scoped Topology
namespace IndexTheory.SpinCIndex.LocalHomologyLinearCoordinates
open LocalHomologyTransition
universe u

theorem normalizedLocalHomologyIso_linear_postcompose
    {E F X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [T1Space X]
    (n : ℕ) (e : OpenPartialHomeomorph X E) (A : E ≃L[ℝ] F)
    (x : X) (hx : x ∈ e.source) :
    (normalizedLocalHomologyIso n (e.trans A.toHomeomorph.toOpenPartialHomeomorph) x
      ⟨hx, Set.mem_univ _⟩).hom.hom =
      (integralRelativeHomologyMap n (ContinuousMap.ofClass A)
        (show MapsTo A ({0}ᶜ : Set E) ({0}ᶜ : Set F) from
          fun _ hz h => hz (A.injective (h.trans A.map_zero.symm)))).comp
        (normalizedLocalHomologyIso n e x hx).hom.hom := by
  let f := e.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hxf : x ∈ f.source := ⟨hx, Set.mem_univ _⟩
  let J := integralLocalHomologyNeighborhoodIso n x e.source e.open_source hx
  let fe : C(e.source, E) := ⟨fun z => e z, e.continuousOn.domRestrict⟩
  have he : MapsTo fe ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) ({e x}ᶜ : Set E) :=
    fun z hz h => hz (Subtype.ext (e.injOn z.property hx h))
  have hsub : e.source ⊆ f.source := fun _ hz => ⟨hz, Set.mem_univ _⟩
  let ff : C(e.source, F) := ⟨fun z => f z, (f.continuousOn.mono hsub).domRestrict⟩
  have hf : MapsTo ff ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) ({f x}ᶜ : Set F) :=
    fun z hz h => hz (Subtype.ext (f.injOn (hsub z.property) hxf h))
  let te := ContinuousMap.ofClass (Homeomorph.subRight (e x))
  let tf := ContinuousMap.ofClass (Homeomorph.subRight (f x))
  have hte : MapsTo te ({e x}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have htf : MapsTo tf ({f x}ᶜ : Set F) ({0}ᶜ : Set F) := fun _ hz => sub_ne_zero.mpr hz
  have hA : MapsTo A ({0}ᶜ : Set E) ({0}ᶜ : Set F) :=
    fun _ hz h => hz (A.injective (h.trans A.map_zero.symm))
  have hIe : (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom.comp J.hom.hom =
      integralRelativeHomologyMap n fe he :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e x e.source
      e.open_source hx Subset.rfl
  have hIf : (integralLocalHomologyOpenPartialHomeomorphIso n f x hxf).hom.hom.comp J.hom.hom =
      integralRelativeHomologyMap n ff hf :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n f x e.source
      e.open_source hx hsub
  let L := (normalizedLocalHomologyIso n f x hxf).hom.hom
  let R := (integralRelativeHomologyMap n (ContinuousMap.ofClass A) hA).comp
    (normalizedLocalHomologyIso n e x hx).hom.hom
  have hmaps : tf.comp ff = (ContinuousMap.ofClass A).comp (te.comp fe) := by
    ext z
    change A (e z) - A (e x) = A (e z - e x)
    exact (A.map_sub _ _).symm
  have hcomp : L.comp J.hom.hom = R.comp J.hom.hom := by
    change ((integralRelativeHomologyMap n tf htf).comp
      (integralLocalHomologyOpenPartialHomeomorphIso n f x hxf).hom.hom).comp J.hom.hom =
      ((integralRelativeHomologyMap n (ContinuousMap.ofClass A) hA).comp
        ((integralRelativeHomologyMap n te hte).comp
          (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom)).comp J.hom.hom
    rw [LinearMap.comp_assoc, hIf, LinearMap.comp_assoc, LinearMap.comp_assoc, hIe]
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp,
      ← integralRelativeHomologyMap_comp]
    simp only [hmaps]
  change L = R
  apply LinearMap.ext
  intro z
  have hz : J.hom.hom (J.inv.hom z) = z := congrArg (fun f => f.hom z) J.inv_hom_id
  have h := LinearMap.congr_fun hcomp (J.inv.hom z)
  change L (J.hom.hom (J.inv.hom z)) = R (J.hom.hom (J.inv.hom z)) at h
  rw [hz] at h
  exact h

end IndexTheory.SpinCIndex.LocalHomologyLinearCoordinates
