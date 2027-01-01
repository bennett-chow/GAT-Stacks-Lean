import Continuation.SignatureDeRhamUnion.QuasiIso
import Continuation.SignatureSmoothNaturality.Composition
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The original integration bijectivity property is invariant under diffeomorphism. -/
noncomputable section
open Manifold DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E F H G M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [BoundarylessManifold J N]

private theorem form_pullback_roundtrip (e : M ≃ₘ⟮I, J⟯ N) (k : ℕ)
    (x : deRhamCohomology (IM := I) (M := M) k) :
    pullbackCohomologyMap e e.contMDiff k (pullbackCohomologyMap e.symm e.symm.contMDiff k x) =
      x := by
  apply (deRhamCohomologyEquivSmoothForm I M k).injective
  rw [deRhamCohomologyEquivSmoothForm_pullback, deRhamCohomologyEquivSmoothForm_pullback]
  have hid : TauCeti.deRhamCohomology.map (e.symm ∘ e) (e.symm.contMDiff.comp e.contMDiff) k =
      TauCeti.deRhamCohomology.map (I := I) (I' := I) (id : M → M) contMDiff_id k := by
    congr 1
    exact funext e.symm_apply_apply
  have hcomp := TauCeti.deRhamCohomology.map_comp e e.symm e.contMDiff e.symm.contMDiff k
  exact LinearMap.congr_fun (hcomp.symm.trans (hid.trans (TauCeti.deRhamCohomology.map_id k)))
    (deRhamCohomologyEquivSmoothForm I M k x)

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ N] [BoundarylessManifold J N] in
private theorem cochain_pullback_roundtrip (e : M ≃ₘ⟮I, J⟯ N) (k : ℕ)
    (x : smoothSingularCohomology I M k) :
    homCohomologyMap e e.contMDiff k (homCohomologyMap e.symm e.symm.contMDiff k x) = x := by
  rw [homCohomologyMap_comp]
  have hid : homCohomologyMap (e.symm ∘ e) (e.symm.contMDiff.comp e.contMDiff) k =
      homCohomologyMap (I := I) (J := I) (id : M → M) contMDiff_id k := by
    congr 1
    exact funext e.symm_apply_apply
  exact (LinearMap.congr_fun hid x).trans (homCohomologyMap_id k x)

/-- Pullback along a diffeomorphism transports bijectivity of actual simplex integration. -/
theorem IsDeRhamIso.of_diffeomorph (e : M ≃ₘ⟮I, J⟯ N) (h : IsDeRhamIso I M) :
    IsDeRhamIso J N := by
  intro k
  have hd : Function.Bijective (pullbackCohomologyMap e e.contMDiff k : _ → _) :=
    ⟨Function.LeftInverse.injective (form_pullback_roundtrip e.symm k),
      Function.RightInverse.surjective (form_pullback_roundtrip e k)⟩
  have hs : Function.Bijective (homCohomologyMap e e.contMDiff k) :=
    ⟨Function.LeftInverse.injective (cochain_pullback_roundtrip e.symm k),
      Function.RightInverse.surjective (cochain_pullback_roundtrip e k)⟩
  have hcomm : (deRhamHom (I := I) (M := M) k) ∘ (pullbackCohomologyMap e e.contMDiff k) =
      (homCohomologyMap e e.contMDiff k) ∘ (deRhamHom (I := J) (M := N) k) :=
    funext (deRhamHom_naturality e e.contMDiff k)
  refine (hs.of_comp_iff' _).mp ?_
  rw [← hcomm]
  exact (h k).comp hd

end IndexTheory.DeRham
