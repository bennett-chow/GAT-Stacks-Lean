import IndexTheory.Index.OriginalHopfConstructedClass
import IndexTheory.Index.HopfProjectiveLineClass
import Mathlib.Tactic.Linter

/-! Identify the native sphere principal atlas with the original Hopf
phase sections. Atlas membership is proved from the constructed atlas. -/

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeSphereHopfCharts

open Set Topology Bundle OrbitPrincipalFiber
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

local instance sphereFree : IsCancelSMul Circle (UnitSphere E) :=
  SphereOrbitPrincipalBundle.freeAction
local instance sphereBundle : FiberBundle Circle (Fiber (X := UnitSphere E)) :=
  SphereOrbitPrincipalBundle.fiberBundle
local instance spherePrincipal : Bundle.IsPrincipalBundle (Fiber (X := UnitSphere E)) :=
  SphereOrbitPrincipalBundle.principalBundle

def nativeChart (ℓ : E →L[ℂ] ℂ) :
    Bundle.Trivialization Circle (π Circle (Fiber (X := UnitSphere E))) :=
  OrbitPrincipalFiber.bundleTrivialization
    (CircleCoordinatePrincipal.trivialization SphereOrbitPrincipalBundle.coordinate
      SphereOrbitPrincipalBundle.coordinate_equivariant ℓ)

instance nativeChart_memAtlas (ℓ : E →L[ℂ] ℂ) :
    MemTrivializationAtlas (nativeChart ℓ) where
  out := ⟨ℓ, rfl⟩

def baseMap : C(Projectivization ℂ E, QuotientBase (X := UnitSphere E)) :=
  OriginalHopfConstructedClass.baseMap (ContinuousMap.id (UnitSphere E)) (fun _ _ => rfl)

theorem baseMap_projection (x : UnitSphere E) :
    baseMap (ComplexProjectiveLink.projection x) = projection x :=
  HopfRestriction.baseMap_projection (ContinuousMap.id (UnitSphere E)) (fun _ _ => rfl) x

theorem mem_nativeChart (ℓ : E →L[ℂ] ℂ) (p : Projectivization ℂ E) :
    baseMap p ∈ (nativeChart ℓ).baseSet ↔ p ∈ ComplexHopfAtlas.chartDomain ℓ := by
  obtain ⟨x, rfl⟩ := ComplexProjectiveLink.isQuotientMap_projection.surjective p
  rw [baseMap_projection]
  change projection x ∈ CircleCoordinatePrincipal.chartDomain
    SphereOrbitPrincipalBundle.coordinate ℓ ↔ _
  rw [CircleCoordinatePrincipal.projection_mem_chartDomain
    SphereOrbitPrincipalBundle.coordinate SphereOrbitPrincipalBundle.coordinate_equivariant]
  exact (ComplexHopfAtlas.projection_mem_chartDomain ℓ x).symm

theorem nativeLocalSection_eq (ℓ : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ ComplexHopfAtlas.chartDomain ℓ) :
    CircleCoordinatePrincipal.localSection SphereOrbitPrincipalBundle.coordinate ℓ
      (baseMap p) = ComplexHopfAtlas.localSection ℓ p := by
  obtain ⟨x, rfl⟩ := ComplexProjectiveLink.isQuotientMap_projection.surjective p
  have hn := (ComplexHopfAtlas.projection_mem_chartDomain ℓ x).mp hp
  rw [baseMap_projection, CircleCoordinatePrincipal.localSection_projection
    SphereOrbitPrincipalBundle.coordinate SphereOrbitPrincipalBundle.coordinate_equivariant
      ℓ x hn, ComplexHopfAtlas.localSection_projection ℓ x hn]
  rfl

theorem principalSection_native (ℓ : E →L[ℂ] ℂ) (q : QuotientBase (X := UnitSphere E))
    (hq : q ∈ (nativeChart ℓ).baseSet) :
    ((nativeChart ℓ).principalSection q).val =
      CircleCoordinatePrincipal.localSection SphereOrbitPrincipalBundle.coordinate ℓ q := by
  have h := congrArg OrbitPrincipalFiber.totalHomeomorph
    ((nativeChart ℓ).mk_symm hq (1 : Circle))
  change ((nativeChart ℓ).principalSection q).val =
    (1 : Circle) • CircleCoordinatePrincipal.localSection
      SphereOrbitPrincipalBundle.coordinate ℓ q at h
  simpa only [one_smul] using h

theorem principalSection_hopf (ℓ : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ ComplexHopfAtlas.chartDomain ℓ) :
    ((nativeChart ℓ).principalSection (baseMap p)).val =
      ComplexHopfAtlas.localSection ℓ p := by
  rw [principalSection_native ℓ (baseMap p) ((mem_nativeChart ℓ p).mpr hp),
    nativeLocalSection_eq ℓ p hp]

end IndexTheory.Index.NativeSphereHopfCharts

#lint- only unusedArguments simpNF checkType synTaut
