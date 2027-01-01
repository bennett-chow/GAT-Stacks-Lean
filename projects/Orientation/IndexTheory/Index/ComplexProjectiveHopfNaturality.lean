import IndexTheory.Index.ComplexProjectiveAtlas
import IndexTheory.Index.OriginalHopfClassNaturality
import IndexTheory.Index.HopfProjectiveLineCalibration
import Mathlib.Tactic.Linter

/-!
# Naturality of the original Hopf class and the projective-line generator

An injective complex-linear map `T : E → F` induces the actual normalized, weight-one
equivariant map of unit spheres and the projectivized map `ℙ(E) → ℙ(F)`. The constructed
original Hopf class `OriginalHopfClassNaturality.projectiveClass` pulls back to the Hopf
class of `E`, by the proved retained-class pullback identity; no Chern naturality is
assumed. In particular the hyperplane inclusion `CP m → CP (m+1)` pulls the weight-one
class back to the weight-one class.

On the projective line, the calibrated identity `projectiveClass 1 = hyperplaneClass`
and the normalized class equivalence show that the weight-one class generates `H²`;
transported to `CP 1`, it generates `H²(CP 1)`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveHopfNaturality
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink
open OriginalHopfConstructedClass OriginalHopfClassNaturality
open IndexTheory.Index.ComplexProjectiveHomology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance sphereFree : IsCancelSMul Circle (UnitSphere F) :=
  SphereOrbitPrincipalBundle.freeAction
local instance sphereBundle : FiberBundle Circle (Fiber (X := UnitSphere F)) :=
  SphereOrbitPrincipalBundle.fiberBundle
local instance spherePrincipal : Bundle.IsPrincipalBundle (Fiber (X := UnitSphere F)) :=
  SphereOrbitPrincipalBundle.principalBundle
local instance sphereCompact : CompactSpace (QuotientBase (X := UnitSphere F)) :=
  SphereOrbitPrincipalBundle.compactQuotient

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem map_unitSphere_ne_zero (T : E →L[ℂ] F) (hT : Function.Injective T) (x : UnitSphere E) :
    T (x : E) ≠ 0 := fun h =>
  ne_zero_of_mem_unit_sphere x (hT (h.trans (map_zero T).symm))

/-- The normalized weight-one sphere map of an injective linear map. -/
def sphereMap (T : E →L[ℂ] F) (hT : Function.Injective T) : C(UnitSphere E, UnitSphere F) :=
  ⟨fun x => ComplexProjectiveLink.normalize ⟨T x, map_unitSphere_ne_zero T hT x⟩,
    continuous_normalize.comp ((T.continuous.comp continuous_subtype_val).subtype_mk _)⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sphereMap_equivariant (T : E →L[ℂ] F) (hT : Function.Injective T) :
    ∀ (z : Circle) (x : UnitSphere E), sphereMap T hT (z • x) = z • sphereMap T hT x := by
  intro z x
  apply Subtype.ext
  change ((‖T ((z : ℂ) • (x : E))‖ : ℂ)⁻¹) • T ((z : ℂ) • (x : E)) =
    (z : ℂ) • (((‖T (x : E)‖ : ℂ)⁻¹) • T (x : E))
  rw [map_smul, norm_smul, Circle.norm_coe, one_mul, smul_comm]

/-- The projectivization of an injective linear map. -/
def projMap (T : E →L[ℂ] F) (hT : Function.Injective T) :
    C(Projectivization ℂ E, Projectivization ℂ F) :=
  ⟨Projectivization.map (T : E →ₗ[ℂ] F) hT, continuous_map _ _ T.continuous⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem baseMap_sphereMap (T : E →L[ℂ] F) (hT : Function.Injective T) :
    baseMap (sphereMap T hT) (sphereMap_equivariant T hT) =
      (baseMap (ContinuousMap.id (UnitSphere F)) (fun _ _ => rfl)).comp (projMap T hT) := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨x, rfl⟩ := ComplexProjectiveLink.isQuotientMap_projection.surjective q
  have hp : projMap T hT (ComplexProjectiveLink.projection x) =
      ComplexProjectiveLink.projection (sphereMap T hT x) := by
    change Projectivization.mk ℂ (T (x : E)) _ =
      ComplexProjectiveLink.projection (ComplexProjectiveLink.normalize ⟨T x, _⟩)
    rw [ComplexProjectiveLink.projection_normalize]
    rfl
  change HopfRestriction.baseMap (sphereMap T hT) (sphereMap_equivariant T hT)
      (ComplexProjectiveLink.projection x) =
    HopfRestriction.baseMap (ContinuousMap.id (UnitSphere F)) (fun _ _ => rfl)
      (projMap T hT (ComplexProjectiveLink.projection x))
  rw [hp, HopfRestriction.baseMap_projection, HopfRestriction.baseMap_projection]
  rfl

/-- The original Hopf class pulls back to the Hopf class along every injective linear map. -/
theorem projectiveClass_naturality (T : E →L[ℂ] F) (hT : Function.Injective T) (n : ℤ) :
    integralSingularCohomologyMap 2 (projMap T hT) (projectiveClass (E := F) n) =
      projectiveClass (E := E) n := by
  rw [← retained_class_pullback (sphereMap T hT) (sphereMap_equivariant T hT) n,
    baseMap_sphereMap, integralSingularCohomologyMap_comp, LinearMap.comp_apply]
  congr 1
  exact integralClass_eq_pullback (ContinuousMap.id (UnitSphere F)) (fun _ _ => rfl) n

/-- The linear map `v ↦ (0, v)` underlying the hyperplane inclusion. -/
def hyperplaneLinear (m : ℕ) : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 2) → ℂ) :=
  (coordinateEquiv m).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ _ ℂ)

theorem hyperplaneLinear_injective (m : ℕ) : Function.Injective (hyperplaneLinear m) :=
  (coordinateEquiv m).injective.comp (LinearMap.inl_injective)

theorem hyperplaneEmbedding_eq_projMap (m : ℕ) :
    hyperplaneEmbedding m = projMap (hyperplaneLinear m) (hyperplaneLinear_injective m) := by
  apply ContinuousMap.ext
  intro p
  induction p using Projectivization.ind with
  | h v hv => rfl

/-- The hyperplane inclusion pulls the weight-one Hopf class back to the weight-one class. -/
theorem hyperplaneEmbedding_projectiveClass (m : ℕ) :
    integralSingularCohomologyMap 2 (hyperplaneEmbedding m)
      (projectiveClass (E := Fin (m + 2) → ℂ) 1) = projectiveClass (E := Fin (m + 1) → ℂ) 1 := by
  rw [hyperplaneEmbedding_eq_projMap]
  exact projectiveClass_naturality _ _ 1

/-- On the projective line the weight-one Hopf class generates `H²`. -/
theorem projectiveLine_generator :
    Function.Bijective (fun z : ℤ => z • projectiveClass (E := ℂ × ℂ) 1) := by
  rw [HopfProjectiveLineCalibration.projectiveClass_eq_hyperplaneClass]
  have h : (fun z : ℤ => z • HopfProjectiveLineClass.hyperplaneClass) =
      HopfProjectiveLineClass.projectiveLineClassEquiv.symm := by
    funext z
    apply HopfProjectiveLineClass.projectiveLineClassEquiv.injective
    rw [LinearEquiv.apply_symm_apply, map_zsmul,
      HopfProjectiveLineClass.projectiveLineClassEquiv_hyperplaneClass, smul_eq_mul, mul_one]
  rw [h]
  exact HopfProjectiveLineClass.projectiveLineClassEquiv.symm.bijective

/-- Coordinates `(a, b) ↦ (a, b)` identifying `ℂ²` with `ℂ × ℂ`. -/
def lineEquiv : (Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  (Fin.consEquivL ℂ (fun _ : Fin 2 => ℂ)).symm.trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ))

/-- On `CP 1` the weight-one Hopf class generates `H²`. -/
theorem CP1_generator : Function.Bijective (fun z : ℤ => z • projectiveClass (E := Fin 2 → ℂ) 1) := by
  let φ := projMap lineEquiv.toContinuousLinearMap lineEquiv.injective
  let ψ := projMap lineEquiv.symm.toContinuousLinearMap lineEquiv.symm.injective
  have hφψ : φ.comp ψ = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℂ (lineEquiv (lineEquiv.symm v)) _ = Projectivization.mk ℂ v hv
      simp
  have hψφ : ψ.comp φ = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℂ (lineEquiv.symm (lineEquiv v)) _ = Projectivization.mk ℂ v hv
      simp
  let Φ : IntegralH2 (Projectivization ℂ (ℂ × ℂ)) ≃ₗ[ℤ] IntegralH2 (CP 1) :=
    LinearEquiv.ofLinearMap (integralSingularCohomologyMap 2 φ) (integralSingularCohomologyMap 2 ψ)
      (by rw [← integralSingularCohomologyMap_comp, hψφ, integralSingularCohomologyMap_id])
      (by rw [← integralSingularCohomologyMap_comp, hφψ, integralSingularCohomologyMap_id])
  have hΦ : Φ (projectiveClass (E := ℂ × ℂ) 1) = projectiveClass (E := Fin 2 → ℂ) 1 :=
    projectiveClass_naturality _ _ 1
  rw [← hΦ]
  simpa only [Function.comp_def, map_zsmul] using Φ.bijective.comp projectiveLine_generator

end IndexTheory.Index.ComplexProjectiveHopfNaturality
#lint- only unusedArguments simpNF checkType synTaut
