import IndexTheory.DeRham.SmoothRelativeHomology
import IndexTheory.DeRham.SmoothLocalHomology
import IndexTheory.DeRham.DeRhamHomNatural

/-! Integration into the existing relative smooth cohomology of Ayush's
SmoothRelativeHomology module, with the literal relative-to-absolute map.
No new cochain carrier or coefficient comparison is introduced. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeSmoothIntegration
open IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The literal inclusion into the already existing smooth cochain complex. -/
def relativeInclusion (A : Set M) :
    relCochainComplex I M A ⟶ smoothCochainComplex I M :=
  CochainComplex.ofHom (fun k => ModuleCat.ofHom (relCochains I A k).subtype)
    (fun k => by
      rw [relCochainComplex_d, smoothCochainComplex_d]
      rfl)

/-- The actual inclusion-induced relative-to-absolute map. -/
def relativeToAbsolute (A : Set M) (k : ℕ) :
    relCohomology I M A k →ₗ[ℝ] smoothSingularCohomology I M k :=
  (HomologicalComplex.homologyMap (relativeInclusion A) k).hom

private theorem absoluteCocycleClass_homologyι (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k α.val := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) β.val = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- Forgetting relative support preserves the literal cocycle representative. -/
theorem relativeToAbsolute_cocycleClass (A : Set M) (k : ℕ)
    (α : relCocycles I M A k) :
    relativeToAbsolute A k (relCocycleClass A k α) =
      smoothCocycleClass k ⟨α.val.val, congrArg Subtype.val (mem_relCocycles.mp α.property)⟩ := by
  let L := smoothCochainComplex I M
  let φ := relativeInclusion (I := I) A
  apply (ModuleCat.mono_iff_injective (L.homologyι k)).mp inferInstance
  rw [absoluteCocycleClass_homologyι]
  have h1 := congrArg (fun g => g (relCocycleClass A k α))
    (HomologicalComplex.homologyι_naturality (φ := φ) (i := k))
  have h2 := congrArg (fun g => g α.val)
    (HomologicalComplex.p_opcyclesMap (φ := φ) (i := k))
  exact h1.trans ((congrArg (HomologicalComplex.opcyclesMap φ k)
    (cocomplexCycleClass_homologyι (relCochainComplex I M A) k α)).trans h2)

variable [IsManifold I ∞ M]

/-- Integrating an actual form which vanishes on A gives an actual relative cochain. -/
def integrationCochain (A : Set M) (k : ℕ) (α : DifferentialForm I M k)
    (hA : ∀ x ∈ A, α x = 0) : relCochains I A k :=
  ⟨deRhamCochainMap k α, fun σ hσ => integralSimplex_eq_zero_of_forall α σ (fun x => hA _ (hσ x))⟩

theorem integrationCochain_apply (A : Set M) (k : ℕ) (α : DifferentialForm I M k)
    (hA : ∀ x ∈ A, α x = 0) (σ : SmoothSimplex I M k) :
    (integrationCochain A k α hA).val σ = integralSimplex α σ := rfl

variable [BoundarylessManifold I M]

/-- Closedness gives a relative cocycle by the existing actual simplex Stokes theorem. -/
theorem integrationCochain_closed (A : Set M) (k : ℕ) (α : DifferentialForm I M k)
    (hA : ∀ x ∈ A, α x = 0) (hα : DifferentialForm.exteriorDerivative α = 0) :
    relCoboundary A k (integrationCochain A k α hA) = 0 := by
  apply Subtype.ext
  change smoothCoboundary k (deRhamCochainMap k α) = 0
  rw [← deRhamCochainMap_exteriorDerivative, hα, map_zero]

/-- If a primitive itself vanishes on A, its derivative integrates to a relative coboundary. -/
theorem integrationCochain_exterior (A : Set M) (k : ℕ) (β : DifferentialForm I M k)
    (hβ : ∀ x ∈ A, β x = 0)
    (hdβ : ∀ x ∈ A, DifferentialForm.exteriorDerivative β x = 0) :
    integrationCochain A (k + 1) (DifferentialForm.exteriorDerivative β) hdβ =
      relCoboundary A k (integrationCochain A k β hβ) := by
  apply Subtype.ext
  exact deRhamCochainMap_exteriorDerivative k β

/-- The relative class obtained by integrating the actual closed, supported form. -/
def integrationClass (A : Set M) (k : ℕ) (α : DifferentialForm I M k)
    (hA : ∀ x ∈ A, α x = 0) (hα : DifferentialForm.exteriorDerivative α = 0) :
    relCohomology I M A k :=
  relCocycleClass A k ⟨integrationCochain A k α hA,
    mem_relCocycles.mpr (integrationCochain_closed A k α hA hα)⟩

/-- Forgetting relative support gives precisely the existing de Rham integration image. -/
theorem relativeToAbsolute_integrationClass (A : Set M) (k : ℕ)
    (α : DifferentialForm I M k) (hA : ∀ x ∈ A, α x = 0)
    (hα : DifferentialForm.exteriorDerivative α = 0) :
    relativeToAbsolute A k (integrationClass A k α hA hα) =
      deRhamHom k (DifferentialForm.closedFormToDeRham k ⟨α,hα⟩) := by
  rw [integrationClass, relativeToAbsolute_cocycleClass, deRhamHom_mk k α hα]
  rfl

/-- Supported primitives give zero in the actual relative cohomology group. -/
theorem integrationClass_exterior_eq_zero (A : Set M) (k : ℕ)
    (β : DifferentialForm I M k) (hβ : ∀ x ∈ A, β x = 0)
    (hdβ : ∀ x ∈ A, DifferentialForm.exteriorDerivative β x = 0) :
    integrationClass A (k + 1) (DifferentialForm.exteriorDerivative β) hdβ
      (DifferentialForm.exteriorDerivative_sq β) = 0 := by
  rw [integrationClass]
  apply (relCocycleClass_eq_zero_iff_succ A k _).mpr
  refine ⟨integrationCochain A k β hβ, ?_⟩
  change relCoboundary A k (integrationCochain A k β hβ) =
    integrationCochain A (k + 1) (DifferentialForm.exteriorDerivative β) hdβ
  rw [integrationCochain_exterior]

end IndexTheory.SpinCIndex.RelativeSmoothIntegration
