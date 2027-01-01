import Continuation.SignatureDeRhamComplex.ComplexIso
import Continuation.DeterminantComparison.Tensor.Exterior.Pullback
import TauCeti.Geometry.Manifold.DeRham.Map

/-! Naturality of the form-complex isomorphism along smooth maps. -/
noncomputable section
open CategoryTheory DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

universe u v w

variable {EM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type v} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type v} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type w} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

namespace DifferentialGeometry.DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

theorem pullback_add {k : ℕ} (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (α β : DifferentialForm IN N k) :
    pullback f hf (α + β) = pullback f hf α + pullback f hf β := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem pullback_smul {k : ℕ} (c : ℝ) (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (α : DifferentialForm IN N k) :
    pullback f hf (c • α) = c • pullback f hf α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Pullback of the original sections, as a linear map. -/
def pullbackLinearMap (f : M → N) (hf : ContMDiff IM IN ∞ f) (k : ℕ) :
    DifferentialForm IN N k →ₗ[ℝ] DifferentialForm IM M k where
  toFun := pullback f hf
  map_add' := pullback_add f hf
  map_smul' := fun c α => pullback_smul c f hf α

/-- Pullback on the original de Rham complex, using the exterior-derivative pullback law. -/
def pullbackCochainMap [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (f : M → N) (hf : ContMDiff IM IN ∞ f) :
    deRhamCochainComplex (IM := IN) (M := N) ⟶ deRhamCochainComplex (IM := IM) (M := M) where
  f i := ModuleCat.ofHom (pullbackLinearMap f hf i)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    simp only [deRhamCochainComplex_d]
    exact (exteriorDerivative_pullback f hf η).symm

/-- Pullback on original de Rham cohomology. -/
def pullbackCohomologyMap [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (f : M → N) (hf : ContMDiff IM IN ∞ f) (k : ℕ) :
    deRhamCohomology (IM := IN) (M := N) k ⟶ deRhamCohomology (IM := IM) (M := M) k :=
  HomologicalComplex.homologyMap (pullbackCochainMap f hf) k

end DifferentialGeometry.DifferentialForm

namespace IndexTheory.DeRham

/-- The degreewise section equivalence intertwines the two pullbacks on each tangent tuple. -/
theorem differentialFormEquivSmoothForm_pullback (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (k : ℕ) (α : DifferentialForm IN N k) :
    differentialFormEquivSmoothForm IM M k (pullback f hf α) =
      TauCeti.SmoothForm.mpullback f hf (differentialFormEquivSmoothForm IN N k α) := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (TauCeti.SmoothForm.mpullback_apply f hf
    (differentialFormEquivSmoothForm IN N k α) x v).symm

/-- Pullback of original sections and TauCeti's cochain pullback form a commuting square. -/
theorem deRhamComplexIso_pullback [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (f : M → N) (hf : ContMDiff IM IN ∞ f) :
    pullbackCochainMap f hf ≫ (deRhamComplexIso IM M).hom =
      (deRhamComplexIso IN N).hom ≫ TauCeti.deRhamComplex.map f hf := by
  apply HomologicalComplex.hom_ext
  intro k
  apply (cancel_mono (TauCeti.deRhamComplexXIso IM (M := M) k).hom).mp
  simp only [HomologicalComplex.comp_f, Category.assoc, deRhamComplexIso_hom_f,
    TauCeti.deRhamComplex.map_f]
  rw [← Category.assoc, deRhamComplexIso_hom_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact differentialFormEquivSmoothForm_pullback f hf k α

end IndexTheory.DeRham
