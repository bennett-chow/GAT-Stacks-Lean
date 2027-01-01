import IndexTheory.Index.RetainedHalfspaceModel
import DifferentialGeometry.Geometry.Boundary.Model.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedSmoothBoundaryModel
open Set Function Topology
open scoped Manifold ContDiff
open FixedBoundaryModel RetainedHalfspaceModel
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The inclusion keeps the actual tangential coordinate and sets only the
literal final radius to zero. No product norm or coordinate is replaced. -/
def inclusion (x : X) : Halfspace X := ⟨(x,0),le_rfl⟩

theorem inclusion_range : range ((model X) ∘ inclusion X) = {y : X × ℝ | y.2=0} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨y.1,Prod.ext rfl h.symm⟩

theorem frontier_haar_zero [FiniteDimensional ℝ X] :
    letI : MeasurableSpace (X × ℝ) := borel _
    haveI : BorelSpace (X × ℝ) := ⟨rfl⟩
    ((Module.finBasis ℝ (X × ℝ)).addHaar : MeasureTheory.Measure (X × ℝ))
      (frontier (range (model X)))=0 := by
  let : MeasurableSpace (X × ℝ) := borel _
  have : BorelSpace (X × ℝ) := ⟨rfl⟩
  rw [frontier_model_range]
  change ((Module.finBasis ℝ (X × ℝ)).addHaar : MeasureTheory.Measure (X × ℝ))
    ((ContinuousLinearMap.snd ℝ X ℝ).toLinearMap.ker : Set (X × ℝ))=0
  apply MeasureTheory.Measure.addHaar_submodule
  intro htop
  have hm : ((0:X),(1:ℝ)) ∈ (ContinuousLinearMap.snd ℝ X ℝ).toLinearMap.ker := by
    rw [htop]
    exact Submodule.mem_top
  exact one_ne_zero (show (1:ℝ)=0 from hm)

/-- The original max-norm halfspace has the full PC/GC smooth-boundary
structure: actual boundary inclusion and projection, inward vector,
transversality, Haar-null frontier and exact codimension one. -/
instance smoothBoundary [FiniteDimensional ℝ X] :
    HasSmoothBoundary (X × ℝ) (Halfspace X) (model X) where
  boundaryE := X
  boundaryENormedGroup := inferInstance
  boundaryENormedSpace := inferInstance
  boundaryEInnerProductSpace := inferInstance
  boundaryEFiniteDimensional := inferInstance
  boundaryH := X
  boundaryHTopologicalSpace := inferInstance
  boundaryI := 𝓘(ℝ,X)
  boundaryIBoundaryless := inferInstance
  inclH := inclusion X
  inclH_continuous := (continuous_id.prodMk continuous_const).subtype_mk _
  inclH_injective := fun _ _ h => congrArg (fun y : Halfspace X => y.val.1) h
  inclH_isInducing := by
    apply Topology.IsInducing.of_comp
      ((continuous_id.prodMk continuous_const).subtype_mk _) continuous_subtype_val
    exact isInducing_prodMkLeft (0:ℝ)
  inclH_isClosed_image := by
    rw [inclusion_range]
    exact isClosed_eq continuous_snd continuous_const
  projE := Prod.fst
  projE_continuous := continuous_fst
  projE_contDiff := contDiff_fst
  I_inclH_boundaryI_symm_contDiff := by
    change ContDiff ℝ ∞ (fun x : X => (x,(0:ℝ)))
    exact contDiff_id.prodMk contDiff_const
  range_I_inclH := (inclusion_range X).trans frontier_model_range.symm
  proj_inclH_compat := fun _ => rfl
  inwardCoordE := ((0:X),(1:ℝ))
  inwardCoordE_enters := by
    intro y hy
    rw [frontier_model_range] at hy
    change y.2=0 at hy
    refine ⟨1,zero_lt_one,?_⟩
    intro t ht
    rw [interior_model_range]
    change 0<y.2+t*1
    simpa only [hy,zero_add,mul_one] using ht.1
  inwardCoordE_transverse := by
    intro y
    change ((0:X),(1:ℝ)) ∉ range
      (fderiv ℝ (ContinuousLinearMap.inl ℝ X ℝ : X → X × ℝ) y)
    rw [(ContinuousLinearMap.inl ℝ X ℝ).fderiv]
    rintro ⟨x,hx⟩
    exact zero_ne_one (congrArg Prod.snd hx)
  range_frontier_basis_addHaar_zero := by
    intro _
    exact frontier_haar_zero X
  finrank_boundaryE_succ := by
    intro _
    simp

end IndexTheory.Index.RetainedSmoothBoundaryModel
#lint- only unusedArguments simpNF synTaut
