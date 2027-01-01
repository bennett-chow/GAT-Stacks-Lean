import Continuation.DiracSecondCoordinate.Donor.SecondCoordinate

/-! Literal third coordinate derivative producers over the unchanged chart coordinates.
Fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The ordered second cutoff derivative is still globally smooth on the exact Euclidean model. -/
theorem secondDerivativeCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w : EuStd) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) z v) y w) :=
  ((HermitianSectionH2.derivativeCoordinates_contDiff I a b hρ hρa hρb s v).contDiff_fderiv_apply
    (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- Ordered third coordinate derivatives are genuine L2 functions. -/
theorem thirdDerivativeCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w t : EuStd) :
    MemLp (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) x v) z w) y t) 2 volume :=
  (((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).continuous_fderiv
    (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((((chartCoordinates_hasCompactSupport I a b hρa s).fderiv_apply ℝ v).fderiv_apply
        ℝ w).fderiv_apply ℝ t)

/-- Ordered third cutoff differentiation is complex linear in the original section. -/
def thirdDerivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ
    (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w s) y t
  map_add' s r := by
    ext y
    change fderiv ℝ
      (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w (s+r)) y t = _
    have hs : DifferentiableAt ℝ
        (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w s) y :=
      ((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).differentiable
        (by simp)).differentiableAt
    have hr : DifferentiableAt ℝ
        (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w r) y :=
      ((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb r v w).differentiable
        (by simp)).differentiableAt
    rw [(HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_add,
      fderiv_add hs hr]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ
      (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w (z • s)) y t = _
    have hs : DifferentiableAt ℝ
        (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w s) y :=
      ((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).differentiable
        (by simp)).differentiableAt
    rw [(HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_smul,
      fderiv_const_smul hs z]
    rfl

/-- Actual ordered third derivatives, as L2 classes for Euclidean volume. -/
def thirdDerivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).toLp
    (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) x v) z w) y t)
  map_add' s r := by
    apply Lp.ext
    filter_upwards [(thirdDerivativeCoordinates_memLp I a b hρ hρa hρb (s+r) v w t).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t).coeFn_toLp,
      Lp.coeFn_add ((thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).toLp _)
        ((thirdDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t).map_add s r) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(thirdDerivativeCoordinates_memLp I a b hρ hρa hρb (z • s) v w t).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).coeFn_toLp,
      Lp.coeFn_smul z ((thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t).map_smul z s) y

end IndexTheory.Index.HermitianSectionH3
