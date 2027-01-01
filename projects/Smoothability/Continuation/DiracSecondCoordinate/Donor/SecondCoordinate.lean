import Continuation.SpinCCompatibility.Donor.HermitianSectionH1

/-! Selected literal chart-derivative producers; no higher Sobolev carrier assumed. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH2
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

/-- The first cutoff derivative is still globally smooth on the exact Euclidean model. -/
theorem derivativeCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v) :=
  ((chartCoordinates_contDiff I a b hρ hρa hρb s).contDiff_fderiv_apply (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

/-- Ordered second coordinate derivatives are genuine L2 functions. -/
theorem secondDerivativeCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w : EuStd) :
    MemLp (fun y => fderiv ℝ (fun z =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) z v) y w) 2 volume :=
  (((derivativeCoordinates_contDiff I a b hρ hρa hρb s v).continuous_fderiv
    (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (((chartCoordinates_hasCompactSupport I a b hρa s).fderiv_apply ℝ v).fderiv_apply ℝ w)

/-- Ordered second cutoff differentiation is complex linear in the original section. -/
def secondDerivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ
    (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v s) y w
  map_add' s t := by
    ext y
    change fderiv ℝ
      (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v (s+t)) y w = _
    have hs : DifferentiableAt ℝ
        (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v s) y :=
      ((derivativeCoordinates_contDiff I a b hρ hρa hρb s v).differentiable
        (by simp)).differentiableAt
    have ht : DifferentiableAt ℝ
        (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v t) y :=
      ((derivativeCoordinates_contDiff I a b hρ hρa hρb t v).differentiable
        (by simp)).differentiableAt
    rw [(HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v).map_add,
      fderiv_add hs ht]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ
      (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v (z • s)) y w = _
    have hs : DifferentiableAt ℝ
        (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v s) y :=
      ((derivativeCoordinates_contDiff I a b hρ hρa hρb s v).differentiable
        (by simp)).differentiableAt
    rw [(HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v).map_smul,
      fderiv_const_smul hs z]
    rfl

/-- Actual ordered second derivatives, as L2 classes for Euclidean volume. -/
def secondDerivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).toLp
    (fun y => fderiv ℝ (fun z => fderiv ℝ (chartCoordinatesLinear I a b ρ s) z v) y w)
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(secondDerivativeCoordinates_memLp I a b hρ hρa hρb (s+t) v w).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I a b hρ hρa hρb t v w).coeFn_toLp,
      Lp.coeFn_add ((secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).toLp _)
        ((secondDerivativeCoordinates_memLp I a b hρ hρa hρb t v w).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_add s t) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(secondDerivativeCoordinates_memLp I a b hρ hρa hρb (z • s) v w).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).coeFn_toLp,
      Lp.coeFn_smul z ((secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_smul z s) y

end IndexTheory.Index.HermitianSectionH2
