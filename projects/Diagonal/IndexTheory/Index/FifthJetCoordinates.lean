import IndexTheory.Index.HermitianSectionH4

/-! Actual ordered fifth cutoff coordinates on the original smooth sections.
This module constructs ordinary Euclidean L2 classes and proves complex linearity.
It constructs no H5 completion and proves no fifth-order elliptic gain. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH5
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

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

/-- The ordered fourth cutoff derivative is globally smooth on the same Euclidean model. -/
theorem fourthDerivativeCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w t u : EuStd) :
    ContDiff ℝ ∞ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u s) :=
  ((HermitianSectionH4.thirdDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- The genuine ordered fifth cutoff derivative belongs to Euclidean L2. -/
theorem fifthDerivativeCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w t u v5 : EuStd) :
    MemLp (fun y => fderiv ℝ
      (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u s) y v5) 2 volume :=
  (((fourthDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t u).continuous_fderiv
    (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((((((chartCoordinates_hasCompactSupport I a b hρa s).fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t).fderiv_apply ℝ u).fderiv_apply ℝ v5)

/-- Ordered fifth differentiation is complex linear in the ORIGINAL smooth section. -/
def fifthDerivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t u v5 : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ
    (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u s) y v5
  map_add' s r := by
    ext y
    change fderiv ℝ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u (s+r)) y v5 = _
    have hs : DifferentiableAt ℝ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u s) y :=
      ((fourthDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t u).differentiable (by simp)).differentiableAt
    have hr : DifferentiableAt ℝ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u r) y :=
      ((fourthDerivativeCoordinates_contDiff I a b hρ hρa hρb r v w t u).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u).map_add,
      fderiv_add hs hr]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u (z • s)) y v5 = _
    have hs : DifferentiableAt ℝ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u s) y :=
      ((fourthDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t u).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u).map_smul,
      fderiv_const_smul hs z]
    rfl

/-- The actual ordered fifth derivative as an ordinary Euclidean L2 class. -/
def fifthDerivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t u v5 : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (fifthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u v5).toLp
    (fun y => fderiv ℝ (HermitianSectionH4.fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u s) y v5)
  map_add' s r := by
    apply Lp.ext
    filter_upwards [(fifthDerivativeCoordinates_memLp I a b hρ hρa hρb (s+r) v w t u v5).coeFn_toLp,
      (fifthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u v5).coeFn_toLp,
      (fifthDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t u v5).coeFn_toLp,
      Lp.coeFn_add ((fifthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u v5).toLp _)
        ((fifthDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t u v5).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((fifthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u v5).map_add s r) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(fifthDerivativeCoordinates_memLp I a b hρ hρa hρb (z • s) v w t u v5).coeFn_toLp,
      (fifthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u v5).coeFn_toLp,
      Lp.coeFn_smul z ((fifthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u v5).toLp _)] with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((fifthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u v5).map_smul z s) y

end IndexTheory.Index.HermitianSectionH5
