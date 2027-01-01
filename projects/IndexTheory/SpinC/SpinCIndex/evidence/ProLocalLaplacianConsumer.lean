import SpinCIndex.evidence.ProLocalNormalChartConsumer
import SpinCIndex.evidence.ProNormalLaplacianConsumer
import SpinCIndex.evidence.ProLocalChartConsumer
import IndexTheory.SpinCIndex.ExponentialFrame
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! The retained joint family supplies the SAME native restricted chart.

Exact source/target/inverse/density laws and original-frame equations bridge
the joint recursion to the existing fixed-chart transport engine. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProFramedSliceConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProLocalNormalChartConsumer
open IndexTheory.SpinCIndex.ProNormalLaplacianConsumer
namespace IndexTheory.SpinCIndex.ProLocalLaplacianConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

private local instance : NormedAddCommGroup (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

private local instance : NormedAddCommGroup (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)


/-- The actual original positive Laplacian in the SAME retained radial
frame equals its ordinary model Hessian trace at the center. Any specified orthonormal model basis is allowed. All normal-chart
and gauge inputs are derived from that retained family. -/
theorem localPositiveFrame_center_laplacian
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (p : d.centerDomain)
    (e : Fin (Module.finrank ℝ Model4) → Model4)
    (he : ∀ j k, inner ℝ (e j) (e k) = if j = k then 1 else 0)
    (σ : ∀ y, C.positiveCore.Fiber y)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      (localFamilyChart d p 0)) :
    localPositiveFrame d p (localFamilyChart d p 0)
      (rawBundleConnLap g A.positiveCovariantDerivative σ (localFamilyChart d p 0)) =
      ∑ j, fderiv ℝ (fderiv ℝ (fun z => localPositiveFrame d p (localFamilyChart d p z)
        (σ (localFamilyChart d p z)))) 0
          (e j) (e j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  have hf := localPositiveFrame_chart_data d p
  have hs (ξ : positiveSpinors) : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (localPositiveFrame d p y).symm ξ⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) (localFamilyChart d p).target :=
    hf.1.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  have ha := ProCoordinateJetConsumer.original_pulledColumn_contDiffAt
    A.positiveCovariantDerivative hcov (realUnitaryCoframe (localPositiveFrame d p))
    (localFamilyChart d p) hs (localFamilyChart_center d p).2
  exact coordinate_radial_rawBundleConnLap_pullback g A.positiveCovariantDerivative
    (realUnitaryCoframe (localPositiveFrame d p)) (localFamilyChart d p)
    (localFamilyChart_center d p).2 hs hf.2.1 (ha.of_le (by norm_num)) hf.2.2.1 hσ e
    (fun j k => (localFamilyChart_inner_center d p (e j) (e k)).trans (he j k))
    (fun j => localFamilyChart_leviCivita_self_zero d p (e j))

#check @localPositiveFrame_center_laplacian
#print axioms localPositiveFrame_center_laplacian

/-- The actual original negative Laplacian in the SAME retained radial
frame equals its ordinary model Hessian trace at the center. Any specified orthonormal model basis is allowed. All normal-chart
and gauge inputs are derived from that retained family. -/
theorem localNegativeFrame_center_laplacian
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (p : d.centerDomain)
    (e : Fin (Module.finrank ℝ Model4) → Model4)
    (he : ∀ j k, inner ℝ (e j) (e k) = if j = k then 1 else 0)
    (σ : ∀ y, C.negativeCore.Fiber y)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      (localFamilyChart d p 0)) :
    localNegativeFrame d p (localFamilyChart d p 0)
      (rawBundleConnLap g A.negativeCovariantDerivative σ (localFamilyChart d p 0)) =
      ∑ j, fderiv ℝ (fderiv ℝ (fun z => localNegativeFrame d p (localFamilyChart d p z)
        (σ (localFamilyChart d p z)))) 0
          (e j) (e j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  have hf := localNegativeFrame_chart_data d p
  have hs (ξ : negativeSpinors) : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (localNegativeFrame d p y).symm ξ⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) (localFamilyChart d p).target :=
    hf.1.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  have ha := ProCoordinateJetConsumer.original_pulledColumn_contDiffAt
    A.negativeCovariantDerivative hcov (realUnitaryCoframe (localNegativeFrame d p))
    (localFamilyChart d p) hs (localFamilyChart_center d p).2
  exact coordinate_radial_rawBundleConnLap_pullback g A.negativeCovariantDerivative
    (realUnitaryCoframe (localNegativeFrame d p)) (localFamilyChart d p)
    (localFamilyChart_center d p).2 hs hf.2.1 (ha.of_le (by norm_num)) hf.2.2.1 hσ e
    (fun j k => (localFamilyChart_inner_center d p (e j) (e k)).trans (he j k))
    (fun j => localFamilyChart_leviCivita_self_zero d p (e j))

#check @localNegativeFrame_center_laplacian
#print axioms localNegativeFrame_center_laplacian

end IndexTheory.SpinCIndex.ProLocalLaplacianConsumer
