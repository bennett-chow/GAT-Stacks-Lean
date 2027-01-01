import SpinCIndex.evidence.ProOriginalJointFrameConsumer
import SpinCIndex.evidence.ProJointRadialCoherenceConsumer
import SpinCIndex.evidence.ProJointFrameParallelConsumer
import SpinCIndex.evidence.ProJointFrameCenterConsumer
import SpinCIndex.evidence.ProOriginalCenterTransportConsumer
import SpinCIndex.evidence.ProCocycleFamilyConsumer
import SpinCIndex.evidence.ProJointOutputFrameConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer

/-! Concrete original chiral composition: retain the constructed joint frame,
its diagonal normalization, whole-segment parallelism and actual radial gauge.
This is a local conditional family, not compact cover/cutoff/heat estimates. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProOriginalCenterTransportConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProCocycleFamilyConsumer
open IndexTheory.SpinCIndex.ProJointOutputFrameConsumer
open scoped Manifold ContDiff
open IndexTheory.SpinCIndex.ProOriginalJointFrameConsumer
open IndexTheory.SpinCIndex.ProJointRadialCoherenceConsumer
open IndexTheory.SpinCIndex.ProJointFrameParallelConsumer
open IndexTheory.SpinCIndex.ProJointFrameCenterConsumer
namespace IndexTheory.SpinCIndex.ProOriginalCoherentFamilyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : NormedSpace ℝ positiveSpinors :=
  NormedSpace.restrictScalars ℝ ℂ positiveSpinors
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  NormedSpace.restrictScalars ℝ ℂ (C.positiveCore.Fiber x)
private local instance : NormedSpace ℝ negativeSpinors :=
  NormedSpace.restrictScalars ℝ ℂ negativeSpinors
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  NormedSpace.restrictScalars ℝ ℂ (C.negativeCore.Fiber x)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric


/-- Transparent full local original-frame conclusion. The theorem below
constructs this frame from the original connection and the SAME inverse. -/
def OriginalPositiveCoherentFamilyStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (i : ι) (O : TopologicalSpace.Opens (M × M)) : Prop :=
    ∃ q : M → ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × (M × positiveSpinors) =>
          (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {z | (z.1, z.2.1) ∈ O} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × TotalSpace positiveSpinors C.positiveCore.Fiber =>
          (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ O} ∧
      (∀ p : S, q p p = positiveChartCoframe C i p) ∧
      (∀ (p : S) (v : U) (ξ : positiveSpinors) (t : ℝ), t ∈ Icc 0 1 →
        A.positiveCovariantDerivative.derivAlongWithin
          (fun s : ℝ => Φ p (s • (v : Model4)))
          (fun s => (q p (Φ p (s • (v : Model4)))).symm ξ) (Icc 0 1) t = 0) ∧
      (∀ (p : S) (v : U), pulledColumnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe (q p)) (Φ p) (v : Model4) (v : Model4) = 0)

#check @OriginalPositiveCoherentFamilyStatement
#print OriginalPositiveCoherentFamilyStatement
#print axioms OriginalPositiveCoherentFamilyStatement

/-- Construct the SAME original positive joint frame with derived diagonal
value, whole radial parallelism and gauge. Global hcov stays a Pro input. -/
theorem originalPositiveCoherentFamily_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (h₀ : (0 : Model4) ∈ U)
    (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (O : TopologicalSpace.Opens (M × M)) (Ψ : O → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : O, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : O, ((Ψ z).1 : M) = (z : M × M).1)
    (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ O,
      Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a) :
    OriginalPositiveCoherentFamilyStatement A S U Φ i O := by
  let : TopologicalSpace (TotalSpace positiveSpinors C.positiveCore.Fiber) :=
    C.positiveCore.toFiberBundleCore.toTopologicalSpace
  let : FiberBundle positiveSpinors C.positiveCore.Fiber :=
    C.positiveCore.toFiberBundleCore.fiberBundle
  let : VectorBundle ℝ positiveSpinors C.positiveCore.Fiber := C.positiveRealVectorBundle
  obtain ⟨T, _, _, hT₀, hTf, _, hTpar, _, _, _, hTcentral, q, hqi, hqf, hqend⟩ :=
    originalPositiveJointFrame_exists A hcov S U hU Φ hΦ hzero i hSi O Ψ hΨ hout hcenter
  have hscale := jointRadialTransport_scaling_heq (I := I)
    (F := positiveSpinors) (V := C.positiveCore.Fiber)
    S U Φ T A.positiveCovariantDerivative hcov hU hΦ hT₀ (fun e he => @hTf e he) hTpar
  have hend : ∀ z : O, ∀ ξ : positiveSpinors,
      HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero (positiveChartCoframe C i) (Ψ z)).symm ξ)) :=
    fun z ξ => (hqend z ξ).1
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  refine ⟨q, hqi, hqf, ?_, ?_, ?_⟩
  · exact jointOutputCoframe_diagonal (F := positiveSpinors) (V := C.positiveCore.Fiber)
      S U Φ hzero O Ψ h₀ (positiveChartCoframe C i)
      (T 1) (fun p v => hTcentral h₀ p 1 h₁ v) q hleft hend
  · exact @jointOutputCoframe_radial_parallel Model4 M positiveSpinors
      inferInstance inferInstance inferInstance inferInstance inferInstance
      C.positiveCore.Fiber C.positiveFiberNormedAddCommGroup C.positiveFiberInnerProductSpace
      S U Φ hzero (positiveChartCoframe C i) O Ψ T q hleft hend hU hscale
      inferInstance Model4 H inferInstance inferInstance inferInstance I inferInstance
      C.positiveCore.toFiberBundleCore.toTopologicalSpace
      C.positiveCore.toFiberBundleCore.fiberBundle C.positiveRealVectorBundle
      C.positiveContMDiffVectorBundle A.positiveCovariantDerivative hTpar
  · exact @jointOutputCoframe_radial_gauge Model4 M positiveSpinors
      inferInstance inferInstance inferInstance inferInstance inferInstance
      C.positiveCore.Fiber C.positiveFiberNormedAddCommGroup C.positiveFiberInnerProductSpace
      S U Φ hzero (positiveChartCoframe C i) O Ψ T q hleft hend hU hscale
      inferInstance Model4 H inferInstance inferInstance inferInstance I inferInstance
      C.positiveCore.toFiberBundleCore.toTopologicalSpace
      C.positiveCore.toFiberBundleCore.fiberBundle C.positiveRealVectorBundle
      C.positiveContMDiffVectorBundle A.positiveCovariantDerivative hTpar hqi hΦ

#check @originalPositiveCoherentFamily_exists
#print axioms originalPositiveCoherentFamily_exists

/-- Transparent full local original-frame conclusion. The theorem below
constructs this frame from the original connection and the SAME inverse. -/
def OriginalNegativeCoherentFamilyStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (i : ι) (O : TopologicalSpace.Opens (M × M)) : Prop :=
    ∃ q : M → ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × (M × negativeSpinors) =>
          (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {z | (z.1, z.2.1) ∈ O} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × TotalSpace negativeSpinors C.negativeCore.Fiber =>
          (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ O} ∧
      (∀ p : S, q p p = negativeChartCoframe C i p) ∧
      (∀ (p : S) (v : U) (ξ : negativeSpinors) (t : ℝ), t ∈ Icc 0 1 →
        A.negativeCovariantDerivative.derivAlongWithin
          (fun s : ℝ => Φ p (s • (v : Model4)))
          (fun s => (q p (Φ p (s • (v : Model4)))).symm ξ) (Icc 0 1) t = 0) ∧
      (∀ (p : S) (v : U), pulledColumnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe (q p)) (Φ p) (v : Model4) (v : Model4) = 0)

#check @OriginalNegativeCoherentFamilyStatement
#print OriginalNegativeCoherentFamilyStatement
#print axioms OriginalNegativeCoherentFamilyStatement

/-- Construct the SAME original negative joint frame with derived diagonal
value, whole radial parallelism and gauge. Global hcov stays a Pro input. -/
theorem originalNegativeCoherentFamily_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (h₀ : (0 : Model4) ∈ U)
    (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (O : TopologicalSpace.Opens (M × M)) (Ψ : O → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : O, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : O, ((Ψ z).1 : M) = (z : M × M).1)
    (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ O,
      Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a) :
    OriginalNegativeCoherentFamilyStatement A S U Φ i O := by
  let : TopologicalSpace (TotalSpace negativeSpinors C.negativeCore.Fiber) :=
    C.negativeCore.toFiberBundleCore.toTopologicalSpace
  let : FiberBundle negativeSpinors C.negativeCore.Fiber :=
    C.negativeCore.toFiberBundleCore.fiberBundle
  let : VectorBundle ℝ negativeSpinors C.negativeCore.Fiber := C.negativeRealVectorBundle
  obtain ⟨T, _, _, hT₀, hTf, _, hTpar, _, _, _, hTcentral, q, hqi, hqf, hqend⟩ :=
    originalNegativeJointFrame_exists A hcov S U hU Φ hΦ hzero i hSi O Ψ hΨ hout hcenter
  have hscale := jointRadialTransport_scaling_heq (I := I)
    (F := negativeSpinors) (V := C.negativeCore.Fiber)
    S U Φ T A.negativeCovariantDerivative hcov hU hΦ hT₀ (fun e he => @hTf e he) hTpar
  have hend : ∀ z : O, ∀ ξ : negativeSpinors,
      HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero (negativeChartCoframe C i) (Ψ z)).symm ξ)) :=
    fun z ξ => (hqend z ξ).1
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  refine ⟨q, hqi, hqf, ?_, ?_, ?_⟩
  · exact jointOutputCoframe_diagonal (F := negativeSpinors) (V := C.negativeCore.Fiber)
      S U Φ hzero O Ψ h₀ (negativeChartCoframe C i)
      (T 1) (fun p v => hTcentral h₀ p 1 h₁ v) q hleft hend
  · exact @jointOutputCoframe_radial_parallel Model4 M negativeSpinors
      inferInstance inferInstance inferInstance inferInstance inferInstance
      C.negativeCore.Fiber C.negativeFiberNormedAddCommGroup C.negativeFiberInnerProductSpace
      S U Φ hzero (negativeChartCoframe C i) O Ψ T q hleft hend hU hscale
      inferInstance Model4 H inferInstance inferInstance inferInstance I inferInstance
      C.negativeCore.toFiberBundleCore.toTopologicalSpace
      C.negativeCore.toFiberBundleCore.fiberBundle C.negativeRealVectorBundle
      C.negativeContMDiffVectorBundle A.negativeCovariantDerivative hTpar
  · exact @jointOutputCoframe_radial_gauge Model4 M negativeSpinors
      inferInstance inferInstance inferInstance inferInstance inferInstance
      C.negativeCore.Fiber C.negativeFiberNormedAddCommGroup C.negativeFiberInnerProductSpace
      S U Φ hzero (negativeChartCoframe C i) O Ψ T q hleft hend hU hscale
      inferInstance Model4 H inferInstance inferInstance inferInstance I inferInstance
      C.negativeCore.toFiberBundleCore.toTopologicalSpace
      C.negativeCore.toFiberBundleCore.fiberBundle C.negativeRealVectorBundle
      C.negativeContMDiffVectorBundle A.negativeCovariantDerivative hTpar hqi hΦ

#check @originalNegativeCoherentFamily_exists
#print axioms originalNegativeCoherentFamily_exists

end IndexTheory.SpinCIndex.ProOriginalCoherentFamilyConsumer
