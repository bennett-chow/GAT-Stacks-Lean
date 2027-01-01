import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! BOTH original chiral frame/jet families and a genuine smooth cutoff on
one actual framed exponential/density family. The same domain, radius, inverse
and original frames are retained. Original smooth connections stay explicit
upstream inputs; compact-cover assembly and uniform estimates remain open. -/

noncomputable section
open Bundle DifferentialGeometry Set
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
namespace IndexTheory.SpinCIndex.ProLocalFrameDataConsumer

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

/-- Select ONE witness from the retained full positive frame/jet proposition.
All subsequent uses share this definition; no slice-by-slice frame is chosen. -/
def localPositiveFrame (d : OriginalLocalSpinorData g hEnorm q B A i) :
    M → ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors :=
  Classical.choose d.positive

/-- The chosen original frame retains its joint inverse evaluation. -/
theorem localPositiveFrame_inverse_smooth (d : OriginalLocalSpinorData g hEnorm q B A i) :
    ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × (M × positiveSpinors) =>
        (⟨z.2.1, (localPositiveFrame d z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | (z.1, z.2.1) ∈ d.outputDomain} :=
  (Classical.choose_spec d.positive).1

/-- Its forward evaluation is jointly smooth on the SAME original domain. -/
theorem localPositiveFrame_forward_smooth (d : OriginalLocalSpinorData g hEnorm q B A i) :
    ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (z.2.proj, localPositiveFrame d z.1 z.2.proj z.2.snd))
      {z | (z.1, z.2.proj) ∈ d.outputDomain} :=
  (Classical.choose_spec d.positive).2.1

/-- The actual source vector is in the original canonical chart coframe and
has EXACTLY its model norm. This preserves the source-unit-ball quantifier. -/
theorem localPositiveFrame_source_identification
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (ξ : positiveSpinors) :
    (localPositiveFrame d p p).symm ξ = (positiveChartCoframe C i p).symm ξ ∧
      ‖(localPositiveFrame d p p).symm ξ‖ = ‖ξ‖ := by
  refine ⟨?_, (localPositiveFrame d p p).symm.norm_map ξ⟩
  exact congrArg (fun f => f.symm ξ) ((Classical.choose_spec d.positive).2.2.1 p)

#check @localPositiveFrame
#print axioms localPositiveFrame
#check @localPositiveFrame_inverse_smooth
#print axioms localPositiveFrame_inverse_smooth
#check @localPositiveFrame_forward_smooth
#print axioms localPositiveFrame_forward_smooth
#check @localPositiveFrame_source_identification
#print axioms localPositiveFrame_source_identification

/-- Select ONE witness from the retained full negative frame/jet proposition.
All subsequent uses share this definition; no slice-by-slice frame is chosen. -/
def localNegativeFrame (d : OriginalLocalSpinorData g hEnorm q B A i) :
    M → ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors :=
  Classical.choose d.negative

/-- The chosen original frame retains its joint inverse evaluation. -/
theorem localNegativeFrame_inverse_smooth (d : OriginalLocalSpinorData g hEnorm q B A i) :
    ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × (M × negativeSpinors) =>
        (⟨z.2.1, (localNegativeFrame d z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | (z.1, z.2.1) ∈ d.outputDomain} :=
  (Classical.choose_spec d.negative).1

/-- Its forward evaluation is jointly smooth on the SAME original domain. -/
theorem localNegativeFrame_forward_smooth (d : OriginalLocalSpinorData g hEnorm q B A i) :
    ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (z.2.proj, localNegativeFrame d z.1 z.2.proj z.2.snd))
      {z | (z.1, z.2.proj) ∈ d.outputDomain} :=
  (Classical.choose_spec d.negative).2.1

/-- The actual source vector is in the original canonical chart coframe and
has EXACTLY its model norm. This preserves the source-unit-ball quantifier. -/
theorem localNegativeFrame_source_identification
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (ξ : negativeSpinors) :
    (localNegativeFrame d p p).symm ξ = (negativeChartCoframe C i p).symm ξ ∧
      ‖(localNegativeFrame d p p).symm ξ‖ = ‖ξ‖ := by
  refine ⟨?_, (localNegativeFrame d p p).symm.norm_map ξ⟩
  exact congrArg (fun f => f.symm ξ) ((Classical.choose_spec d.negative).2.2.1 p)

#check @localNegativeFrame
#print axioms localNegativeFrame
#check @localNegativeFrame_inverse_smooth
#print axioms localNegativeFrame_inverse_smooth
#check @localNegativeFrame_forward_smooth
#print axioms localNegativeFrame_forward_smooth
#check @localNegativeFrame_source_identification
#print axioms localNegativeFrame_source_identification

end IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
