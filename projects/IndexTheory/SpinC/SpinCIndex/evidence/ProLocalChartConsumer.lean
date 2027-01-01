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
namespace IndexTheory.SpinCIndex.ProLocalChartConsumer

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

/-- The actual retained slice restricted to its common open ball. -/
def localFamilyChart (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) :
    PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞ :=
  restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : Model4) (4 * d.radius))
    Metric.isOpen_ball

theorem localFamilyChart_source (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) :
    (localFamilyChart d p).source = Metric.ball (0 : Model4) (4 * d.radius) :=
  framedSlice_restrict_source g hEnorm q B p
    (fun _ hv => d.closed_margin ⟨p.property, Metric.ball_subset_closedBall hv⟩)

/-- The native chart target is exactly the retained joint output slice. -/
theorem localFamilyChart_target (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) :
    (localFamilyChart d p).target = {y | ((p : M), y) ∈ d.outputDomain} := by
  have himage : (d.outputDomain : Set (M × M)) = framedExponential g hEnorm q ''
      ((d.centerDomain : Set M) ×ˢ Metric.ball (0 : Model4) (4 * d.radius)) := by
    ext z
    constructor
    · intro hz
      let a := d.inverse ⟨z, hz⟩
      refine ⟨((a.1 : M), (a.2 : Model4)), ⟨a.1.property, a.2.property⟩, ?_⟩
      exact Prod.ext (d.inverse_right ⟨z, hz⟩).1 (d.inverse_right ⟨z, hz⟩).2
    · rintro ⟨⟨p', v⟩, ⟨hp, hv⟩, rfl⟩
      exact (d.inverse_left (⟨p', hp⟩, ⟨v, hv⟩)).choose
  exact framedSlice_restrict_target g hEnorm q B
    (fun _ hz => d.closed_margin ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩) himage p.property

/-- The restricted inverse agrees on its actual target with the joint inverse. -/
theorem localFamilyChart_inverse (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    {y : M} (hy : y ∈ (localFamilyChart d p).target) :
    (localFamilyChart d p).symm y = (framedBranchInverse g hEnorm q B ((p : M), y)).2 := by
  apply framedSlice_inverse
  apply d.output_branch
  rwa [localFamilyChart_target] at hy

/-- Restriction keeps the SAME total forward map, hence the exact normalized
metric density; the raw center density is not replaced by one. -/
theorem localFamilyChart_density (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (v : Model4) :
    paramDensity g (localFamilyChart d p) v / paramDensity g (localFamilyChart d p) 0 =
      framedDensity g hEnorm q B ((p : M), v) := rfl

/-- The native restricted chart has the original center and contains zero. -/
theorem localFamilyChart_center (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) :
    localFamilyChart d p 0 = p ∧ (0 : Model4) ∈ (localFamilyChart d p).source := by
  refine ⟨(d.center_laws p p.property).1, ?_⟩
  rw [localFamilyChart_source]
  exact Metric.mem_ball_self (mul_pos (by norm_num) d.radius_pos)

#check @localFamilyChart
#print localFamilyChart
#print axioms localFamilyChart
#check @localFamilyChart_source
#print axioms localFamilyChart_source
#check @localFamilyChart_target
#print axioms localFamilyChart_target
#check @localFamilyChart_inverse
#print axioms localFamilyChart_inverse
#check @localFamilyChart_density
#print axioms localFamilyChart_density
#check @localFamilyChart_center
#print axioms localFamilyChart_center

local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

/-- The SAME original joint frame supplies all fixed native-chart frame
inputs: smooth inverse/forward evaluations, radial gauge and the center law. -/
theorem localPositiveFrame_chart_data (d : OriginalLocalSpinorData g hEnorm q B A i)
    (p : d.centerDomain) :
    ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × positiveSpinors => (⟨z.1, (localPositiveFrame d p z.1).symm z.2⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber))
      ((localFamilyChart d p).target ×ˢ univ) ∧
    ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (z.proj, localPositiveFrame d p z.proj z.snd))
      (TotalSpace.proj ⁻¹' (localFamilyChart d p).target) ∧
    (∀ v ∈ (localFamilyChart d p).source,
      pulledColumnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe (localPositiveFrame d p)) (localFamilyChart d p) v v = 0) ∧
    columnConnectionForm A.positiveCovariantDerivative
      (realUnitaryCoframe (localPositiveFrame d p)) (localFamilyChart d p 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (localPositiveFrame_inverse_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [localFamilyChart_target] using hz.1)
  · exact (localPositiveFrame_forward_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [localFamilyChart_target] using hz)
  · intro v hv
    rw [localFamilyChart_source] at hv
    exact (Classical.choose_spec d.positive).2.2.2.2.1 p ⟨v, hv⟩
  · exact ((Classical.choose_spec d.positive).2.2.2.2.2 p).2.1

#check @localPositiveFrame_chart_data
#print axioms localPositiveFrame_chart_data

/-- The SAME original joint frame supplies all fixed native-chart frame
inputs: smooth inverse/forward evaluations, radial gauge and the center law. -/
theorem localNegativeFrame_chart_data (d : OriginalLocalSpinorData g hEnorm q B A i)
    (p : d.centerDomain) :
    ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × negativeSpinors => (⟨z.1, (localNegativeFrame d p z.1).symm z.2⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber))
      ((localFamilyChart d p).target ×ˢ univ) ∧
    ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (z.proj, localNegativeFrame d p z.proj z.snd))
      (TotalSpace.proj ⁻¹' (localFamilyChart d p).target) ∧
    (∀ v ∈ (localFamilyChart d p).source,
      pulledColumnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe (localNegativeFrame d p)) (localFamilyChart d p) v v = 0) ∧
    columnConnectionForm A.negativeCovariantDerivative
      (realUnitaryCoframe (localNegativeFrame d p)) (localFamilyChart d p 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (localNegativeFrame_inverse_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [localFamilyChart_target] using hz.1)
  · exact (localNegativeFrame_forward_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [localFamilyChart_target] using hz)
  · intro v hv
    rw [localFamilyChart_source] at hv
    exact (Classical.choose_spec d.negative).2.2.2.2.1 p ⟨v, hv⟩
  · exact ((Classical.choose_spec d.negative).2.2.2.2.2 p).2.1

#check @localNegativeFrame_chart_data
#print axioms localNegativeFrame_chart_data

end IndexTheory.SpinCIndex.ProLocalChartConsumer
