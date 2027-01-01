import SpinCIndex.evidence.ProOriginalKernelTraceConsumer
import SpinCIndex.evidence.ProOriginalHeatTraceConsumer
import SpinCIndex.evidence.ProIndexConsumer
import IndexTheory.SpinCIndex.IntegratedRemainder
import IndexTheory.SpinCIndex.RegularityKernelAction
import IndexTheory.SpinCIndex.SmoothKernelTrace

/-! Conditional original kernel supertrace equals the independently defined
COMPLEX quotient-cokernel Fredholm index. Both original canonical embeddings,
full Hilbert Green pairing and target-cokernel weak regularity are explicit;
source heat agreement alone is never substituted for the cokernel comparison. -/

noncomputable section
open Bundle Module.End ContinuousLinearMap MeasureTheory
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff

open IndexTheory.SpinCIndex.ProRegularitySummabilityConsumer
open IndexTheory.SpinCIndex.ProOriginalKernelTraceConsumer
open IndexTheory.SpinCIndex.ProOriginalHeatTraceConsumer
open IndexTheory.SpinCIndex.ProIndexConsumer
namespace IndexTheory.SpinCIndex.ProOriginalIndexTraceConsumer

variable {Hmodel : Type*} [TopologicalSpace Hmodel]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) Hmodel} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hmodel M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance positiveFiberFinite : ∀ x, FiniteDimensional ℂ (C.positiveCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber x
local instance positiveFiberComplete : ∀ x, CompleteSpace (C.positiveCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.positiveCore.Fiber x)
local instance negativeFiberFinite : ∀ x, FiniteDimensional ℂ (C.negativeCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber x
local instance negativeFiberComplete : ∀ x, CompleteSpace (C.negativeCore.Fiber x) :=
  fun x => FiniteDimensional.complete ℂ (C.negativeCore.Fiber x)


variable (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)

variable
    {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (incp : Vp →L[ℂ] PositiveL2Space C g) (Dp : Vp →L[ℂ] NegativeL2Space C g)
    (corep : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      incp Dp
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R))
    (hsourcep : corep.sourceEmbedding = positiveSmoothEmbedding C g)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖incp v‖^2 + ‖Dp v‖^2)
    (hcp : IsCompactOperator incp) (hdp : DenseRange incp)
    (hregp : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace incp Dp r,
      ∃ x, corep.lift x = (u : Vp))
    {Gp : Type*} [NormedAddCommGroup Gp] [NormedSpace ℂ Gp]
    (Jp : Gp →L[ℂ] PositiveL2Space C g) (hJp : Function.Injective Jp)
    (Qp : PositiveL2Space C g →L[ℂ] Gp) (hQp : Jp.comp Qp = energyResolvent incp Dp hp ^ 2)
    (liftp : PositiveSmoothL2 C g →ₗ[ℂ] Gp)
    (hliftp : ∀ s, Jp (liftp s) = positiveSmoothEmbedding C g s)
    (evalp : ∀ x, Gp →L[ℂ] C.positiveCore.Fiber x)
    (hevalp : ∀ s x, evalp x (liftp s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (Bep : ℝ) (hEvalp : ∀ x, ‖evalp x‖ ≤ Bep)


variable
    {Vn : Type*} [NormedAddCommGroup Vn] [InnerProductSpace ℂ Vn] [CompleteSpace Vn]
    (incn : Vn →L[ℂ] NegativeL2Space C g) (Dn : Vn →L[ℂ] PositiveL2Space C g)
    (coren : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      incn Dn
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R))
    (hsourcen : coren.sourceEmbedding = negativeSmoothEmbedding C g)
    (hn : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖incn v‖^2 + ‖Dn v‖^2)
    (hcn : IsCompactOperator incn) (hdn : DenseRange incn)
    (hregn : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace incn Dn r,
      ∃ x, coren.lift x = (u : Vn))
    {Gn : Type*} [NormedAddCommGroup Gn] [NormedSpace ℂ Gn]
    (Jn : Gn →L[ℂ] NegativeL2Space C g) (hJn : Function.Injective Jn)
    (Qn : NegativeL2Space C g →L[ℂ] Gn) (hQn : Jn.comp Qn = energyResolvent incn Dn hn ^ 2)
    (liftn : NegativeSmoothL2 C g →ₗ[ℂ] Gn)
    (hliftn : ∀ s, Jn (liftn s) = negativeSmoothEmbedding C g s)
    (evaln : ∀ x, Gn →L[ℂ] C.negativeCore.Fiber x)
    (hevaln : ∀ s x, evaln x (liftn s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (Ben : ℝ) (hEvaln : ∀ x, ‖evaln x‖ ≤ Ben)


include hsourcep hJp hQp hliftp hevalp hEvalp
include hsourcen hJn hQn hliftn hevaln hEvaln

/-- Under the visible natural original analytic contracts, the SAME diagonal
kernel supertrace is the genuine complex Fredholm index. The operator extends
the original smooth positive Dirac through its CANONICAL target embedding;
both chirality embeddings and the full target-cokernel comparison are retained.
No characteristic-number formula or separate heat summability is assumed. -/
theorem originalKernel_supertrace_eq_complex_fredholm_index
    (htargetp : corep.targetEmbedding = negativeSmoothEmbedding C g)
    (htargetn : coren.targetEmbedding = positiveSmoothEmbedding C g)
    (himi : Function.Injective incn)
    (hpair : ∀ u v, inner ℂ (Dp u) (incn v) = inner ℂ (incp u) (Dn v))
    (hweak : ∀ y : NegativeL2Space C g, y ∈ Dp.rangeᗮ → ∃ v, incn v = y)
    {t : ℝ} (ht : 0 < t) :
    IsFredholm Dp ∧
      (∫ x, fiberSupertrace
        (fun x => corep.energySectionKernel
          (fun s : PositiveSmoothL2 C g => toSection I (riemannianVolumeMeasure I M g) s)
          hp hcp hdp hregp t x x)
        (fun x => coren.energySectionKernel
          (fun s : NegativeSmoothL2 C g => toSection I (riemannianVolumeMeasure I M g) s)
          hn hcn hdn hregn t x x) x ∂riemannianVolumeMeasure I M g) =
        (Dp.toLinearMap.index : ℝ) := by
  have hs0 := (originalPositive_regularity_summability A g qGlobal hmatch R incp Dp corep
    hsourcep hp hcp hdp hregp Jp hJp Qp hQp liftp hliftp evalp hevalp Bep hEvalp).2.2 t ht
  have hs : Summable (fun j : EnergyEigenmode incp Dp hp =>
      Real.exp (-energyEigenrate incp Dp hp j * (t.toNNReal : ℝ))) := by
    simpa only [Real.coe_toNNReal t ht.le, neg_mul, mul_neg, mul_comm] using hs0
  let ep := energyEigenbasis incp Dp hp hcp hdp
  let en := energyEigenbasis incn Dn hn hcn hdn
  have hidx := originalDirac_heat_supertrace_eq_fredholm_index
    A g qGlobal hmatch R incp Dp incn Dn corep.lift coren.lift
    (fun s => by simpa only [hsourcep] using corep.inclusion_eq s)
    (fun s => by simpa only [hsourcen] using coren.inclusion_eq s)
    (fun s => by
      rw [← htargetp]
      exact corep.differential_eq s)
    (fun s => by
      rw [← htargetn]
      exact coren.differential_eq s)
    corep.denseRange coren.denseRange hpair hp hn hcp hcn himi hweak hregp hregn
    ep en t.toNNReal hdp hdn hs
  have hpi := originalPositive_energyKernel_trace_integrable A g qGlobal hmatch R
    incp Dp corep hsourcep hp hcp hdp hregp Jp hJp Qp hQp liftp hliftp evalp hevalp Bep hEvalp ht
  have hni := originalNegative_energyKernel_trace_integrable A g qGlobal hmatch R
    incn Dn coren hsourcen hn hcn hdn hregn Jn hJn Qn hQn liftn hliftn evaln hevaln Ben hEvaln ht
  have hpt := originalPositive_regularity_energyKernel_trace A g qGlobal hmatch R
    incp Dp corep hsourcep hp hcp hdp hregp Jp hJp Qp hQp liftp hliftp evalp hevalp Bep hEvalp ep ht
  have hnt := originalNegative_regularity_energyKernel_trace A g qGlobal hmatch R
    incn Dn coren hsourcen hn hcn hdn hregn Jn hJn Qn hQn liftn hliftn evaln hevaln Ben hEvaln en ht
  refine ⟨hidx.1, ?_⟩
  simp only [fiberSupertrace]
  rw [integral_sub hpi hni, hpt, hnt]
  have hr := congrArg Complex.re hidx.2
  simpa only [Complex.sub_re, Complex.intCast_re] using hr

#check @originalKernel_supertrace_eq_complex_fredholm_index
#print axioms originalKernel_supertrace_eq_complex_fredholm_index

end IndexTheory.SpinCIndex.ProOriginalIndexTraceConsumer
