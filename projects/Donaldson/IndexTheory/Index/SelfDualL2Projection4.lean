import IndexTheory.Index.CodifferentialLocalH1
import IndexTheory.Index.MetricSelfDualSmoothProjection4
import Mathlib.Analysis.Normed.Operator.Extend
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SelfDualL2Projection4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open MetricComplexTwoForm4 MetricSelfDualProjection4 MetricSelfDualSmoothProjection4
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I μ) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- The actual pointwise self-dual imaginary projection on the same smooth L2 carrier. -/
def projectionSmoothL2 : ContMDiffSection I C6 ∞ (complexCore C).Fiber →ₗ[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I μ :=
  ((smoothEmbedding I μ).toLinearMap.restrictScalars ℝ).comp (projectSectionLinear C)

/-- Physical L2 boundedness follows directly from the actual six-coordinate projection. -/
theorem projection_smooth_bound (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    ‖projectionSmoothL2 C μ s‖ ≤ ‖projection‖ * ‖smoothEmbedding I μ s‖ := by
  have hp : Continuous (fun x => ‖projectSection C s x‖) :=
    continuous_norm_section (projectSection C s).contMDiff.continuous
  have hs : Continuous (fun x => ‖s x‖) := continuous_norm_section s.contMDiff.continuous
  have hsm : MemLp (fun x => ‖s x‖) 2 μ :=
    hs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ᵐ x ∂μ, ‖‖projectSection C s x‖‖ ≤ ‖projection‖ * ‖‖s x‖‖ :=
    Eventually.of_forall (fun x => by
      simp only [norm_norm]
      exact projection.le_opNorm (s x))
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hp.aestronglyMeasurable hpoint 2
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) hsm.ne) h
  change ‖smoothEmbedding I μ (projectSection C s)‖ ≤ _
  rw [(smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    (smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg projection),toSection] using ht

/-- The actual self-dual imaginary projection extends to the unchanged physical L2 completion. -/
def projectionL2 : L2Space (F := C6) (V := (complexCore C).Fiber) I μ →L[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I μ :=
  (projectionSmoothL2 C μ).extendOfNorm ((smoothEmbedding I μ).toLinearMap.restrictScalars ℝ)

theorem projectionL2_smooth (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    projectionL2 C μ (smoothEmbedding I μ s) = smoothEmbedding I μ (projectSection C s) := by
  exact LinearMap.extendOfNorm_eq (f := projectionSmoothL2 C μ)
    (e := (smoothEmbedding I μ).toLinearMap.restrictScalars ℝ)
    (denseRange_smoothEmbedding I μ) ⟨‖projection‖,fun s => projection_smooth_bound C μ s⟩ s

/-- It remains an actual idempotent on the original completion. -/
theorem projectionL2_idempotent (x : L2Space (F := C6) (V := (complexCore C).Fiber) I μ) :
    projectionL2 C μ (projectionL2 C μ x) = projectionL2 C μ x := by
  have he := (denseRange_smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).equalizer
    ((projectionL2 C μ).continuous.comp (projectionL2 C μ).continuous)
    (projectionL2 C μ).continuous
    (funext fun s => by
      simp only [Function.comp_apply,projectionL2_smooth,projectSection_idempotent])
  exact congrFun he x
end IndexTheory.Index.SelfDualL2Projection4
#print axioms IndexTheory.Index.SelfDualL2Projection4.projectionL2_smooth
#print axioms IndexTheory.Index.SelfDualL2Projection4.projectionL2_idempotent
#lint- only unusedArguments simpNF synTaut
