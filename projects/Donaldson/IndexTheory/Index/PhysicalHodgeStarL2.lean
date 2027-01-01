import IndexTheory.Index.SelfDualL2Projection4
import Mathlib.Analysis.Normed.Operator.Extend
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalHodgeStarL2
open Bundle Set Filter MeasureTheory DifferentialGeometry
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4 MetricSelfDualSmoothProjection4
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

/-- The genuine orientation-calibrated star acts on the actual smooth bundle. -/
def starSection (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun x := starOperator (s x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section]
    have hs := s.contMDiff.contMDiffAt (x := x)
    rw [contMDiffAt_section] at hs
    apply ((starOperator.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x hs).congr_of_eventuallyEq
    filter_upwards [(C.isOpen_baseSet (C.indexAt x)).mem_nhds (C.mem_baseSet_at x)] with y hy
    change action (C.transition (C.indexAt y) (C.indexAt x) y) (starOperator (s y)) =
      starOperator (action (C.transition (C.indexAt y) (C.indexAt x) y) (s y))
    exact (starOperator_action _ _).symm

def starSectionLinear : ContMDiffSection I C6 ∞ (complexCore C).Fiber →ₗ[ℝ]
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun := starSection C
  map_add' s t := by ext x; exact starOperator.map_add (s x) (t x)
  map_smul' r s := by ext x; exact (starOperator.restrictScalars ℝ).map_smul r (s x)

omit [CompactSpace M] in
theorem starSection_involutive (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    starSection C (starSection C s) = s := by
  ext x
  exact starOperator_involutive (s x)

/-- The actual pointwise Hodge star on the same smooth L2 carrier. -/
def starSmoothL2 : ContMDiffSection I C6 ∞ (complexCore C).Fiber →ₗ[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I μ :=
  ((smoothEmbedding I μ).toLinearMap.restrictScalars ℝ).comp (starSectionLinear C)

/-- Physical L2 boundedness follows directly from the actual six-coordinate Hodge star. -/
theorem star_smooth_bound (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    ‖starSmoothL2 C μ s‖ ≤ ‖starOperator.restrictScalars ℝ‖ * ‖smoothEmbedding I μ s‖ := by
  have hp : Continuous (fun x => ‖starSection C s x‖) :=
    continuous_norm_section (starSection C s).contMDiff.continuous
  have hs : Continuous (fun x => ‖s x‖) := continuous_norm_section s.contMDiff.continuous
  have hsm : MemLp (fun x => ‖s x‖) 2 μ :=
    hs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ᵐ x ∂μ, ‖‖starSection C s x‖‖ ≤ ‖starOperator.restrictScalars ℝ‖ * ‖‖s x‖‖ :=
    Eventually.of_forall (fun x => by
      simp only [norm_norm]
      exact (starOperator.restrictScalars ℝ).le_opNorm (s x))
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hp.aestronglyMeasurable hpoint 2
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) hsm.ne) h
  change ‖smoothEmbedding I μ (starSection C s)‖ ≤ _
  rw [(smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    (smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg (starOperator.restrictScalars ℝ)),toSection] using ht

/-- The actual physical Hodge star extends to the unchanged physical L2 completion. -/
def starL2 : L2Space (F := C6) (V := (complexCore C).Fiber) I μ →L[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I μ :=
  (starSmoothL2 C μ).extendOfNorm ((smoothEmbedding I μ).toLinearMap.restrictScalars ℝ)

theorem starL2_smooth (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    starL2 C μ (smoothEmbedding I μ s) = smoothEmbedding I μ (starSection C s) := by
  exact LinearMap.extendOfNorm_eq (f := starSmoothL2 C μ)
    (e := (smoothEmbedding I μ).toLinearMap.restrictScalars ℝ)
    (denseRange_smoothEmbedding I μ) ⟨‖starOperator.restrictScalars ℝ‖,fun s => star_smooth_bound C μ s⟩ s

/-- The actual completed physical star remains an involution. -/
theorem starL2_involutive (x : L2Space (F := C6) (V := (complexCore C).Fiber) I μ) :
    starL2 C μ (starL2 C μ x) = x := by
  have he := (denseRange_smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).equalizer
    ((starL2 C μ).continuous.comp (starL2 C μ).continuous)
    continuous_id
    (funext fun s => by
      simp only [Function.comp_apply,starL2_smooth,starSection_involutive,id_eq])
  exact congrFun he x
end IndexTheory.Index.PhysicalHodgeStarL2
#print axioms IndexTheory.Index.PhysicalHodgeStarL2.starL2_smooth
#print axioms IndexTheory.Index.PhysicalHodgeStarL2.starL2_involutive
#lint- only unusedArguments simpNF synTaut
