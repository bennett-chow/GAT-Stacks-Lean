import IndexTheory.Index.SelfDualL2Projection4
import Mathlib.Analysis.Normed.Operator.Extend
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalConjugationL2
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
private theorem conjugation_involutive (z : C6) : conjugation (conjugation z)=z := by
  ext p
  simp only [conjugation_apply,star_star]

variable (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I μ) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- The genuine real-structure conjugation acts on the actual smooth bundle. -/
def conjugateSection (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun x := conjugation (s x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section]
    have hs := s.contMDiff.contMDiffAt (x := x)
    rw [contMDiffAt_section] at hs
    apply ((conjugation.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x hs).congr_of_eventuallyEq
    filter_upwards [(C.isOpen_baseSet (C.indexAt x)).mem_nhds (C.mem_baseSet_at x)] with y hy
    change action (C.transition (C.indexAt y) (C.indexAt x) y) (conjugation (s y)) =
      conjugation (action (C.transition (C.indexAt y) (C.indexAt x) y) (s y))
    exact (conjugation_action _ _).symm

def conjugateSectionLinear : ContMDiffSection I C6 ∞ (complexCore C).Fiber →ₗ[ℝ]
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun := conjugateSection C
  map_add' s t := by ext x; exact conjugation.map_add (s x) (t x)
  map_smul' r s := by ext x; exact (conjugation.restrictScalars ℝ).map_smul r (s x)

omit [CompactSpace M] in
theorem conjugateSection_involutive (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    conjugateSection C (conjugateSection C s) = s := by
  ext x
  exact conjugation_involutive (s x)

/-- The actual pointwise conjugation on the same smooth L2 carrier. -/
def conjugateSmoothL2 : ContMDiffSection I C6 ∞ (complexCore C).Fiber →ₗ[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I μ :=
  ((smoothEmbedding I μ).toLinearMap.restrictScalars ℝ).comp (conjugateSectionLinear C)

/-- Physical L2 boundedness follows directly from the actual six-coordinate conjugation. -/
theorem conjugate_smooth_bound (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    ‖conjugateSmoothL2 C μ s‖ ≤ ‖conjugation.restrictScalars ℝ‖ * ‖smoothEmbedding I μ s‖ := by
  have hp : Continuous (fun x => ‖conjugateSection C s x‖) :=
    continuous_norm_section (conjugateSection C s).contMDiff.continuous
  have hs : Continuous (fun x => ‖s x‖) := continuous_norm_section s.contMDiff.continuous
  have hsm : MemLp (fun x => ‖s x‖) 2 μ :=
    hs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ᵐ x ∂μ, ‖‖conjugateSection C s x‖‖ ≤ ‖conjugation.restrictScalars ℝ‖ * ‖‖s x‖‖ :=
    Eventually.of_forall (fun x => by
      simp only [norm_norm]
      exact (conjugation.restrictScalars ℝ).le_opNorm (s x))
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hp.aestronglyMeasurable hpoint 2
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) hsm.ne) h
  change ‖smoothEmbedding I μ (conjugateSection C s)‖ ≤ _
  rw [(smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    (smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg (conjugation.restrictScalars ℝ)),toSection] using ht

/-- The actual physical conjugation extends to the unchanged physical L2 completion. -/
def conjugateL2 : L2Space (F := C6) (V := (complexCore C).Fiber) I μ →L[ℝ]
    L2Space (F := C6) (V := (complexCore C).Fiber) I μ :=
  (conjugateSmoothL2 C μ).extendOfNorm ((smoothEmbedding I μ).toLinearMap.restrictScalars ℝ)

theorem conjugateL2_smooth (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    conjugateL2 C μ (smoothEmbedding I μ s) = smoothEmbedding I μ (conjugateSection C s) := by
  exact LinearMap.extendOfNorm_eq (f := conjugateSmoothL2 C μ)
    (e := (smoothEmbedding I μ).toLinearMap.restrictScalars ℝ)
    (denseRange_smoothEmbedding I μ) ⟨‖conjugation.restrictScalars ℝ‖,fun s => conjugate_smooth_bound C μ s⟩ s

/-- The actual completed physical conjugation remains an involution. -/
theorem conjugateL2_involutive (x : L2Space (F := C6) (V := (complexCore C).Fiber) I μ) :
    conjugateL2 C μ (conjugateL2 C μ x) = x := by
  have he := (denseRange_smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).equalizer
    ((conjugateL2 C μ).continuous.comp (conjugateL2 C μ).continuous)
    continuous_id
    (funext fun s => by
      simp only [Function.comp_apply,conjugateL2_smooth,conjugateSection_involutive,id_eq])
  exact congrFun he x
end IndexTheory.Index.PhysicalConjugationL2
#print axioms IndexTheory.Index.PhysicalConjugationL2.conjugateL2_smooth
#print axioms IndexTheory.Index.PhysicalConjugationL2.conjugateL2_involutive
#lint- only unusedArguments simpNF synTaut
