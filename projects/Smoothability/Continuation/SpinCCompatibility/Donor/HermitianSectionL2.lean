import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# A faithful complex L2 completion of actual smooth Hermitian sections

The atlas condition is geometric: its actual local trivializations preserve
fiber inner products. On a compact base with a finite measure positive on
nonempty open sets, the integral Hermitian pairing is positive definite on
the existing smooth-section carrier. A separate norm wrapper prevents this
L2 norm from competing with future Sobolev norms on the same sections.

This adapts the pre-Hilbert/completion organization of the pinned PC/GC tensor
code (`Analysis/Integration/L2/SmoothSections/PreHilbert.lean`) to actual
complex bundle sections. It does not identify the completion with all weak
measurable sections or construct a Sobolev inclusion.
-/

noncomputable section
namespace IndexTheory.Index.HermitianSectionL2
open Bundle Filter Function MeasureTheory
open scoped Bundle Manifold ContDiff Topology ComplexConjugate
open scoped IndexTheory.Index.ComplexSmoothSections

variable {M : Type*} [TopologicalSpace M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- The actual bundle atlas is unitary for the specified fiber metrics. This
is a metric transition law, with no integration or analytic conclusion. -/
class UnitaryAtlas : Prop where
  inner_trivializationAt : ∀ x₀ x, x ∈ (trivializationAt F V x₀).baseSet →
    ∀ v w : V x,
      inner ℂ ((trivializationAt F V x₀) ⟨x, v⟩).2
        ((trivializationAt F V x₀) ⟨x, w⟩).2 = inner ℂ v w

variable {F V} [UnitaryAtlas F V]

/-- The actual pointwise Hermitian product of continuous bundle sections is
continuous, proved in their unitary bundle charts. -/
theorem continuous_inner_sections {s t : ∀ x, V x}
    (hs : Continuous (fun x => TotalSpace.mk' F x (s x)))
    (ht : Continuous (fun x => TotalSpace.mk' F x (t x))) :
    Continuous (fun x => inner ℂ (s x) (t x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsc := (FiberBundle.continuousAt_section F x₀).mp hs.continuousAt
  have htc := (FiberBundle.continuousAt_section F x₀).mp ht.continuousAt
  apply (hsc.inner htc).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀)] with x hx
  exact (UnitaryAtlas.inner_trivializationAt x₀ x hx (s x) (t x)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The same actual smooth sections, tagged by their intended L2 measure.
Its algebra is inherited pointwise; its norm below is the integrated norm. -/
def SmoothL2 (_μ : Measure M) : Type _ := ContMDiffSection I F ∞ V

instance smoothL2AddCommGroup : AddCommGroup (SmoothL2 (F := F) (V := V) I μ) :=
  inferInstanceAs (AddCommGroup (ContMDiffSection I F ∞ V))

instance smoothL2ComplexModule : Module ℂ (SmoothL2 (F := F) (V := V) I μ) :=
  inferInstanceAs (Module ℂ (ContMDiffSection I F ∞ V))

/-- Forget the L2 norm tag, retaining the actual section. -/
def toSection (s : SmoothL2 (F := F) (V := V) I μ) : ContMDiffSection I F ∞ V := s

omit [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V] [μ.IsOpenPosMeasure] in
/-- Integrability is derived from actual continuous local coordinates and
compactness of the base. -/
theorem integrable_inner (s t : SmoothL2 (F := F) (V := V) I μ) :
    Integrable (fun x => inner ℂ (toSection I μ s x) (toSection I μ t x)) μ :=
  (continuous_inner_sections (toSection I μ s).contMDiff.continuous
    (toSection I μ t).contMDiff.continuous).integrable_of_hasCompactSupport 
      (HasCompactSupport.of_compactSpace _)

/-- The actual integrated Hermitian pairing on smooth sections. -/
def innerIntegral (s t : SmoothL2 (F := F) (V := V) I μ) : ℂ :=
  ∫ x, inner ℂ (toSection I μ s x) (toSection I μ t x) ∂μ

omit [IsScalarTower ℝ ℂ F]
  [VectorBundle ℂ F V] in
/-- Vanishing of the actual integral self-pairing forces the original smooth
section to vanish pointwise, using positivity on open sets. -/
theorem innerIntegral_self_eq_zero (s : SmoothL2 (F := F) (V := V) I μ)
    (h : innerIntegral I μ s s = 0) : s = 0 := by
  have hcont := RCLike.continuous_re.comp (continuous_inner_sections
    (toSection I μ s).contMDiff.continuous
    (toSection I μ s).contMDiff.continuous)
  have hint : Integrable (fun x => RCLike.re (inner ℂ (toSection I μ s x) (toSection I μ s x))) μ :=
    (integrable_inner I μ s s).re
  have hzero : ∫ x, RCLike.re (inner ℂ (toSection I μ s x) (toSection I μ s x)) ∂μ = 0 := by
    rw [integral_re (integrable_inner I μ s s)]
    exact congrArg RCLike.re h
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => inner_self_nonneg) hint).mp hzero
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae hcont continuous_const
  apply ContMDiffSection.ext
  intro x
  have hx := congrFun heq x
  exact inner_self_eq_zero.mp (norm_eq_zero.mp (by
    simpa only [inner_self_re_eq_norm, Pi.zero_apply] using hx))

/-- Positive definite integral Hermitian structure on the actual sections. -/
instance innerCore : InnerProductSpace.Core ℂ (SmoothL2 (F := F) (V := V) I μ) where
  inner := innerIntegral I μ
  conj_inner_symm s t := by
    simp only [innerIntegral, ← integral_conj, inner_conj_symm]
  re_inner_nonneg s := by
    change 0 ≤ RCLike.re (∫ x, inner ℂ (toSection I μ s x) (toSection I μ s x) ∂μ)
    rw [← integral_re (integrable_inner I μ s s)]
    exact integral_nonneg (fun _ => inner_self_nonneg)
  add_left s t u := by
    change (∫ x, inner ℂ (toSection I μ s x + toSection I μ t x) (toSection I μ u x) ∂μ) = _
    simp only [inner_add_left]
    exact integral_add (integrable_inner I μ s u) (integrable_inner I μ t u)
  smul_left s t z := by
    change (∫ x, inner ℂ (z • toSection I μ s x) (toSection I μ t x) ∂μ) = _
    simp only [inner_smul_left]
    exact integral_const_mul _ _
  definite := innerIntegral_self_eq_zero I μ

instance smoothL2NormedAddCommGroup : NormedAddCommGroup (SmoothL2 (F := F) (V := V) I μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance smoothL2InnerProductSpace : InnerProductSpace ℂ (SmoothL2 (F := F) (V := V) I μ) :=
  InnerProductSpace.ofCore _

/-- The complex Hilbert completion of the actual smooth-section L2 norm. -/
def L2Space : Type _ := UniformSpace.Completion (SmoothL2 (F := F) (V := V) I μ)

instance l2NormedAddCommGroup : NormedAddCommGroup (L2Space (F := F) (V := V) I μ) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (SmoothL2 (F := F) (V := V) I μ)))

instance l2InnerProductSpace : InnerProductSpace ℂ (L2Space (F := F) (V := V) I μ) :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion (SmoothL2 (F := F) (V := V) I μ)))

instance l2CompleteSpace : CompleteSpace (L2Space (F := F) (V := V) I μ) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (SmoothL2 (F := F) (V := V) I μ)))

/-- The original smooth sections enter their actual Hilbert completion by a
complex-linear isometry. -/
def smoothEmbedding : SmoothL2 (F := F) (V := V) I μ →ₗᵢ[ℂ] L2Space (F := F) (V := V) I μ :=
  UniformSpace.Completion.toComplₗᵢ

/-- The original pointwise smooth-section carrier is faithfully represented. -/
theorem smoothEmbedding_injective : Function.Injective (smoothEmbedding (F := F) (V := V) I μ) :=
  (smoothEmbedding (F := F) (V := V) I μ).injective

/-- The actual smooth-section image is dense in this completion. -/
theorem denseRange_smoothEmbedding : DenseRange (smoothEmbedding (F := F) (V := V) I μ) :=
  UniformSpace.Completion.denseRange_coe

/-- The norm in the completed Hilbert space is the actual integrated
pointwise Hermitian norm, not an unrelated chosen completion norm. -/
theorem norm_smoothEmbedding_sq (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖smoothEmbedding I μ s‖ ^ 2 = ∫ x, ‖toSection I μ s x‖ ^ 2 ∂μ := by
  rw [(smoothEmbedding I μ).norm_map, norm_sq_eq_re_inner (𝕜 := ℂ)]
  change RCLike.re (innerIntegral I μ s s) = _
  unfold innerIntegral
  rw [← integral_re (integrable_inner I μ s s)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => inner_self_eq_norm_sq _)

end IndexTheory.Index.HermitianSectionL2

end
