import Continuation.SpinCCompatibility.Donor.HermitianSectionL2
import Mathlib.Analysis.Normed.Operator.Extend

/-! Selected exact donor scalar multiplier through its smooth restriction law.
No local-L2 overlap infrastructure or new completed carrier is imported. -/
noncomputable section
namespace IndexTheory.Index.HermitianScalarMultiplier
open Bundle Filter Function MeasureTheory
open HermitianSectionL2
open scoped Bundle Manifold ContDiff Topology ComplexConjugate
open scoped IndexTheory.Index.ComplexSmoothSections

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)

/-- Pointwise multiplication by a real smooth function on the original smooth carrier. -/
def smoothMultiplier : SmoothL2 (F := F) (V := V) I μ →ₗ[ℂ]
    SmoothL2 (F := F) (V := V) I μ where
  toFun s := ⟨fun x => χ x • toSection I μ s x, hχ.smul_section (toSection I μ s).contMDiff⟩
  map_add' s t := by
    apply ContMDiffSection.ext
    intro x
    exact smul_add (χ x) _ _
  map_smul' z s := by
    apply ContMDiffSection.ext
    intro x
    exact smul_comm (χ x) z _

omit [UnitaryAtlas F V] [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
@[simp] theorem smoothMultiplier_apply (s : SmoothL2 (F := F) (V := V) I μ) (x : M) :
    toSection I μ (smoothMultiplier I μ hχ s) x = χ x • toSection I μ s x := rfl

/-- The bound is derived from the actual integral norm. -/
theorem norm_smoothMultiplier_le (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x, |χ x| ≤ B)
    (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖smoothMultiplier I μ hχ s‖ ≤ B * ‖s‖ := by
  have hs : Integrable (fun x => ‖toSection I μ s x‖ ^ 2) μ := by
    simpa only [inner_self_eq_norm_sq] using (integrable_inner I μ s s).re
  have ht : Integrable (fun x => ‖toSection I μ (smoothMultiplier I μ hχ s) x‖ ^ 2) μ := by
    simpa only [inner_self_eq_norm_sq] using
      (integrable_inner I μ (smoothMultiplier I μ hχ s) (smoothMultiplier I μ hχ s)).re
  have hi := integral_mono_ae ht (hs.const_mul (B ^ 2))
    (Filter.Eventually.of_forall fun x => show
      ‖toSection I μ (smoothMultiplier I μ hχ s) x‖ ^ 2 ≤ B ^ 2 * ‖toSection I μ s x‖ ^ 2 from by
        rw [smoothMultiplier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul,
          mul_pow, RCLike.norm_ofReal]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2) (sq_nonneg _))
  rw [integral_const_mul, ← norm_smoothEmbedding_sq, ← norm_smoothEmbedding_sq,
    (smoothEmbedding I μ).norm_map, (smoothEmbedding I μ).norm_map] at hi
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
    (by simpa only [mul_pow] using hi)

/-- Compactness supplies a uniform bound without an extra analytic premise. -/
theorem exists_uniform_smoothMultiplier_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : SmoothL2 (F := F) (V := V) I μ,
      ‖smoothMultiplier I μ hχ s‖ ≤ B * ‖s‖ := by
  obtain ⟨B, hB⟩ := (isCompact_range hχ.continuous.abs).bddAbove
  exact ⟨max B 0, le_max_right _ _, norm_smoothMultiplier_le I μ hχ _
    (le_max_right _ _) (fun x => (hB (Set.mem_range_self x)).trans (le_max_left _ _))⟩

/-- The actual cutoff on the original complex Hilbert completion. -/
def multiplierL2 : L2Space (F := F) (V := V) I μ →L[ℂ] L2Space (F := F) (V := V) I μ :=
  ((smoothEmbedding I μ).toLinearMap.comp (smoothMultiplier I μ hχ)).extendOfNorm
    (smoothEmbedding I μ).toLinearMap

@[simp] theorem multiplierL2_smooth (s : SmoothL2 (F := F) (V := V) I μ) :
    multiplierL2 I μ hχ (smoothEmbedding I μ s) =
      smoothEmbedding I μ (smoothMultiplier I μ hχ s) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_smoothMultiplier_bound (F := F) (V := V) I μ hχ
  apply LinearMap.extendOfNorm_eq (denseRange_smoothEmbedding I μ)
  exact ⟨B, fun t => by simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.norm_map] using hB t⟩

end IndexTheory.Index.HermitianScalarMultiplier
