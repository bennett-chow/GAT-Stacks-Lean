import IndexTheory.Index.HermitianSectionL2Overlap

/-!
# Real smooth cutoffs on the original Hermitian section completion

The multiplier is constructed from actual smooth sections, bounded using the
integrated fiber norm, and extended to the same completion. Its adjoint law is
proved by density. No new measurable-section or weak-domain carrier is used.
-/
noncomputable section
namespace IndexTheory.Index.HermitianScalarMultiplier
open Bundle Filter Function MeasureTheory
open HermitianSectionL2
open scoped Bundle Manifold ContDiff Topology ComplexConjugate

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
        rw [smoothMultiplier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, mul_pow, RCLike.norm_ofReal]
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

theorem norm_multiplierL2_le (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x, |χ x| ≤ B) :
    ‖multiplierL2 (F := F) (V := V) I μ hχ‖ ≤ B := by
  apply LinearMap.opNorm_extendOfNorm_le (denseRange_smoothEmbedding I μ) hB
  intro s
  simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.norm_map] using norm_smoothMultiplier_le I μ hχ B hB hbound s

/-- Real cutoffs are self-adjoint for the actual integrated Hermitian pairing. -/
theorem inner_smoothMultiplier (s t : SmoothL2 (F := F) (V := V) I μ) :
    inner ℂ (smoothMultiplier I μ hχ s) t = inner ℂ s (smoothMultiplier I μ hχ t) := by
  change (∫ x, inner ℂ (toSection I μ (smoothMultiplier I μ hχ s) x) (toSection I μ t x) ∂μ) =
    ∫ x, inner ℂ (toSection I μ s x) (toSection I μ (smoothMultiplier I μ hχ t) x) ∂μ
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [smoothMultiplier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right]

/-- The self-adjoint cutoff law holds on the same completed L2 space. -/
theorem inner_multiplierL2 (u v : L2Space (F := F) (V := V) I μ) :
    inner ℂ (multiplierL2 I μ hχ u) v = inner ℂ u (multiplierL2 I μ hχ v) := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq ((multiplierL2 I μ hχ).continuous.inner continuous_const)
      (continuous_id.inner continuous_const))
  intro s
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (multiplierL2 I μ hχ).continuous))
  intro t
  simp only [id_eq, multiplierL2_smooth, (smoothEmbedding I μ).inner_map_map]
  exact inner_smoothMultiplier I μ hχ s t

/-- Finite smooth partitions reconstruct the same completed section exactly. -/
theorem sum_multiplierL2 {J : Type*} [Fintype J]
    (ρ : J → M → ℝ) (hρ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ j))
    (hsum : ∀ x, ∑ j, ρ j x = 1)
    (u : L2Space (F := F) (V := V) I μ) :
    ∑ j, multiplierL2 I μ (hρ j) u = u := by
  classical
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq (continuous_finsetSum _ (fun j _ => (multiplierL2 I μ (hρ j)).continuous))
      continuous_id)
  intro s
  simp only [id_eq, multiplierL2_smooth, ← map_sum]
  congr 1
  apply ContMDiffSection.ext
  intro x
  let ev : SmoothL2 (F := F) (V := V) I μ →ₗ[ℂ] V x :=
    { toFun := fun t => toSection I μ t x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (∑ j, smoothMultiplier I μ (hρ j) s) = ev s
  rw [map_sum]
  change (∑ j, ρ j x • toSection I μ s x) = toSection I μ s x
  rw [← Finset.sum_smul, hsum, one_smul]

variable [CompleteSpace F] [SecondCountableTopology F]
open HermitianSectionLocalL2 HermitianSectionL2Overlap

/-- Every original local L2 representative transforms by the literal cutoff. -/
theorem localL2_multiplierL2_ae (b : M) (u : L2Space (F := F) (V := V) I μ) :
    localL2 I μ b (multiplierL2 I μ hχ u) =ᵐ[μ]
      (fun x => χ x • localL2 I μ b u x) := by
  obtain ⟨B, hB⟩ := (isCompact_range hχ.continuous.abs).bddAbove
  let A : M → F →L[ℂ] F := fun x => χ x • ContinuousLinearMap.id ℂ F
  have hA : AEStronglyMeasurable A μ :=
    hχ.continuous.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ max B 0 := Filter.Eventually.of_forall fun x => by
    calc
      ‖A x‖ ≤ |χ x| * 1 := by
        exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _))
      _ ≤ max B 0 := by simpa only [mul_one] using (hB (Set.mem_range_self x)).trans (le_max_left _ _)
  let T := multiplierCLM A hA (max B 0) hbound
  have heq : localL2 I μ b (multiplierL2 I μ hχ u) = T (localL2 I μ b u) := by
    apply isClosed_property (denseRange_smoothEmbedding I μ)
      (isClosed_eq ((localL2 I μ b).continuous.comp (multiplierL2 I μ hχ).continuous)
        (T.continuous.comp (localL2 I μ b).continuous))
    intro s
    simp only [Function.comp_apply]
    rw [multiplierL2_smooth, localL2_smoothEmbedding, localL2_smoothEmbedding]
    apply Lp.ext
    filter_upwards [(coordinates_memLp I μ b (smoothMultiplier I μ hχ s)).coeFn_toLp,
      multiplierCLM_ae A hA (max B 0) hbound (smoothCoordinates I μ b s),
      (coordinates_memLp I μ b s).coeFn_toLp] with x hleft hright hs
    change ((coordinates_memLp I μ b (smoothMultiplier I μ hχ s)).toLp _) x = _
    rw [hleft, hright]
    change coordinates I μ b (smoothMultiplier I μ hχ s) x =
      χ x • (((coordinates_memLp I μ b s).toLp _) x)
    rw [hs]
    simp only [coordinates, smoothMultiplier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [heq]
  exact multiplierCLM_ae A hA (max B 0) hbound _

end IndexTheory.Index.HermitianScalarMultiplier
