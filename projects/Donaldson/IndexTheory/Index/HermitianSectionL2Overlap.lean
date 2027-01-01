import IndexTheory.Index.HermitianSectionLocalL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual overlap compatibility of completed Hermitian L2 sections

The original unitary chart changes give measurable norm-preserving operator
fields, extended by the identity outside their overlap. Multiplication by
these fields is continuous on ordinary L2. Restricting the original completed
section's local representatives to the overlap gives the actual transition
law: first for smooth sections, then by density in the SAME completion.

This constructs neither a reconstruction from arbitrary compatible local
data nor a Euclidean chart-pushforward measure. No weak regularity is claimed.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace IndexTheory.Index.HermitianSectionL2Overlap

section Multiplier
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (A : α → E →L[ℂ] F) (hA : AEStronglyMeasurable A μ)
  (B : ℝ) (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B)

include hA hB in
/-- A measurable uniformly bounded field acts on actual L2 classes. -/
lemma multiplier_memLp (f : Lp E 2 μ) : MemLp (fun x => A x (f x)) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [hB] with x hx
    exact (A x).le_opNorm (f x) |>.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication by the supplied actual operator field, as a complex-linear map. -/
def multiplier : Lp E 2 μ →ₗ[ℂ] Lp F 2 μ where
  toFun f := (multiplier_memLp A hA B hB f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(multiplier_memLp A hA B hB (f + g)).coeFn_toLp,
      (multiplier_memLp A hA B hB f).coeFn_toLp,
      (multiplier_memLp A hA B hB g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((multiplier_memLp A hA B hB f).toLp _)
        ((multiplier_memLp A hA B hB g).toLp _)] with x hfg hf hg hsum hresult
    rw [hresult, Pi.add_apply, hfg, hf, hg, hsum, Pi.add_apply, map_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [(multiplier_memLp A hA B hB (z • f)).coeFn_toLp,
      (multiplier_memLp A hA B hB f).coeFn_toLp,
      Lp.coeFn_smul z f,
      Lp.coeFn_smul z ((multiplier_memLp A hA B hB f).toLp _)] with x hzf hf hsmul hresult
    simp only [RingHom.id_apply]
    rw [hresult, Pi.smul_apply, hzf, hf, hsmul, Pi.smul_apply, map_smul]

/-- The operator-field bound gives the corresponding actual L2 bound. -/
lemma multiplier_norm_le (f : Lp E 2 μ) : ‖multiplier A hA B hB f‖ ≤ B * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(multiplier_memLp A hA B hB f).coeFn_toLp, hB] with x hx hbx
  change ‖((multiplier_memLp A hA B hB f).toLp _) x‖ ≤ _
  rw [hx]
  exact (A x).le_opNorm (f x) |>.trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))

/-- The bounded field multiplier on ordinary L2, with continuity proved. -/
def multiplierCLM : Lp E 2 μ →L[ℂ] Lp F 2 μ :=
  (multiplier A hA B hB).mkContinuous B (multiplier_norm_le A hA B hB)

/-- The multiplier has its expected almost-everywhere representative. -/
lemma multiplierCLM_ae (f : Lp E 2 μ) :
    multiplierCLM A hA B hB f =ᵐ[μ] (fun x => A x (f x)) :=
  (multiplier_memLp A hA B hB f).coeFn_toLp

end Multiplier



open Bundle Set
open HermitianSectionL2 HermitianSectionLocalL2
open scoped Manifold ContDiff

section Charts
variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  [VectorBundle ℂ F V]

/-- The overlap of two original selected unitary bundle charts. -/
def chartOverlap (x₀ x₁ : M) : Set M :=
  (trivializationAt F V x₀).baseSet ∩ (trivializationAt F V x₁).baseSet

/-- The actual coordinate change from the first chart to the second, using its canonical identity extension outside their intersection. -/
def chartTransition (x₀ x₁ : M) (x : M) : F →L[ℂ] F :=
  (trivializationAt F V x₀).coordChangeL ℂ (trivializationAt F V x₁) x

omit [UnitaryAtlas F V] in
/-- The canonical coordinate change is the identity off the overlap. -/
lemma chartTransition_eq_id_of_notMem (x₀ x₁ x : M)
    (hx : x ∉ chartOverlap (F := F) (V := V) x₀ x₁) :
    chartTransition (F := F) (V := V) x₀ x₁ x = ContinuousLinearMap.id ℂ F := by
  classical
  ext v
  change (Trivialization.coordChangeL ℂ _ _ x) v = v
  simp only [Trivialization.coordChangeL, chartOverlap] at hx ⊢
  simp [hx]

/-- Actual unitary chart changes preserve the fiber norm everywhere, including their canonical identity extension. -/
lemma norm_chartTransition_apply (x₀ x₁ x : M) (v : F) :
    ‖chartTransition (F := F) (V := V) x₀ x₁ x v‖ = ‖v‖ := by
  classical
  by_cases hx : x ∈ chartOverlap (F := F) (V := V) x₀ x₁
  · change ‖((trivializationAt F V x₀).coordChangeL ℂ
      (trivializationAt F V x₁) x) v‖ = _
    rw [Trivialization.coordChangeL_apply _ _ hx,
      norm_trivializationAt x₁ x hx.2]
    have he := (trivializationAt F V x₀).linearMapAt_symm (R := ℂ) hx.1 v
    rw [(trivializationAt F V x₀).coe_linearMapAt_of_mem (R := ℂ) hx.1] at he
    rw [← norm_trivializationAt x₀ x hx.1]
    exact congrArg norm he
  · rw [chartTransition_eq_id_of_notMem x₀ x₁ x hx]
    rfl

/-- Unitarity of the original charts supplies a uniform operator bound. -/
lemma norm_chartTransition_le (x₀ x₁ x : M) :
    ‖chartTransition (F := F) (V := V) x₀ x₁ x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [norm_chartTransition_apply, one_mul]

omit [UnitaryAtlas F V] in
/-- The coordinate change transports the same original fiber vector. -/
lemma chartTransition_linearMapAt (x₀ x₁ x : M)
    (hx : x ∈ chartOverlap (F := F) (V := V) x₀ x₁) (v : V x) :
    chartTransition (F := F) (V := V) x₀ x₁ x
      ((trivializationAt F V x₀).linearMapAt ℂ x v) =
        (trivializationAt F V x₁).linearMapAt ℂ x v := by
  change ((trivializationAt F V x₀).coordChangeL ℂ (trivializationAt F V x₁) x)
    ((trivializationAt F V x₀).linearMapAt ℂ x v) = _
  rw [Trivialization.coordChangeL_apply _ _ hx,
    Trivialization.symm_linearMapAt _ hx.1,
    (trivializationAt F V x₁).coe_linearMapAt_of_mem (R := ℂ) hx.2]

variable [MeasurableSpace M] [BorelSpace M]
private local instance : MeasurableSpace (F →L[ℂ] F) := borel (F →L[ℂ] F)
private local instance : BorelSpace (F →L[ℂ] F) := ⟨rfl⟩

omit [UnitaryAtlas F V] in
/-- The actual transition is measurable from continuity on the open overlap and its identity value outside; no global continuity is asserted. -/
lemma chartTransition_measurable (x₀ x₁ : M) :
    Measurable (chartTransition (F := F) (V := V) x₀ x₁) := by
  classical
  have hc : ContinuousOn (chartTransition (F := F) (V := V) x₀ x₁)
      (chartOverlap (F := F) (V := V) x₀ x₁) :=
    continuousOn_coordChange ℂ (trivializationAt F V x₀) (trivializationAt F V x₁)
  have hm := hc.measurable_piecewise
    (continuousOn_const (c := ContinuousLinearMap.id ℂ F))
    ((trivializationAt F V x₀).open_baseSet.inter
      (trivializationAt F V x₁).open_baseSet).measurableSet
  convert hm using 1
  ext x
  by_cases hx : x ∈ chartOverlap (F := F) (V := V) x₀ x₁
  · simp only [Set.piecewise, ite_eq_left hx]
  · simp only [Set.piecewise, ite_eq_right hx, chartTransition_eq_id_of_notMem x₀ x₁ x hx]

variable [FiniteDimensional ℂ F] [SecondCountableTopology F]

omit [UnitaryAtlas F V] in
/-- Finite fiber dimension supplies strong measurability of the actual operator-valued transition field. -/
lemma chartTransition_aestronglyMeasurable (μ : Measure M) (x₀ x₁ : M) :
    AEStronglyMeasurable (chartTransition (F := F) (V := V) x₀ x₁) μ :=
  (chartTransition_measurable (F := F) (V := V) x₀ x₁).aestronglyMeasurable

/-- Actual transition multiplication on ordinary L2 for the SAME measure restricted to the original chart intersection. -/
def overlapMultiplier (μ : Measure M) (x₀ x₁ : M) :
    Lp F 2 (μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁)) →L[ℂ]
      Lp F 2 (μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁)) :=
  multiplierCLM (chartTransition (F := F) (V := V) x₀ x₁)
    (chartTransition_aestronglyMeasurable (F := F) (V := V) _ x₀ x₁) 1
      (Eventually.of_forall (norm_chartTransition_le (F := F) (V := V) x₀ x₁))

/-- Almost-everywhere action of the actual overlap multiplier. -/
lemma overlapMultiplier_ae (μ : Measure M) (x₀ x₁ : M)
    (f : Lp F 2 (μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁))) :
    overlapMultiplier (F := F) (V := V) μ x₀ x₁ f =ᵐ[
      μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁)]
        (fun x => chartTransition (F := F) (V := V) x₀ x₁ x (f x)) :=
  multiplierCLM_ae _ _ _ _ f

/-- Actual unitary transition multiplication is a contraction. -/
lemma overlapMultiplier_norm_le (μ : Measure M) (x₀ x₁ : M)
    (f : Lp F 2 (μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁))) :
    ‖overlapMultiplier (F := F) (V := V) μ x₀ x₁ f‖ ≤ ‖f‖ := by
  simpa only [overlapMultiplier, multiplierCLM, LinearMap.mkContinuous_apply, one_mul] using
    (multiplier_norm_le (chartTransition (F := F) (V := V) x₀ x₁)
      (chartTransition_aestronglyMeasurable (F := F) (V := V) _ x₀ x₁) 1
      (Eventually.of_forall (norm_chartTransition_le (F := F) (V := V) x₀ x₁)) f)

end Charts

section Completion
variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [SecondCountableTopology F] [FiniteDimensional ℂ F]

omit [μ.IsOpenPosMeasure] in
/-- Original smooth-section coordinates satisfy the actual overlap law in L2 restricted to the intersection. -/
lemma smoothCoordinates_overlap (x₀ x₁ : M)
    (s : SmoothL2 (F := F) (V := V) I μ) :
    LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)
      (smoothCoordinates I μ x₁ s) =
    overlapMultiplier (F := F) (V := V) μ x₀ x₁
      (LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)
        (smoothCoordinates I μ x₀ s)) := by
  apply Lp.ext
  have hset : MeasurableSet (chartOverlap (F := F) (V := V) x₀ x₁) :=
    ((trivializationAt F V x₀).open_baseSet.inter
      (trivializationAt F V x₁).open_baseSet).measurableSet
  filter_upwards [
    LpToLpRestrictCLM_coeFn ℂ (chartOverlap (F := F) (V := V) x₀ x₁)
      (smoothCoordinates I μ x₁ s),
    overlapMultiplier_ae (F := F) (V := V) μ x₀ x₁
      (LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)
        (smoothCoordinates I μ x₀ s)),
    LpToLpRestrictCLM_coeFn ℂ (chartOverlap (F := F) (V := V) x₀ x₁)
      (smoothCoordinates I μ x₀ s),
    ae_restrict_of_ae ((coordinates_memLp I μ x₀ s).coeFn_toLp),
    ae_restrict_of_ae ((coordinates_memLp I μ x₁ s).coeFn_toLp),
    ae_restrict_mem hset] with x hleft hright hrestrict hcoord₀ hcoord₁ hx
  rw [hleft, hright, hrestrict]
  change ((coordinates_memLp I μ x₁ s).toLp _) x =
    chartTransition (F := F) (V := V) x₀ x₁ x
      (((coordinates_memLp I μ x₀ s).toLp _) x)
  rw [hcoord₀, hcoord₁]
  exact (chartTransition_linearMapAt x₀ x₁ x hx (toSection I μ s x)).symm

variable [CompleteSpace F]

/-- Local representatives of the actual completed section satisfy the coordinate transition law, by density of the ORIGINAL smooth sections. -/
lemma localL2_overlap (x₀ x₁ : M) (s : L2Space (F := F) (V := V) I μ) :
    LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)
      (localL2 I μ x₁ s) =
    overlapMultiplier (F := F) (V := V) μ x₀ x₁
      (LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)
        (localL2 I μ x₀ s)) := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq
      ((LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)).continuous.comp
        (localL2 I μ x₁).continuous)
      ((overlapMultiplier (F := F) (V := V) μ x₀ x₁).continuous.comp
        ((LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)).continuous.comp
          (localL2 I μ x₀).continuous)))
  intro t
  simpa only [Function.comp_apply, localL2_smoothEmbedding] using smoothCoordinates_overlap I μ x₀ x₁ t

/-- The completed-section overlap law as an almost-everywhere equality of its original local L2 representatives on the restricted measure. -/
lemma localL2_overlap_ae (x₀ x₁ : M) (s : L2Space (F := F) (V := V) I μ) :
    localL2 I μ x₁ s =ᵐ[μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁)]
      (fun x => chartTransition (F := F) (V := V) x₀ x₁ x (localL2 I μ x₀ s x)) := by
  have h := localL2_overlap I μ x₀ x₁ s
  filter_upwards [
    LpToLpRestrictCLM_coeFn ℂ (chartOverlap (F := F) (V := V) x₀ x₁)
      (localL2 I μ x₁ s),
    overlapMultiplier_ae (F := F) (V := V) μ x₀ x₁
      (LpToLpRestrictCLM M F ℂ μ 2 (chartOverlap (F := F) (V := V) x₀ x₁)
        (localL2 I μ x₀ s)),
    LpToLpRestrictCLM_coeFn ℂ (chartOverlap (F := F) (V := V) x₀ x₁)
      (localL2 I μ x₀ s)] with x hleft hright hrestrict
  have hp := congrArg
    (fun f : Lp F 2 (μ.restrict (chartOverlap (F := F) (V := V) x₀ x₁)) => f x) h
  rw [hleft, hright, hrestrict] at hp
  exact hp

end Completion
end IndexTheory.Index.HermitianSectionL2Overlap
