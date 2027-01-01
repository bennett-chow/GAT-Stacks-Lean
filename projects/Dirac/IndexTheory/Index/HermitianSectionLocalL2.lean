import IndexTheory.Index.HermitianSectionL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Local measurable representatives of the actual Hermitian L2 completion

Actual unitary chart coordinates, extended by zero outside the chart, define
contractions into ordinary `Lp F 2 μ`. Extending these maps from the ORIGINAL
smooth-section norm gives local measurable representatives of every completed
section. A finite-cover norm estimate proves that they jointly detect the
original element. The completion inner product against a smooth test supported
in one chart is exactly its ordinary local L2 pairing.

No global pointwise representative, overlap-compatible reconstruction,
surjectivity onto all measurable sections, or weak elliptic regularity is
claimed. These are bounded local bridges for those later analytic arguments.
-/

noncomputable section
namespace IndexTheory.Index.HermitianSectionLocalL2
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
open HermitianSectionL2

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]

lemma norm_trivializationAt (x₀ x : M) (hx : x ∈ (trivializationAt F V x₀).baseSet) (v : V x) :
    ‖((trivializationAt F V x₀) ⟨x,v⟩).2‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg RCLike.re (UnitaryAtlas.inner_trivializationAt x₀ x hx v v)

lemma continuous_norm_section {s : ∀ x, V x}
    (hs : Continuous (fun x => TotalSpace.mk' F x (s x))) :
    Continuous (fun x => ‖s x‖) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsc := (FiberBundle.continuousAt_section F x₀).mp hs.continuousAt
  apply hsc.norm.congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀)] with x hx
  exact (norm_trivializationAt x₀ x hx (s x)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [SecondCountableTopology F]

def coordinates (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) (x : M) : F :=
  (trivializationAt F V x₀).linearMapAt ℂ x (toSection I μ s x)

omit [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [SecondCountableTopology F] in
lemma coordinates_norm_le (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) (x : M) :
    ‖coordinates I μ x₀ s x‖ ≤ ‖toSection I μ s x‖ := by
  classical
  unfold coordinates
  rw [Trivialization.linearMapAt_apply]
  split_ifs with hx
  · exact le_of_eq (norm_trivializationAt x₀ x hx _)
  · simp

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

omit [UnitaryAtlas F V] [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [SecondCountableTopology F] in
lemma coordinates_measurable (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) : Measurable (coordinates I μ x₀ s) := by
  classical
  let e := trivializationAt F V x₀
  have hc : ContinuousOn (fun x => (e ⟨x,toSection I μ s x⟩).2) e.baseSet :=
    (e.continuousOn.comp (toSection I μ s).contMDiff.continuous.continuousOn
      (fun _ hx => e.mem_source.mpr hx)).snd
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0 : F))) e.open_baseSet.measurableSet
  convert hm using 1
  ext x
  simp only [coordinates, Trivialization.linearMapAt_apply, Set.piecewise, e]

omit [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [μ.IsOpenPosMeasure] in
lemma coordinates_memLp (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) : MemLp (coordinates I μ x₀ s) 2 μ := by
  have hn : MemLp (fun x => ‖toSection I μ s x‖) 2 μ :=
    (continuous_norm_section (toSection I μ s).contMDiff.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact hn.mono' (coordinates_measurable I μ x₀ s).aestronglyMeasurable
    (Eventually.of_forall (coordinates_norm_le I μ x₀ s))

def smoothCoordinates (x₀ : M) : SmoothL2 (F := F) (V := V) I μ →ₗ[ℂ] Lp F 2 μ where
  toFun s := (coordinates_memLp I μ x₀ s).toLp (coordinates I μ x₀ s)
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(coordinates_memLp I μ x₀ (s + t)).coeFn_toLp,
      (coordinates_memLp I μ x₀ s).coeFn_toLp,
      (coordinates_memLp I μ x₀ t).coeFn_toLp,
      Lp.coeFn_add ((coordinates_memLp I μ x₀ s).toLp _) ((coordinates_memLp I μ x₀ t).toLp _)]
      with x hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact (trivializationAt F V x₀).linearMapAt ℂ x |>.map_add _ _
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(coordinates_memLp I μ x₀ (z • s)).coeFn_toLp,
      (coordinates_memLp I μ x₀ s).coeFn_toLp,
      Lp.coeFn_smul z ((coordinates_memLp I μ x₀ s).toLp _)] with x hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact (trivializationAt F V x₀).linearMapAt ℂ x |>.map_smul z _

omit [μ.IsOpenPosMeasure] in
lemma smoothCoordinates_norm_sq (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖smoothCoordinates I μ x₀ s‖ ^ 2 = ∫ x, ‖coordinates I μ x₀ s x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (smoothCoordinates I μ x₀ s) (smoothCoordinates I μ x₀ s))]
  apply integral_congr_ae
  filter_upwards [(coordinates_memLp I μ x₀ s).coeFn_toLp] with x hx
  change RCLike.re (inner ℂ (((coordinates_memLp I μ x₀ s).toLp _) x)
    (((coordinates_memLp I μ x₀ s).toLp _) x)) = _
  rw [hx, inner_self_eq_norm_sq]

lemma smoothCoordinates_norm_le (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖smoothCoordinates I μ x₀ s‖ ≤ ‖s‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [smoothCoordinates_norm_sq]
  have heq := norm_smoothEmbedding_sq I μ s
  rw [(smoothEmbedding I μ).norm_map] at heq
  rw [heq]
  apply integral_mono ((coordinates_memLp I μ x₀ s).integrable_norm_pow (by decide))
    ((continuous_norm_section (toSection I μ s).contMDiff.continuous).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (coordinates_norm_le I μ x₀ s x) 2

def smoothCoordinatesCLM (x₀ : M) : SmoothL2 (F := F) (V := V) I μ →L[ℂ] Lp F 2 μ :=
  (smoothCoordinates I μ x₀).mkContinuous 1 (by
    intro s
    simpa using smoothCoordinates_norm_le I μ x₀ s)

variable [CompleteSpace F]

/-- The actual coordinate restriction of a completed section, zero outside
this unitary chart, as an ordinary measurable L2 equivalence class. -/
def localL2 (x₀ : M) : L2Space (F := F) (V := V) I μ →L[ℂ] Lp F 2 μ :=
  (smoothCoordinatesCLM I μ x₀).fromCompletion

lemma localL2_smoothEmbedding (x₀ : M) (s : SmoothL2 (F := F) (V := V) I μ) :
    localL2 I μ x₀ (smoothEmbedding I μ s) = smoothCoordinates I μ x₀ s :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

lemma localL2_norm_le (x₀ : M) (s : L2Space (F := F) (V := V) I μ) :
    ‖localL2 I μ x₀ s‖ ≤ ‖s‖ := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_le (localL2 I μ x₀).continuous.norm continuous_norm)
  intro t
  rw [localL2_smoothEmbedding, (smoothEmbedding I μ).norm_map]
  exact smoothCoordinates_norm_le I μ x₀ t

omit [CompleteSpace F] in
lemma smooth_norm_le_chart_sum (u : Finset M)
    (hu : ∀ x, ∃ x₀ ∈ u, x ∈ (trivializationAt F V x₀).baseSet)
    (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖s‖ ^ 2 ≤ ∑ x₀ ∈ u, ‖smoothCoordinates I μ x₀ s‖ ^ 2 := by
  classical
  have heq := norm_smoothEmbedding_sq I μ s
  rw [(smoothEmbedding I μ).norm_map] at heq
  rw [heq]
  simp_rw [smoothCoordinates_norm_sq]
  rw [← integral_finsetSum u (fun x₀ _ =>
    (coordinates_memLp I μ x₀ s).integrable_norm_pow (by decide))]
  apply integral_mono
    ((continuous_norm_section (toSection I μ s).contMDiff.continuous).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_finsetSum u (fun x₀ _ =>
      (coordinates_memLp I μ x₀ s).integrable_norm_pow (by decide)))
  intro x
  obtain ⟨x₀,hmem,hx⟩ := hu x
  have hn : ‖coordinates I μ x₀ s x‖ = ‖toSection I μ s x‖ := by
    unfold coordinates
    rw [(trivializationAt F V x₀).coe_linearMapAt_of_mem (R := ℂ) hx]
    exact norm_trivializationAt x₀ x hx _
  change ‖toSection I μ s x‖ ^ 2 ≤ ∑ i ∈ u, ‖coordinates I μ i s x‖ ^ 2
  rw [← hn]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (‖coordinates I μ i s x‖)) hmem

lemma norm_le_localL2_sum (u : Finset M)
    (hu : ∀ x, ∃ x₀ ∈ u, x ∈ (trivializationAt F V x₀).baseSet)
    (s : L2Space (F := F) (V := V) I μ) :
    ‖s‖ ^ 2 ≤ ∑ x₀ ∈ u, ‖localL2 I μ x₀ s‖ ^ 2 := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_le (continuous_norm.pow 2)
      (continuous_finsetSum u (fun x₀ _ => (localL2 I μ x₀).continuous.norm.pow 2)))
  intro t
  simpa only [Pi.pow_apply, localL2_smoothEmbedding, LinearIsometry.norm_map]
    using smooth_norm_le_chart_sum I μ u hu t

/-- Local measurable representatives detect every element of the actual
completion; no arbitrary pointwise representative is assumed. -/
lemma eq_zero_of_localL2_eq_zero (s : L2Space (F := F) (V := V) I μ)
    (hs : ∀ x₀, localL2 I μ x₀ s = 0) : s = 0 := by
  classical
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover
    (fun x₀ : M => (trivializationAt F V x₀).baseSet)
    (fun x₀ => (trivializationAt F V x₀).open_baseSet)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F V x⟩)
  have hcover : ∀ x, ∃ x₀ ∈ u, x ∈ (trivializationAt F V x₀).baseSet := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ x))
    obtain ⟨him, hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, him, hx⟩
  have h := norm_le_localL2_sum I μ u hcover s
  simp only [hs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  have hz : ‖s‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

lemma localL2_joint_injective : Function.Injective
    (fun s : L2Space (F := F) (V := V) I μ => fun x₀ : M => localL2 I μ x₀ s) := by
  intro s t h
  apply sub_eq_zero.mp
  apply eq_zero_of_localL2_eq_zero I μ
  intro x₀
  have hx : localL2 I μ x₀ s = localL2 I μ x₀ t := congrFun h x₀
  rw [map_sub, hx, sub_self]

omit [CompleteSpace F] in
lemma inner_smoothCoordinates_of_supported (x₀ : M)
    (t s : SmoothL2 (F := F) (V := V) I μ)
    (ht : ∀ x, x ∉ (trivializationAt F V x₀).baseSet → toSection I μ t x = 0) :
    inner ℂ t s = inner ℂ (smoothCoordinates I μ x₀ t) (smoothCoordinates I μ x₀ s) := by
  rw [L2.inner_def]
  change (∫ x, inner ℂ (toSection I μ t x) (toSection I μ s x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [(coordinates_memLp I μ x₀ t).coeFn_toLp,
    (coordinates_memLp I μ x₀ s).coeFn_toLp] with x htx hsx
  change inner ℂ (toSection I μ t x) (toSection I μ s x) =
    inner ℂ (((coordinates_memLp I μ x₀ t).toLp _) x)
      (((coordinates_memLp I μ x₀ s).toLp _) x)
  rw [htx, hsx]
  classical
  by_cases hx : x ∈ (trivializationAt F V x₀).baseSet
  · simp only [coordinates, Trivialization.linearMapAt_apply, ite_eq_left hx]
    exact (UnitaryAtlas.inner_trivializationAt x₀ x hx _ _).symm
  · simp only [ht x hx, inner_zero_left, coordinates,
      Trivialization.linearMapAt_apply, ite_eq_right hx]

/-- Exact Hilbert pairing against a smooth test supported in one chart is
computed by the ordinary local measurable representatives. -/
lemma inner_localL2_of_supported (x₀ : M) (s : L2Space (F := F) (V := V) I μ)
    (t : SmoothL2 (F := F) (V := V) I μ)
    (ht : ∀ x, x ∉ (trivializationAt F V x₀).baseSet → toSection I μ t x = 0) :
    inner ℂ (smoothEmbedding I μ t) s =
      inner ℂ (smoothCoordinates I μ x₀ t) (localL2 I μ x₀ s) := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (localL2 I μ x₀).continuous))
  intro u
  simp only [id_eq]
  rw [(smoothEmbedding I μ).inner_map_map, localL2_smoothEmbedding]
  exact inner_smoothCoordinates_of_supported I μ x₀ t u ht

end IndexTheory.Index.HermitianSectionLocalL2
