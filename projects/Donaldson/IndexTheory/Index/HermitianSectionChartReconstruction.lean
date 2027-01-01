import IndexTheory.Index.HermitianSectionChartL2

/-!
# Uniform global L2 reconstruction from actual finite chart values

The pinned compact-support reverse measure comparison and an actual finite
smooth partition of unity give fixed positive chart constants controlling
the ORIGINAL global L2 norm by the Euclidean chart L2 norms. The constants
are uniform over all original smooth sections. The same inequality extends
to the SAME original L2 completion by density.

The proof uses actual unitary trivializations, actual cutoff support
inclusions and actual Euclidean pullbacks. It does not reconstruct all
measurable sections, assume a norm equivalence, or claim Rellich compactness.
-/

noncomputable section
namespace IndexTheory.Index.HermitianSectionChartReconstruction
open Bundle Filter Function MeasureTheory Set
open IndexTheory.Index HermitianSectionChartL2 HermitianSectionL2 HermitianSectionLocalL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopology F] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [I.Boundaryless]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reverse density comparison with ONE constant for every supported actual
smooth vector-valued chart function. -/
theorem exists_eLpNorm_le_pushed (g : SmoothRiemannianMetric I M)
    (a : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → F),
      ContMDiff I 𝓘(ℝ, F) ∞ u → tsupport u ⊆ K →
      eLpNorm u 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal C * eLpNorm (pushed I a u) 2 volume := by
  obtain ⟨C, hC, hb⟩ :=
    eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset
      (I := I) g a hK hKa (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u hu huK
  have hpm := (pushed_memLp I a hK hKa huK hu).aestronglyMeasurable
  have hus : tsupport (fun x => ‖u x‖) ⊆ K :=
    (tsupport_comp_subset (g := fun v : F => ‖v‖) (by simp) u).trans huK
  have hbound := hb hu.continuous.norm.measurable hus
  rw [← pushed_norm I a u] at hbound
  have hs : support (pushed I a u) ⊆ chartTargetEuclid (I := I) a := by
    intro y hy
    by_contra hn
    exact hy (pushed_apply_of_notMem I a u hn)
  rw [eLpNorm_norm _ hpm.restrict,
    eLpNorm_restrict_eq_of_support_subset hpm hs] at hbound
  rw [eLpNorm_norm _ hu.continuous.aestronglyMeasurable] at hbound
  exact hbound

section Bundle
variable [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]

private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

omit [FiniteDimensional ℝ E] [SecondCountableTopology F] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [I.Boundaryless] [ContMDiffVectorBundle ∞ F V I]
  [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem norm_cutoffCoordinates (b : M) {ρ : M → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (x : M) :
    ‖cutoffCoordinates I b ρ s x‖ = ρ x * ‖s x‖ := by
  by_cases hx : ρ x = 0
  · simp [cutoffCoordinates, hx]
  · have hxb := hρb (subset_tsupport ρ (show x ∈ support ρ from hx))
    change ‖ρ x • (trivializationAt F V b).linearMapAt ℂ x (s x)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ x),
      (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hxb,
      norm_trivializationAt b x hxb]


omit [FiniteDimensional ℝ E] [SecondCountableTopology F] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [I.Boundaryless] [ContMDiffVectorBundle ∞ F V I]
  [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem norm_eq_sum_cutoffCoordinates {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (b : J → M)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
    (s : ContMDiffSection I F ∞ V) (x : M) :
    ‖s x‖ = ∑ j, ‖cutoffCoordinates I (b j) (ρ j) s x‖ := by
  classical
  simp_rw [norm_cutoffCoordinates I _ (ρ.nonneg _) (hb _) s x]
  rw [← Finset.sum_mul]
  have hsum : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  rw [hsum, one_mul]

/-- A finite actual partition reconstructs the ORIGINAL global L2 norm
from actual Euclidean chart values, with fixed uniform constants. -/
theorem exists_smooth_norm_le_sum_chart (g : SmoothRiemannianMetric I M)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet) :
    ∃ C : J → ℝ, (∀ j, 0 < C j) ∧
      ∀ (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
        ‖s‖ ≤ ∑ j, C j * ‖smoothChartL2 I g (a j) (b j)
          (ρ j).contMDiff (ha j) (hb j) s‖ := by
  classical
  choose C hC hbound using fun j => exists_eLpNorm_le_pushed (F := F) I g (a j)
    (isClosed_tsupport (ρ j)).isCompact (ha j)
  refine ⟨C, hC, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u (j : J) := cutoffCoordinates I (b j) (ρ j) (toSection I μ s)
  have hu (j : J) : ContMDiff I 𝓘(ℝ, F) ∞ (u j) :=
    contMDiff_cutoffCoordinates I (b j) (ρ j).contMDiff (hb j) (toSection I μ s)
  have heq : (fun x => ‖toSection I μ s x‖) = ∑ j, fun x => ‖u j x‖ := by
    funext x
    simpa only [Finset.sum_apply] using
      norm_eq_sum_cutoffCoordinates I ρ b hb (toSection I μ s) x
  have he : eLpNorm (fun x => ‖toSection I μ s x‖) 2 μ ≤
      ∑ j, ENNReal.ofReal (C j) * eLpNorm (pushed I (a j) (u j)) 2 volume := by
    rw [heq]
    calc
      _ ≤ ∑ j, eLpNorm (fun x => ‖u j x‖) 2 μ := eLpNorm_sum_le (by norm_num)
      _ = ∑ j, eLpNorm (u j) 2 μ := by
        apply Finset.sum_congr rfl
        intro j _
        exact eLpNorm_norm _ (hu j).continuous.aestronglyMeasurable
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        exact hbound j (u j) (hu j)
          (cutoffCoordinates_tsupport I (b j) (ρ j) (toSection I μ s))
  have hmem (j : J) := chartCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have hfinite : (∑ j, ENNReal.ofReal (C j) *
      eLpNorm (pushed I (a j) (u j)) 2 volume) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro j _
    exact ENNReal.mul_ne_top (by simp) (hmem j).ne
  have ht := ENNReal.toReal_mono hfinite he
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hfinite)] at ht
  rw [smoothL2_norm_eq_eLpNorm_norm I μ s]
  simpa only [ENNReal.toReal_sum, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hC _).le, smoothChartL2, LinearMap.coe_mk,
    AddHom.coe_mk, Lp.norm_toLp, chartCoordinatesLinear, u, μ] using ht


/-- The SAME reverse estimate holds on the ORIGINAL completion by density.
No inverse into all measurable sections is constructed or assumed. -/
theorem exists_norm_le_sum_chart [CompleteSpace F] (g : SmoothRiemannianMetric I M)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet) :
    ∃ C : J → ℝ, (∀ j, 0 < C j) ∧
      ∀ (x : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)),
        ‖x‖ ≤ ∑ j, C j * ‖chartL2 I g (a j) (b j)
          (ρ j).contMDiff (ha j) (hb j) x‖ := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_smooth_norm_le_sum_chart I g ρ a b ha hb
  refine ⟨C, hC, ?_⟩
  intro x
  have hclosed : IsClosed {x : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) |
      ‖x‖ ≤ ∑ j, C j * ‖chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) x‖} :=
    isClosed_le continuous_norm (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)).continuous.norm)
  apply hclosed.closure_subset_iff.mpr ?_ (denseRange_smoothEmbedding I (riemannianVolumeMeasure I M g) x)
  rintro _ ⟨s, rfl⟩
  change ‖smoothEmbedding I (riemannianVolumeMeasure I M g) s‖ ≤ _
  simpa only [chartL2_smoothEmbedding, (smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map]
    using hbound s

end Bundle
end IndexTheory.Index.HermitianSectionChartReconstruction
