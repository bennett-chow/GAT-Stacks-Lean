/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassVariation
import RicciFlow.Geometry.Metric.Family.CompactSlabGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Actual metric and volume variation of positive-excess energy -/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure

private theorem positive_square_deriv (z : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have he : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hz] with y hy
      simp only [max_eq_right (le_of_lt (show y < 0 from hy)), ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    simpa only [max_eq_right hz.le, mul_zero] using
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq he
  · rw [hasDerivAt_iff_tendsto_slope]
    have he : slope (fun y : ℝ => max y 0 ^ 2) 0 = fun y : ℝ => max y 0 := by
      funext y
      rw [slope_def_field]
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      by_cases hy : 0 ≤ y
      · rw [max_eq_left hy]
        by_cases hy0 : y = 0
        · simp [hy0]
        · field_simp
      · simp [max_eq_right (le_of_not_ge hy)]
    rw [he]
    simpa using ((continuous_id.max (continuous_const (y := (0 : ℝ)))).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  · have he : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 z] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hz] with y hy
      rw [max_eq_left hy.le]
    simpa [max_eq_left hz.le] using ((hasDerivAt_id z).pow 2).congr_of_eventuallyEq he

private theorem excess_density_bound {m a r s C : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hr : |r| ≤ C * m) (hs : |s| ≤ C) :
    |-2 * (max (Real.sqrt m - a) 0 / Real.sqrt m) * r -
      s * max (Real.sqrt m - a) 0 ^ 2| ≤ 3 * C * m := by
  let n := Real.sqrt m
  let b := max (n - a) 0
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hb : 0 ≤ b := le_max_right _ _
  have hbn : b ≤ n := max_le (by linarith) hn
  have hbs : b ^ 2 ≤ m := by nlinarith [Real.sq_sqrt hm]
  have hratio : 0 ≤ b / n ∧ b / n ≤ 1 := by
    refine ⟨div_nonneg hb hn, ?_⟩
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact (div_le_one (lt_of_le_of_ne hn (Ne.symm hn0))).mpr hbn
  change |-2 * (b / n) * r - s * b ^ 2| ≤ _
  calc
    _ ≤ |-2 * (b / n) * r| + |s * b ^ 2| := abs_sub _ _
    _ = 2 * (b / n) * |r| + |s| * b ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hratio.1, abs_of_nonneg (sq_nonneg b)]
      norm_num
    _ ≤ 2 * 1 * (C * m) + C * m := by
      gcongr
      exact hratio.2
    _ = 3 * C * m := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

private theorem actual_metric_deriv
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (S.family.metric s).inner x v w)
      (-2 * ricciTensor (S.family.metric t) x v w) t := by
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metricDerivAt S hS ⟨t, ht⟩ x v w

private theorem point_excess_deriv
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : M → ℝ) (hk0 : ∀ x, 0 ≤ k x)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    let n : ℝ → ℝ := fun s => Real.sqrt ((S.family.metric s).inner x (U x) (U x))
    HasDerivAt (fun s => max (n s - k x) 0 ^ 2)
      (-2 * (max (n t - k x) 0 / n t) *
        ricciTensor (S.family.metric t) x (U x) (U x)) t := by
  dsimp only
  by_cases hz : U x = 0
  · simpa [hz, max_eq_right (neg_nonpos.mpr (hk0 x))] using
      hasDerivAt_const t (0 : ℝ)
  · have hm := (S.family.metric t).pos x (U x) hz
    have hn : Real.sqrt ((S.family.metric t).inner x (U x) (U x)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hm)
    have hd := ((actual_metric_deriv S hS ht x (U x) (U x)).sqrt (ne_of_gt hm)).sub_const (k x)
    have h := (positive_square_deriv _).comp t hd
    apply h.congr_deriv
    field_simp

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original positive-excess energy has the actual Ricci and volume first variation. -/
theorem vector_positiveExcess_firstVariation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    (k : M → ℝ) (hk : Continuous k) (hk0 : ∀ x, 0 ≤ k x)
    {t : ℝ} (ht : t ∈ D.regular) :
    let n : ℝ → M → ℝ := fun s x =>
      Real.sqrt ((S.family.metric s).inner x (U x) (U x))
    let b : ℝ → M → ℝ := fun s x => max (n s x - k x) 0
    Integrable (fun x => -2 * (b t x / n t x) *
      ricciTensor (S.family.metric t) x (U x) (U x) -
      metricScalarAt (S.family.metric t) x * b t x ^ 2)
      (riemannianVolumeMeasure I M (S.family.metric t)) ∧
    HasDerivAt (fun s => ∫ x, b s x ^ 2
      ∂riemannianVolumeMeasure I M (S.family.metric s))
      (∫ x, -2 * (b t x / n t x) *
        ricciTensor (S.family.metric t) x (U x) (U x) -
        metricScalarAt (S.family.metric t) x * b t x ^ 2
        ∂riemannianVolumeMeasure I M (S.family.metric t)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := S.family.metric
  let q := g t
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let n : ℝ → M → ℝ := fun s x => Real.sqrt ((g s).inner x (U x) (U x))
  let b : ℝ → M → ℝ := fun s x => max (n s x - k x) 0
  let ρ : ℝ → M → ℝ := fun s x => riemannianVolumeDensity q (g s) x
  let d : ℝ → M → ℝ := fun s x => -2 * (b s x / n s x) *
    ricciTensor (g s) x (U x) (U x) - metricScalarAt (g s) x * b s x ^ 2
  let F : ℝ → M → ℝ := fun s x => ρ s x * b s x ^ 2
  let F' : ℝ → M → ℝ := fun s x => ρ s x * d s x
  change Integrable (d t) μ ∧ HasDerivAt (fun s => ∫ x, b s x ^ 2
    ∂riemannianVolumeMeasure I M (g s)) (∫ x, d t x ∂μ) t
  have hm : ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2 (U p.2) (U p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact (hS.smoothMetric.pairSmoothAt (D.regular_isOpen.mem_nhds hp.1)
      ![U, U]).continuousAt.continuousWithinAt
  have hn : ContinuousOn (fun p : ℝ × M => n p.1 p.2)
      (D.regular ×ˢ (univ : Set M)) := Real.continuous_sqrt.comp_continuousOn hm
  have hb : ContinuousOn (fun p : ℝ × M => b p.1 p.2)
      (D.regular ×ˢ (univ : Set M)) :=
    fun p hp => (hn p hp |>.sub ((hk.comp continuous_snd).continuousOn p hp)).max
      continuousWithinAt_const
  have hρ : ContinuousOn (fun p : ℝ × M => ρ p.1 p.2)
      (D.regular ×ˢ (univ : Set M)) :=
    (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn hS.smoothMetric q).continuousOn
  have hF : ContinuousOn (fun p : ℝ × M => F p.1 p.2)
      (D.regular ×ˢ (univ : Set M)) := hρ.mul (hb.pow 2)
  have slice {f : ℝ → M → ℝ}
      (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ univ))
      (s : ℝ) (hs : s ∈ D.regular) : Continuous (f s) := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hs, mem_univ _⟩)
  have hzero (s : ℝ) (x : M) (hx : x ∉ tsupport (U : ∀ x, TangentSpace I x)) :
      b s x = 0 := by
    have hz : U x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [b, n, hz, max_eq_right (neg_nonpos.mpr (hk0 x))]
  have hcs (s : ℝ) : HasCompactSupport (F s) :=
    HasCompactSupport.intro hU (fun x hx => by simp [F, hzero s x hx])
  have hdm : AEStronglyMeasurable (F' t) μ := by
    have hr := (slice (f := fun s x => ricciTensor (g s) x (U x) (U x))
      (hS.smoothMetric.ricciPair_continuousOn U U) t ht).measurable
    have hs := (slice (f := fun s x => metricScalarAt (g s) x)
      hS.smoothMetric.metricScalar_continuousOn t ht).measurable
    exact ((slice hρ t ht).measurable.mul
      ((measurable_const.mul
        ((slice hb t ht).measurable.div (slice hn t ht).measurable)).mul hr |>.sub
        (hs.mul ((slice hb t ht).measurable.pow_const 2)))).aestronglyMeasurable
  have hder (s : ℝ) (hs : s ∈ D.regular) (x : M) :
      HasDerivAt (fun r => F r x) (F' s x) s := by
    have hv := hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn q
      D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn Subset.rfl α i j) hs x
    rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g
      (actual_metric_deriv S hS hs) x] at hv
    have he := point_excess_deriv S hS U k hk0 hs x
    exact (hv.mul he).congr_deriv (by dsimp [F', d, ρ, b, n, g]; ring)
  obtain ⟨a, ha, haD⟩ := Metric.mem_nhds_iff.mp (D.regular_isOpen.mem_nhds ht)
  have hclosed : Metric.closedBall t (a / 2) ⊆ D.regular :=
    (Metric.closedBall_subset_ball (by linarith : a / 2 < a)).trans haD
  obtain ⟨C, hC, hbound⟩ := hS.smoothMetric.exists_compact_metric_curvature_bounds
    (isCompact_closedBall t (a / 2)) hclosed hU q
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨B, hB⟩ := hU.exists_bound_of_continuousOn
    (slice (f := fun s x => (g s).inner x (U x) (U x)) hm t ht).continuousOn
  let A := Real.sqrt (C ^ Module.finrank ℝ E) * (3 * C * (C * B))
  have hbnd : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t (a / 2),
      ‖F' s x‖ ≤ (tsupport (U : ∀ x, TangentSpace I x)).indicator (fun _ => A) x := by
    filter_upwards with x
    intro s hs
    by_cases hx : x ∈ tsupport (U : ∀ x, TangentSpace I x)
    · rw [indicator_of_mem hx]
      have hgeo := hbound s (Metric.ball_subset_closedBall hs) x hx
      have hρpos := le_of_lt (riemannianVolumeDensity_pos q (g s) x)
      have hρb := riemannianVolumeDensity_le_of_inner_le q (g s) hCpos x
        (fun v => (hgeo.1 v).2)
      have hd := excess_density_bound (metric_inner_self_nonneg (g s) x (U x))
        (hk0 x) hC0 (hgeo.2.1 (U x)) hgeo.2.2
      have hmass := (hgeo.1 (U x)).2
      have hqB : q.inner x (U x) (U x) ≤ B :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB x hx)
      change |ρ s x * d s x| ≤ A
      rw [abs_mul, abs_of_nonneg hρpos]
      calc
        _ ≤ Real.sqrt (C ^ Module.finrank ℝ E) * (3 * C * (g s).inner x (U x) (U x)) :=
          mul_le_mul hρb hd (abs_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ A := by
          dsimp [A]
          gcongr
          exact hmass.trans (mul_le_mul_of_nonneg_left hqB hC0)
    · simp [F', d, hzero s x hx, indicator_of_notMem hx]
  have hbi : Integrable ((tsupport (U : ∀ x, TangentSpace I x)).indicator (fun _ => A)) μ := by
    rw [integrable_indicator_iff hU.measurableSet]
    exact integrableOn_const hU.measure_lt_top.ne
  have hSp : ∀ᶠ s in 𝓝 t, s ∈ D.regular := D.regular_isOpen.mem_nhds ht
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := t)
    (Metric.ball_mem_nhds t (by linarith : 0 < a / 2))
    (hSp.mono fun s hs =>
      ((slice hF s hs).stronglyMeasurable_of_hasCompactSupport (hcs s)).aestronglyMeasurable)
    ((slice hF t ht).integrable_of_hasCompactSupport (hcs t)) hdm hbnd hbi
    (Eventually.of_forall fun x s hs => hder s (hclosed (Metric.ball_subset_closedBall hs)) x)
  have hdt : F' t = d t := by
    funext x
    simp only [F', ρ, q, riemannianVolumeDensity_self, one_mul]
  rw [hdt] at hd
  refine ⟨hd.1, ?_⟩
  have heq (s : ℝ) : (∫ x, b s x ^ 2 ∂riemannianVolumeMeasure I M (g s)) =
      ∫ x, F s x ∂μ := by
    simpa only [smul_eq_mul, F, ρ] using
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g s)
        (fun x => b s x ^ 2)
  simpa only [← heq] using hd.2

end DifferentialGeometry.PDE.RicciFlow
