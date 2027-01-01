/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorExcessVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Time-integrated original positive-excess first variation -/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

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
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact-field variation is integrable in time and satisfies FTC. -/
theorem vector_positiveExcess_integral_variation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    (k : M → ℝ) (hk : Continuous k) (hk0 : ∀ x, 0 ≤ k x)
    {s t : ℝ} (hreg : uIcc s t ⊆ D.regular) :
    let n : ℝ → M → ℝ := fun r x =>
      Real.sqrt ((S.family.metric r).inner x (U x) (U x))
    let b : ℝ → M → ℝ := fun r x => max (n r x - k x) 0
    let Q : ℝ → ℝ := fun r =>
      ∫ x, -2 * (b r x / n r x) *
        ricciTensor (S.family.metric r) x (U x) (U x) -
        metricScalarAt (S.family.metric r) x * b r x ^ 2
        ∂riemannianVolumeMeasure I M (S.family.metric r)
    IntervalIntegrable Q volume s t ∧
      (∫ x, b t x ^ 2 ∂riemannianVolumeMeasure I M (S.family.metric t)) -
        (∫ x, b s x ^ 2 ∂riemannianVolumeMeasure I M (S.family.metric s)) =
          ∫ r in s..t, Q r := by
  intro n b Q
  let g := S.family.metric
  let q := g s
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let e : ℝ → ℝ := fun r => ∫ x, b r x ^ 2 ∂riemannianVolumeMeasure I M (g r)
  let d : ℝ → M → ℝ := fun r x => -2 * (b r x / n r x) *
    ricciTensor (g r) x (U x) (U x) - metricScalarAt (g r) x * b r x ^ 2
  let ρ : ℝ → M → ℝ := fun r x => riemannianVolumeDensity q (g r) x
  have hder (r : ℝ) (hr : r ∈ uIcc s t) : HasDerivAt e (Q r) r :=
    (vector_positiveExcess_firstVariation S hS U hU k hk hk0 (hreg hr)).2
  have hm : ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2 (U p.2) (U p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact (hS.smoothMetric.pairSmoothAt (D.regular_isOpen.mem_nhds hp.1)
      ![U, U]).continuousAt.continuousWithinAt
  have hq : Continuous (fun x => q.inner x (U x) (U x)) := by
    rw [← continuousOn_univ]
    exact hm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hreg left_mem_uIcc, mem_univ _⟩)
  obtain ⟨C, hC, hbound⟩ := hS.smoothMetric.exists_compact_metric_curvature_bounds
    isCompact_uIcc hreg hU q
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨B, hB⟩ := hU.exists_bound_of_continuousOn hq.continuousOn
  let A := Real.sqrt (C ^ Module.finrank ℝ E) * (3 * C * (C * B))
  let f : M → ℝ := (tsupport (U : ∀ x, TangentSpace I x)).indicator (fun _ => A)
  have hfi : Integrable f μ := by
    rw [integrable_indicator_iff hU.measurableSet]
    exact integrableOn_const hU.measure_lt_top.ne
  have hzero (r : ℝ) (x : M) (hx : x ∉ tsupport (U : ∀ x, TangentSpace I x)) :
      b r x = 0 := by
    have hz : U x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [b, n, hz, max_eq_right (neg_nonpos.mpr (hk0 x))]
  have hdom (r : ℝ) (hr : r ∈ uIcc s t) :
      ∀ᵐ x ∂μ, ‖ρ r x * d r x‖ ≤ f x := by
    filter_upwards with x
    by_cases hx : x ∈ tsupport (U : ∀ x, TangentSpace I x)
    · change |ρ r x * d r x| ≤ _
      change |ρ r x * d r x| ≤
        (tsupport (U : ∀ x, TangentSpace I x)).indicator (fun _ => A) x
      rw [indicator_of_mem hx, abs_mul,
        abs_of_nonneg (le_of_lt (riemannianVolumeDensity_pos q (g r) x))]
      have hgeo := hbound r hr x hx
      have hρb := riemannianVolumeDensity_le_of_inner_le q (g r) hCpos x
        (fun v => (hgeo.1 v).2)
      have hd := excess_density_bound (metric_inner_self_nonneg (g r) x (U x))
        (hk0 x) hC0 (hgeo.2.1 (U x)) hgeo.2.2
      have hqB : q.inner x (U x) (U x) ≤ B :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB x hx)
      calc
        _ ≤ Real.sqrt (C ^ Module.finrank ℝ E) * (3 * C * (g r).inner x (U x) (U x)) :=
          mul_le_mul hρb hd (abs_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ A := by
          dsimp [A]
          gcongr
          exact (hgeo.1 (U x)).2.trans (mul_le_mul_of_nonneg_left hqB hC0)
    · simp [f, d, hzero r x hx, indicator_of_notMem hx]
  have hQb (r : ℝ) (hr : r ∈ uIcc s t) : ‖Q r‖ ≤ ∫ x, f x ∂μ := by
    have he : Q r = ∫ x, ρ r x * d r x ∂μ := by
      simpa only [smul_eq_mul, Q, d, ρ] using
        integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) (d r)
    rw [he]
    exact norm_integral_le_of_norm_le hfi (hdom r hr)
  have hi : IntegrableOn (deriv e) (uIcc s t) := by
    apply IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
      (stronglyMeasurable_deriv e).aestronglyMeasurable (∫ x, f x ∂μ)
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with r hr
    rw [(hder r hr).deriv]
    exact hQb r hr
  have hQi : IntervalIntegrable Q volume s t := by
    rw [intervalIntegrable_iff']
    exact hi.congr_fun (fun r hr => (hder r hr).deriv) measurableSet_uIcc
  exact ⟨hQi, (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hQi).symm⟩

end DifferentialGeometry.PDE.RicciFlow
