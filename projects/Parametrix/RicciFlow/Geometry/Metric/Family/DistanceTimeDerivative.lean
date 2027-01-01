/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Geometry.Metric.Family.Comparison
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import RicciFlow.Analysis.Calculus.ExponentialComparisonDerivative

/-! # Quadratic fixed-point time bounds for actual squared Riemannian distance -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Actual joint metric smoothness gives one uniform relative quadratic
time-derivative bound on every compact time set in its open domain. -/
theorem exists_quadratic_metric_time_derivative_bound
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ C ≥ 0, ∀ t ∈ K, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivAt (fun s => (g s).inner x v v) d t ∧
        |d| ≤ C * (g t).inner x v v := by
  by_cases hne : J.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let D : RealTimeInterval :=
      ⟨J, J, t₀, ht₀, Subset.rfl, hJ, fun ht => hJ.mem_nhds ht⟩
    have hG : MetricFamilySmoothOn D g := metricFamilySmoothOn_of_contMDiffOn D g hg
    obtain ⟨C, hC, hb⟩ := hG.exists_inner_time_deriv_bound hK hKJ
    exact ⟨C, hC, fun t ht x v => ⟨_, hG.hasDerivAt_inner (hKJ ht) x v v, hb t ht x v⟩⟩
  · exact ⟨0, le_rfl, fun t ht => (hne ⟨t, hKJ ht⟩).elim⟩

/-- One actual two-time distance comparison holds on the entire compact
time interval, with no connectedness hypothesis and with infinite distances retained. -/
theorem exists_exponential_distance_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hJab : Icc a b ⊆ J) :
    ∃ C ≥ 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y : M,
      riemannianEDistOf (g s) x y ≤
        ENNReal.ofReal (Real.exp (C * |s - t|)) * riemannianEDistOf (g t) x y := by
  obtain ⟨C, hC, hd⟩ := exists_quadratic_metric_time_derivative_bound g hJ hg
    isCompact_Icc hJab
  refine ⟨C / 2, by positivity, ?_⟩
  intro s hs t ht x y
  apply riemannianEDistOf_le_exp_mul_of_abs_deriv_le g ?_ hs ht x y
  intro r hr z v
  obtain ⟨d, hd', hb⟩ := hd r hr z v
  exact ⟨d, hd'.hasDerivWithinAt, hb⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- A single finite actual distance remains finite under the comparison,
and its real squared value satisfies the exact squared exponential comparison. -/
theorem distance_sq_le_of_exponential_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {s t C : ℝ} (x y : M)
    (h : riemannianEDistOf (g s) x y ≤
      ENNReal.ofReal (Real.exp (C * |s - t|)) * riemannianEDistOf (g t) x y)
    (hfin : riemannianEDistOf (g t) x y ≠ (⊤ : ℝ≥0∞)) :
    riemannianEDistOf (g s) x y ≠ (⊤ : ℝ≥0∞) ∧
    (riemannianEDistOf (g s) x y).toReal ^ 2 ≤
      Real.exp ((2 * C) * |s - t|) * (riemannianEDistOf (g t) x y).toReal ^ 2 := by
  have htop : ENNReal.ofReal (Real.exp (C * |s - t|)) *
      riemannianEDistOf (g t) x y ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hfin' := ne_top_of_le_ne_top htop h
  have hr := ENNReal.toReal_mono htop h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [mul_pow, ← Real.exp_nat_mul] at hs
  refine ⟨hfin', ?_⟩
  simpa only [Nat.cast_ofNat, mul_assoc] using hs

/-- Wherever actual squared distance is differentiable in time, its genuine
fixed-geometric-point derivative has one uniform quadratic bound. Local normal
smoothness supplies differentiability; no minimizing-curve derivative is assumed. -/
theorem exists_distance_sq_time_derivative_bound
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hJab : Icc a b ⊆ J) :
    ∃ C > 0, ∀ t ∈ Ioo a b, ∀ x y : M,
      riemannianEDistOf (g t) x y ≠ (⊤ : ℝ≥0∞) → ∀ d : ℝ,
      HasDerivAt (fun s => (riemannianEDistOf (g s) x y).toReal ^ 2) d t →
      |d| ≤ C * (riemannianEDistOf (g t) x y).toReal ^ 2 := by
  obtain ⟨A, hA, hc⟩ := exists_exponential_distance_comparison g hJ hg hJab
  let B := (2 * A) * Real.exp (2 * A) ^ 2
  have hB : 0 ≤ B := mul_nonneg (by positivity) (sq_nonneg _)
  refine ⟨B + 1, by positivity, ?_⟩
  intro t ht x y hfin d hd
  have hb : |d| ≤ B * (riemannianEDistOf (g t) x y).toReal ^ 2 := by
    apply Real.abs_deriv_le_mul_of_exp_comparison hd (by positivity) (sq_nonneg _)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    obtain ⟨hsfin, hst⟩ := distance_sq_le_of_exponential_comparison g x y
      (hc s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) x y) hfin
    have hts := (distance_sq_le_of_exponential_comparison g x y
      (hc t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs) x y) hsfin).2
    rw [abs_sub_comm t s] at hts
    exact ⟨sq_nonneg _, hst, hts⟩
  exact hb.trans (by nlinarith [sq_nonneg (riemannianEDistOf (g t) x y).toReal])

end RicciFlow.Geometry.Metric.Family
