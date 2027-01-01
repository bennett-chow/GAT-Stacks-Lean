/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.PointSelection
import CheegerColdingNaber.Topology.MetricSpace.SelectionRatio
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Actual normalized blowups from superquadratic curvature growth

The selected centers retain the original small growth ratio and strict source
index map. Actual curvature normalization and metric-ball scaling give bound
four on expanding balls. Source: CFSZ arXiv v2, Proposition 4 and Section 2.5.
-/

namespace DifferentialGeometry.Geometry.Curvature
open Bundle Filter DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Superquadratic original curvature growth survives actual separated curvature
selection, with bounded displacement and factor-four curvature control. -/
theorem exists_separated_curvature_selection_of_small_ratio
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (y : ℕ → M)
    (hy : ∀ n, 0 < Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n))))
    (hbase : Tendsto (fun n => ((riemannianEDistOf g o (y n)).toReal + 1) ^ 2 /
      Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n)))) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    let f : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
    ∃ (φ : ℕ → ℕ) (x : ℕ → M), StrictMono φ ∧
      Pairwise (fun i j => R < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => f (x n)) atTop atTop ∧
      Tendsto (fun n => f (y (φ n))) atTop atTop ∧
      Tendsto (fun n => ((riemannianEDistOf g o (x n)).toReal + 1) ^ 2 / f (x n))
        atTop (𝓝 0) ∧
      ∀ n, (riemannianEDistOf g (x n) (y (φ n))).toReal < r ∧
        f (y (φ n)) ≤ f (x n) ∧
        ∀ z, (riemannianEDistOf g (x n) z).toReal ≤
          r * Real.sqrt (f (y (φ n))) / (2 * Real.sqrt (f (x n))) →
          f z ≤ 4 * f (x n) := by
  let f : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
  have hlim : Tendsto (fun n => f (y n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hb : 0 < max b 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    filter_upwards [hbase.eventually (Iio_mem_nhds (one_div_pos.mpr hb))] with n hn
    have hd := ENNReal.toReal_nonneg (a := riemannianEDistOf g o (y n))
    have hone : 1 / f (y n) ≤ ((riemannianEDistOf g o (y n)).toReal + 1) ^ 2 / f (y n) := by
      apply div_le_div_of_nonneg_right ?_ (hy n).le
      nlinarith
    exact (le_max_left b 1).trans
      (((one_div_lt_one_div (hy n) hb).mp (hone.trans_lt hn)).le)
  obtain ⟨φ, x, hφ, hsep, hdiv, hsel⟩ :=
    exists_separated_curvature_selection g hg y hy hlim hr R
  refine ⟨φ, x, hφ, hsep, hdiv, hlim.comp hφ.tendsto_atTop, ?_, hsel⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hd (a b : M) : dist a b = (riemannianEDistOf g a b).toReal :=
    HopfRinow.riemMetric_dist_eq (I := I) a b
  have hh := Metric.tendsto_distance_sq_div_of_bounded_displacement o x (y ∘ φ)
    (fun n => f (y (φ n))) (fun n => f (x n)) (fun n => hy (φ n))
    (fun n => (hsel n).2.1) hr.le (fun n => by rw [hd]; exact (hsel n).1.le)
    (by simpa only [hd, Function.comp_def] using hbase.comp hφ.tendsto_atTop)
  simpa only [hd] using hh
end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature
open Bundle Filter DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Superquadratic curvature growth yields actual normalized rescaled metrics
with bound four on expanding balls, while retaining the selected growth ratio. -/
theorem exists_normalized_curvature_blowups_of_small_ratio
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (y : ℕ → M)
    (hy : ∀ n, 0 < Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n))))
    (hbase : Tendsto (fun n => ((riemannianEDistOf g o (y n)).toReal + 1) ^ 2 /
      Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n)))) atTop (𝓝 0)) :
    let f : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
    ∃ (φ : ℕ → ℕ) (x : ℕ → M) (hx : ∀ n, 0 < f (x n)), StrictMono φ ∧
      Pairwise (fun i j => 3 < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => f (x n)) atTop atTop ∧
      Tendsto (fun n => ((riemannianEDistOf g o (x n)).toReal + 1) ^ 2 / f (x n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => Real.sqrt (f (y (φ n))) / 3) atTop atTop ∧
      ∀ n, (riemannianEDistOf g (x n) (y (φ n))).toReal < 2 / 3 ∧
        Real.sqrt (normSq0S (scaleMetric (f (x n)) (hx n) g) (x n) 4
          (metricRm04 (scaleMetric (f (x n)) (hx n) g) (x n))) = 1 ∧
        ∀ z ∈ riemannianClosedBallOf (scaleMetric (f (x n)) (hx n) g) (x n)
          (Real.sqrt (f (y (φ n))) / 3),
          Real.sqrt (normSq0S (scaleMetric (f (x n)) (hx n) g) z 4
            (metricRm04 (scaleMetric (f (x n)) (hx n) g) z)) ≤ 4 := by
  let f : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
  obtain ⟨φ, x, hφ, hsep, hdiv, hPdiv, hratio, hsel⟩ :=
    exists_separated_curvature_selection_of_small_ratio g hg o y hy hbase
      (by norm_num : (0 : ℝ) < 2 / 3) 3
  have hx (n : ℕ) : 0 < f (x n) := (hy (φ n)).trans_le (hsel n).2.1
  refine ⟨φ, x, hx, hφ, hsep, hdiv, hratio, ?_, ?_⟩
  · exact (Real.tendsto_sqrt_atTop.comp hPdiv).atTop_div_const (by norm_num : (0 : ℝ) < 3)
  · intro n
    refine ⟨(hsel n).1, ?_, ?_⟩
    · rw [metricRm_norm_scale]
      exact inv_mul_cancel₀ (hx n).ne'
    · intro z hz
      have hsqrt : 0 < Real.sqrt (f (x n)) := Real.sqrt_pos.mpr (hx n)
      have hrad : Real.sqrt (f (y (φ n))) / 3 = Real.sqrt (f (x n)) *
          ((2 / 3 : ℝ) * Real.sqrt (f (y (φ n))) / (2 * Real.sqrt (f (x n)))) := by
        field_simp [hsqrt.ne']
      rw [hrad, riemannianClosedBallOf_scaleMetric] at hz
      have hz' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      rw [ENNReal.toReal_ofReal (by positivity)] at hz'
      have hh := (hsel n).2.2 z hz'
      rw [metricRm_norm_scale]
      calc
        _ ≤ (f (x n))⁻¹ * (4 * f (x n)) :=
          mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (hx n).le)
        _ = 4 := by field_simp [(hx n).ne']
end DifferentialGeometry.Geometry.Curvature
