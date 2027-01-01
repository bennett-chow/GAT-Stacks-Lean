/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartReferenceWindow
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalar
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.ScalarPerturbation

/-! # Scalar curvature of an atlas member at moving chart coordinates

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a)). This file proves `ConvergenceChartScalarStatement`.

* `tendsto_metricScalarAt_of_window`: for a jointly smooth limit family `g` and metrics
  `h n t → g t` in `C²` on compacta, uniformly for `t` in compact windows of an open set `A`
  (measured with `g t`), the scalar curvatures `R(h n s_n)(x_n)` converge to `R(g t)(z)` along
  `(x_n, s_n) → (z, t)`, `t ∈ A`. The reference is changed to `g t`
  (`exists_window_fixedReference`), `g s_n → g t` in `C²` (`eventually_metricDerivNorm_lt`), and
  `exists_abs_metricScalarAt_sub_lt` controls the scalar curvature.
* `convergenceChart_ccjmPull_tendsto`: `K.metric_tendsto` in that form, for the pulled-back stage
  metrics `ccjmPull K n t` and `A = interior K.lim.times`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u v
namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Scalar curvature along moving times and points.** See the module docstring. -/
theorem tendsto_metricScalarAt_of_window (g : ℝ → SmoothRiemannianMetric I M)
    (h : ℕ → ℝ → SmoothRiemannianMetric I M) {A : Set ℝ} (hA : IsOpen A)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ (extChartAt I x).target))
    (hconv : ∀ Kc : Set M, IsCompact Kc → ∀ a b : ℝ, Icc a b ⊆ A → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn Kc m (h n t) (g t) (g t) < ε)
    {t : ℝ} (ht : t ∈ A) {z : M} (q : ℕ → M × ℝ) (hq : Tendsto q atTop (𝓝 (z, t))) :
    Tendsto (fun n => metricScalarAt (h n (q n).2) (q n).1) atTop
      (𝓝 (metricScalarAt (g t) z)) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨Kc, hKc, hzK⟩ := exists_compact_mem_nhds z
  have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hq
  have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hq
  rw [Metric.tendsto_nhds]
  intro c hc
  obtain ⟨ε₀, hε₀, hscal⟩ := exists_abs_metricScalarAt_sub_lt (g t) hKc (c := c / 2)
    (by positivity)
  obtain ⟨δ, hδ, -, hwin⟩ := exists_window_fixedReference g h hA hg hconv ht hKc 2
  have hnear := eventually_metricDerivNorm_lt g hg ht hKc 2 (ε := ε₀ / 2) (by positivity)
  rw [hA.nhdsWithin_eq ht] at hnear
  have hIcc : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hcont : Tendsto (fun n => metricScalarAt (g t) (q n).1) atTop
      (𝓝 (metricScalarAt (g t) z)) :=
    ((metricScalar_smooth (g t)).continuous.tendsto z).comp hq1
  filter_upwards [hwin (ε₀ / 2) (by positivity), hq2.eventually hnear, hq2.eventually hIcc,
    hq1.eventually hzK, Metric.tendsto_nhds.1 hcont (c / 2) (by positivity)]
    with n hn hs hsI hxK hR
  have hsmall : ∀ x ∈ Kc, ∀ j : ℕ, j ≤ 2 →
      metricDerivNorm j (h n (q n).2) (g t) (g t) x ≤ ε₀ := by
    intro x hx j hj
    have h1 := metricDerivNorm_triangle j (h n (q n).2) (g (q n).2) (g t) (g t) x
    have h2 := (derivNorm_le_sup hKc hj (h n (q n).2) (g (q n).2) (g t) hx).trans_lt
      (hn _ hsI)
    have h3 := (hs j hj x hx).2
    linarith
  have hS := hscal (h n (q n).2) hsmall (q n).1 hxK
  rw [Real.dist_eq] at hR ⊢
  calc |metricScalarAt (h n (q n).2) (q n).1 - metricScalarAt (g t) z|
      ≤ |metricScalarAt (h n (q n).2) (q n).1 - metricScalarAt (g t) (q n).1| +
        |metricScalarAt (g t) (q n).1 - metricScalarAt (g t) z| := abs_sub_le _ _ _
    _ < c / 2 + c / 2 := add_lt_add hS hR
    _ = c := by ring

end Generic

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **`K.metric_tendsto` for the pulled-back stage metrics** on compact windows of the interior
of the limit chart times. -/
theorem convergenceChart_ccjmPull_tendsto (K : ConvergenceChart P C J) :
    ∀ Kc : Set K.lim.Carrier, IsCompact Kc → ∀ a b : ℝ, Icc a b ⊆ interior K.lim.times →
      ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
        metricDerivNormSupOn Kc m (ccjmPull K n t) (K.lim.metric t) (K.lim.metric t) < ε := by
  intro Kc hKc a b hab m ε hε
  filter_upwards [K.metric_tendsto Kc hKc a b (hab.trans interior_subset) m ε hε]
    with n hn t ht
  obtain ⟨hloc, hlt⟩ := hn
  have hpull : ccjmPull K n t =
      localPullMetric ((K.chart n).metric t) (K.toCarrier n) hloc := dite_eq_left hloc
  rw [hpull]
  exact hlt t ht

/-- The chart Gram entries of the limit chart metrics are jointly smooth at interior times. -/
theorem convergenceChart_lim_chartGram (K : ConvergenceChart P C J) (x : K.lim.Carrier)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)))) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) =>
      chartGramOnE (K.lim.metric q.1) x i j q.2)
      (interior K.lim.times ×ˢ (extChartAt (𝓡 K.lim.dim) x).target) :=
  chartGramOnE_joint_contDiffOn K.lim.metric (interior K.lim.times)
    (isRicciFlowOn_contMDiffOn_interior K.lim.isRicciFlowOn) x i j

end Chart

/-- **`ConvergenceChartScalarStatement`**: along stage chart coordinates `q n → (z, t)`, `t`
interior to the limit chart times, the stage scalar curvatures at `toCarrier n` converge to
`R_{g^∞_t}(z)`. For large `n` the stage scalar curvature is that of the pull-back
(`metricScalarAt_localPull`). -/
theorem convergenceChartScalar : ConvergenceChartScalarStatement.{u, v} := by
  intro I P A C J K z t ht q hq
  have hlim := tendsto_metricScalarAt_of_window K.lim.metric (ccjmPull K) isOpen_interior
    (convergenceChart_lim_chartGram K) (convergenceChart_ccjmPull_tendsto K) ht q hq
  refine hlim.congr' ?_
  filter_upwards [K.eventually_embedding] with n hn
  have hpull : ccjmPull K n (q n).2 =
      localPullMetric ((K.chart n).metric (q n).2) (K.toCarrier n) hn.2.2 := dite_eq_left hn.2.2
  rw [hpull, metricScalarAt_localPull]

end RicciFlow.Bamler.Structure
