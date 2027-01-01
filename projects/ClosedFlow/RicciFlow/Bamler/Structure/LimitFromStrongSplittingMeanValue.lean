/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmall
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugate
import RicciFlow.Analysis.Parabolic.Moser.CompactBallGradientMeanValue
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartVolume
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramChart
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood

/-! # The mean value and chart-ball children of the Hessian smallness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331): "standard local derivative estimates". We prove
two of the three children of `RicciFlow.Bamler.Structure.sliceRowHessianSmall_of_children`.

## Main results

* `local_mean_value_of_isCurvatureRadius`: the local mean value inequality at the curvature
  scale for `n ≥ 2`, from `CompactBall.geometric_local_mean_value` at radius `r / 4`; the
  curvature-radius floor gives the Ricci lower bound, the metric comparison along the flow
  (`metric_inner_exp_bounds_of_curvature_bound`) and the trace bound `|R| ≤ n² r⁻²`.
* `ricciFlowLocalMeanValue_of_dimOne`: `RicciFlowLocalMeanValueStatement` over its
  one-dimensional case `RicciFlowLocalMeanValueDimOneStatement` (a named child: the Moser
  input of the repository needs `n ≥ 2`).
* `SliceConvergence.eventually_chartComparable`: eventually `g ≤ 2 chartᵢ^* gᵢ ≤ 4 g` on a
  compact set, from the `C⁰` convergence of the pulled back metrics.
* `sliceChartBall`: `SliceChartBallStatement E`, by the ball capture and Lipschitz bounds
  through injective local diffeomorphisms (`ball_subset_image_of_metric_lower_on_opens`,
  `image_closedBall_subset_ball_of_metric_upper_on_opens`) and `sliceChartVolumeLower`.
* `sliceRowHessianSmall_of_subsolution_of_dimOne`: the composite over
  `HeatHessianSubsolutionStatement` and the one-dimensional mean value child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.MetricSmoothing
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The mean value inequality at the curvature scale -/

/-- The constant of the mean value inequality at the curvature scale in dimension `n`:
`16 · geometricMeanValueConstant n e^{n²/2} (n²/16) (n²/16) (A/16)`. -/
def curvatureScaleMeanValueConstant (n : ℕ) (A : ℝ) : ℝ :=
  16 * RicciFlow.Analysis.Parabolic.geometricMeanValueConstant n
    (Real.exp ((n : ℝ) ^ 2 / 2)) ((n : ℝ) ^ 2 / 16) ((n : ℝ) ^ 2 / 16) (A / 16)

theorem curvatureScaleMeanValueConstant_pos (n : ℕ) (A : ℝ) :
    0 < curvatureScaleMeanValueConstant n A :=
  mul_pos (by norm_num)
    (RicciFlow.Analysis.Parabolic.geometricMeanValueConstant_pos n (Real.exp_pos _) _ _ _)

section MeanValue

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The local mean value inequality at the curvature scale**, for `n ≥ 2`. The
curvature-radius floor gives `Ric ≥ -n² r⁻²` on `B_{t₀}(x, r)`, the comparison
`e^{-n²/2} g_{t₀} ≤ g_s ≤ e^{n²/2} g_{t₀}` over `[t₀ - r²/4, t₀]` and `|R| ≤ n² r⁻²`, which
are the inputs of `CompactBall.geometric_local_mean_value` at radius `r / 4`. -/
theorem local_mean_value_of_isCurvatureRadius (hn : 2 ≤ Module.finrank ℝ E)
    {D : RealTimeInterval} {S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D} (hS : IsSolutionOn S)
    {A : ℝ} (hA : 0 ≤ A) {x : M} {t₀ r : ℝ} (hcr : IsCurvatureRadius S x t₀ r)
    (hreg : Icc (t₀ - r ^ 2) t₀ ⊆ D.regular) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Icc (t₀ - r ^ 2) t₀ ×ˢ univ))
    (hf0 : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, 0 ≤ f s y)
    (hsub : ∀ s ∈ Ioo (t₀ - r ^ 2) t₀, ∀ y ∈ riemannianBallOf (S.base.metric t₀) x r,
      deriv (fun s' => f s' y) s ≤
        sliceLaplacian S.base.metric s (f s) y + A * r⁻¹ ^ 2 * f s y) :
    ENNReal.ofReal (f t₀ x) ≤
      ENNReal.ofReal (curvatureScaleMeanValueConstant (Module.finrank ℝ E) A / (r ^ 2 *
        (sliceVolume S.base.metric t₀ (riemannianBallOf (S.base.metric t₀) x (r / 4))).toReal)) *
      ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ y in riemannianBallOf (S.base.metric t₀) x r,
        ENNReal.ofReal (f s y) ∂sliceVolume S.base.metric s := by
  have hr : 0 < r := hcr.1
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hndef
  set g := S.base.metric with hgdef
  set K : ℝ := r⁻¹ ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hwin : Icc (t₀ - 4 * (r / 4) ^ 2) t₀ ⊆ Icc (t₀ - r ^ 2) t₀ :=
    Icc_subset_Icc (by nlinarith) le_rfl
  have hcar : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier := hreg.trans D.regular_subset
  have hball2 : riemannianBallOf (g t₀) x (2 * (r / 4)) ⊆ riemannianBallOf (g t₀) x r :=
    riemannianBallOf_mono _ _ (by linarith)
  -- the curvature floor on the cylinder
  have hcurv : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y ∈ riemannianBallOf (g t₀) x r,
      curvDerivNorm 0 (g s) y ≤ K := by
    intro s hs y hy
    have h := hcr.2 s (hcar hs) (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) y hy
    exact h
  have hRmSq : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y ∈ riemannianBallOf (g t₀) x r,
      normSq0S (g s) y 4 (S.base.rm04 s y) ≤ K ^ 2 := fun s hs y hy =>
    Bamler.StdParabolic.rmNormSq_le_of_curvDerivNorm_le (g s) y (hcurv s hs y hy)
  -- the Ricci lower bound at `t₀`
  have ht₀ : t₀ ∈ Icc (t₀ - r ^ 2) t₀ := ⟨by linarith, le_rfl⟩
  have hRic : Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn (g t₀)
      (riemannianBallOf (g t₀) x (4 * (r / 4))) (-(n ^ 2 * K)) := by
    intro z hz w
    have hz' : z ∈ riemannianBallOf (g t₀) x r := by
      rwa [show 4 * (r / 4) = r by ring] at hz
    exact Bamler.StdParabolic.ricci_ge_of_curvDerivNorm_le S z hK0 (hcurv t₀ ht₀ z hz') w
  -- metric equivalence on the window
  have hexp : ∀ s ∈ Icc (t₀ - 4 * (r / 4) ^ 2) t₀,
      2 * n ^ 2 * Real.sqrt (K ^ 2) * |s - t₀| ≤ n ^ 2 / 2 := by
    intro s hs
    rw [Real.sqrt_sq hK0, abs_of_nonpos (by linarith [hs.2])]
    have h1 : -(s - t₀) ≤ r ^ 2 / 4 := by linarith [hs.1]
    have h2 : K * r ^ 2 = 1 := by rw [hKdef, inv_pow]; field_simp
    have hn0 : 0 ≤ n ^ 2 := sq_nonneg n
    have h3 : K * (-(s - t₀)) ≤ 1 / 4 := by nlinarith
    nlinarith
  have hcmp : ∀ s ∈ Icc (t₀ - 4 * (r / 4) ^ 2) t₀, ∀ z ∈ riemannianBallOf (g t₀) x (2 * (r / 4)),
      ∀ w : TangentSpace 𝓘(ℝ, E) z,
      (g t₀).inner z w w ≤ Real.exp (n ^ 2 / 2) * (g s).inner z w w ∧
        (g s).inner z w w ≤ Real.exp (n ^ 2 / 2) * (g t₀).inner z w w := by
    intro s hs z hz w
    have hb := metric_inner_exp_bounds_of_curvature_bound S hS
      (hwin.trans hcar) ((Ioo_subset_Icc_self.trans hwin).trans hreg) z
      (fun s' hs' => hRmSq s' (hwin hs') z (hball2 hz)) hs ⟨by nlinarith, le_rfl⟩ w
    have he := hexp s hs
    have hgs := metric_inner_self_nonneg (g s) z w
    have hgt := metric_inner_self_nonneg (g t₀) z w
    constructor
    · have h1 := hb.1
      set a := 2 * n ^ 2 * Real.sqrt (K ^ 2) * |s - t₀|
      have h2 : (g t₀).inner z w w ≤ Real.exp a * (g s).inner z w w := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hgs)
    · exact hb.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hgt)
  -- the trace bound
  have htr : ∀ s ∈ Ioo (t₀ - 4 * (r / 4) ^ 2) t₀,
      ∀ z ∈ riemannianBallOf (g t₀) x (2 * (r / 4)),
      |(1 / 2) * traceTimeDerivMetric 𝓘(ℝ, E) g s z| ≤
        n ^ 2 * K := fun s hs z hz =>
    Bamler.StdParabolic.abs_half_traceTimeDerivMetric_le hS (hwin.trans hcar)
      ((Ioo_subset_Icc_self.trans hwin).trans hreg) hs z hK0
      (hcurv s (hwin (Ioo_subset_Icc_self hs)) z (hball2 hz))
  have hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc (t₀ - 4 * (r / 4) ^ 2) t₀) :=
    Bamler.StdParabolic.locallySmoothOn_of_Icc_subset_regular hS (by nlinarith)
      (hwin.trans hreg)
  have hK4 : IsCompact (riemannianClosedBallOf (g t₀) x (4 * (r / 4))) :=
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hmv := RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value (g t₀) hn g x
    (r := r / 4) (b := t₀) (Λ := Real.exp (n ^ 2 / 2)) (κ := n ^ 2 * K) (θ := n ^ 2 * K)
    (Q := A * K) (H₀ := (r / 4) ^ 2) (by positivity) le_rfl
    (Real.one_le_exp (by positivity)) (by positivity) (by positivity) (by positivity) hK4 hRic hg
    f (fun _ _ => -(A * K)) (hf.mono (prod_mono hwin (subset_univ _)))
    (fun s hs y _ => hf0 s (hwin hs) y)
    (fun s hs z hz w => (hcmp s hs z hz w).1) (fun s hs z hz w => (hcmp s hs z hz w).2)
    (fun _ _ _ _ => by rw [abs_neg, abs_of_nonneg (by positivity)])
    (fun s hs z hz => by
      have h := hsub s ⟨by nlinarith [hs.1], hs.2⟩ z (hball2 hz)
      change deriv (fun s' => f s' z) s - sliceLaplacian g s (f s) z + -(A * K) * f s z ≤ 0
      rw [hKdef]
      linarith)
    htr
  have hκ : n ^ 2 * K * (r / 4) ^ 2 = n ^ 2 / 16 := by
    rw [hKdef, inv_pow]; field_simp; ring
  have hQ : A * K * (r / 4) ^ 2 = A / 16 := by
    rw [hKdef, inv_pow]; field_simp; ring
  rw [hκ, hQ] at hmv
  have hcoef : RicciFlow.Analysis.Parabolic.geometricMeanValueConstant (Module.finrank ℝ E)
      (Real.exp (n ^ 2 / 2)) (n ^ 2 / 16) (n ^ 2 / 16) (A / 16) /
        ((r / 4) ^ 2 * (riemannianVolumeMeasure 𝓘(ℝ, E) M (g t₀)).real
          (riemannianBallOf (g t₀) x (r / 4))) =
      curvatureScaleMeanValueConstant (Module.finrank ℝ E) A / (r ^ 2 *
        (sliceVolume S.base.metric t₀ (riemannianBallOf (S.base.metric t₀) x (r / 4))).toReal) := by
    unfold curvatureScaleMeanValueConstant
    rw [show ∀ V : ℝ, (r / 4) ^ 2 * V = r ^ 2 * V / 16 from fun V => by ring,
      div_div_eq_mul_div, mul_comm _ (16 : ℝ)]
    rfl
  rw [hcoef] at hmv
  refine hmv.trans (mul_le_mul' le_rfl ?_)
  calc ∫⁻ s in Icc (t₀ - 4 * (r / 4) ^ 2) t₀, ∫⁻ y in riemannianBallOf (g t₀) x (2 * (r / 4)),
        ENNReal.ofReal (f s y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g s)
      ≤ ∫⁻ s in Icc (t₀ - 4 * (r / 4) ^ 2) t₀, ∫⁻ y in riemannianBallOf (g t₀) x r,
        ENNReal.ofReal (f s y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g s) :=
        lintegral_mono fun s => lintegral_mono_set hball2
    _ ≤ _ := lintegral_mono_set hwin

end MeanValue

/-! ## Assembly over the one-dimensional case -/

/-- **Child (the one-dimensional case of `RicciFlowLocalMeanValueStatement`).** The statement
`RicciFlowLocalMeanValueStatement` at `n = 1`. It is not covered by
`CompactBall.geometric_local_mean_value`, whose Sobolev input needs `n ≥ 2`. In dimension one
the curvature vanishes and the metrics are static, and the inequality is the classical
one-dimensional parabolic mean value inequality. -/
def RicciFlowLocalMeanValueDimOneStatement : Prop :=
  ∀ (A : ℝ), 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 1 →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
  ∀ (x : M) (t₀ r : ℝ), IsCurvatureRadius S x t₀ r → Icc (t₀ - r ^ 2) t₀ ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀ →
  ∀ f : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) →
    (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, 0 ≤ f s y) →
    (∀ s ∈ Ioo (t₀ - r ^ 2) t₀, ∀ y ∈ riemannianBallOf (S.base.metric t₀) x r,
      deriv (fun s' => f s' y) s ≤
        sliceLaplacian S.base.metric s (f s) y + A * r⁻¹ ^ 2 * f s y) →
    ENNReal.ofReal (f t₀ x) ≤
      ENNReal.ofReal (C / (r ^ 2 *
        (sliceVolume S.base.metric t₀ (riemannianBallOf (S.base.metric t₀) x (r / 4))).toReal)) *
      ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ y in riemannianBallOf (S.base.metric t₀) x r,
        ENNReal.ofReal (f s y) ∂sliceVolume S.base.metric s

/-- **`RicciFlowLocalMeanValueStatement`, over its one-dimensional case.** For `n ≥ 2` it is
`local_mean_value_of_isCurvatureRadius` with `C = curvatureScaleMeanValueConstant n A`; `n = 0`
is vacuous (`NeZero`). -/
theorem ricciFlowLocalMeanValue_of_dimOne
    (h1 : RicciFlowLocalMeanValueDimOneStatement.{u, uE}) :
    RicciFlowLocalMeanValueStatement.{u, uE} := by
  intro n A hA
  rcases lt_or_ge n 2 with hn | hn
  · rcases Nat.lt_succ_iff.mp hn |>.eq_or_lt with h | h
    · subst h
      exact h1 A hA
    · refine ⟨0, le_rfl, ?_⟩
      intro E _ _ _ _ hE
      exact absurd hE (by have := NeZero.ne (Module.finrank ℝ E); omega)
  · refine ⟨curvatureScaleMeanValueConstant n A,
      (curvatureScaleMeanValueConstant_pos n A).le, ?_⟩
    intro E _ _ _ _ hE M _ _ _ _ _ D S hS _ x t₀ r hcr hreg _ f hf hf0 hsub
    subst hE
    exact local_mean_value_of_isCurvatureRadius hn hS hA hcr hreg f hf hf0 hsub

/-! ## Row balls about chart points -/

section ChartBall

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance rowMeasurableSpace {Y : ℝ} (X : LimitRow.{u} E Y) :
    MeasurableSpace X.M := borel _
private local instance rowBorelSpace {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- The chart `i` is defined on `S` and its differential distorts `g` by at most a factor `2`
there: `g ≤ 2 chartᵢ^* gᵢ ≤ 4 g`, with `gᵢ` the row metric at time `T + t`. -/
def SliceConvergence.ChartComparable (L : SliceConvergence X φ t g) (i : ℕ) (S : Set N) :
    Prop :=
  S ⊆ L.domain i ∧ ∀ x ∈ S, ∀ u : TangentSpace (𝓡 d) x,
    g.inner x u u ≤ 2 * ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (L.chart i x)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u) ∧
    ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (L.chart i x)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u) ≤
      2 * g.inner x u u

/-- **Eventual metric comparison near a point**, from the `C⁰` convergence of the pulled back
metrics in the chart at the point and the coercivity of the limit chart coefficients. -/
theorem SliceConvergence.eventually_chartComparable_nhds [T2Space N]
    (L : SliceConvergence X φ t g) (z₀ : N) :
    ∃ W ∈ 𝓝 z₀, ∀ᶠ i in atTop, L.ChartComparable i W := by
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  have hw₀ : c z₀ ∈ c.target := c.map_source (mem_chart_source _ z₀)
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.mp c.open_target (c z₀) hw₀
  set Kc := Metric.closedBall (c z₀) (ρ / 2) with hKcdef
  have hKt : Kc ⊆ c.target := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρt
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hKt' : Kc ⊆ (extChartAt (𝓡 d) z₀).target := by
    intro w hw
    rw [extChartAt_target]
    simpa using hKt hw
  have hCc : ContinuousOn (chartCoeff g z₀) Kc :=
    (contDiffOn_chartCoeff g (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)
      z₀).continuousOn.mono hKt'
  obtain ⟨C, hC1, hCb⟩ := hCc.exists_uniform_bilin_quadratic_bounds hKc
    (fun w hw v hv => chartCoeff_pos g z₀ (hKt' hw) hv)
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨k0, hk0⟩ := (L.metric_converges c hcA Kc hKt hKc 0) (2 * C)⁻¹ (by positivity)
  have hdom := L.exhausts _ (hKc.image_of_continuousOn (c.continuousOn_symm.mono hKt))
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c z₀) (ρ / 2),
    inter_mem (c.open_source.mem_nhds (mem_chart_source _ z₀))
      ((c.continuousAt (mem_chart_source _ z₀)).preimage_mem_nhds
        (Metric.ball_mem_nhds _ (half_pos hρ))), ?_⟩
  filter_upwards [hdom, eventually_ge_atTop k0] with i hi hik
  have hxK : ∀ x ∈ c.source ∩ c ⁻¹' Metric.ball (c z₀) (ρ / 2), c x ∈ Kc :=
    fun x hx => Metric.ball_subset_closedBall hx.2
  have hxdom : ∀ x ∈ c.source ∩ c ⁻¹' Metric.ball (c z₀) (ρ / 2), x ∈ L.domain i :=
    fun x hx => hi ⟨c x, hxK x hx, c.left_inv hx.1⟩
  refine ⟨hxdom, fun x hx u => ?_⟩
  set G := (X (φ i)).S.base.metric ((X (φ i)).T + t) with hG
  have hwK : c x ∈ Kc := hxK x hx
  have hxx : c.symm (c x) = x := c.left_inv hx.1
  set v : EuclideanSpace ℝ (Fin d) := mfderiv (𝓡 d) (𝓡 d) c x u with hv
  have hcinv : mfderiv (𝓡 d) (𝓡 d) c.symm (c x) v = u := by
    have h := (mdifferentiable_chart (I := 𝓡 d) z₀).symm_comp_deriv hx.1
    exact congrArg (fun T => T u) h
  -- the limit form
  have hlim : chartCoeff g z₀ (c x) v v = g.inner x u u := by
    change g.inner (c.symm (c x)) (mfderiv (𝓡 d) (𝓡 d) c.symm (c x) v)
      (mfderiv (𝓡 d) (𝓡 d) c.symm (c x) v) = _
    rw [hcinv, hxx]
  -- the row form
  have hd1 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (L.chart i) (c.symm (c x)) := by
    rw [hxx]
    exact ((L.chart_smooth i).contMDiffAt
      ((L.domain_open i).mem_nhds (hxdom x hx))).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm (c x) :=
    (mdifferentiable_chart (I := 𝓡 d) z₀).mdifferentiableAt_symm (c.map_source hx.1)
  have hrow : rowPullbackForm G (L.chart i) c (c x) v v =
      G.inner (L.chart i x) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u) := by
    have hcomp : mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c x) v =
        mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x u := by
      rw [mfderiv_comp (c x) hd1 hd2, ContinuousLinearMap.comp_apply, hcinv, hxx]
    change G.inner (L.chart i (c.symm (c x))) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c x) v)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c x) v) = _
    rw [hcomp, hxx]
  -- the comparison of the two forms
  have hnorm : ‖rowPullbackForm G (L.chart i) c (c x) - chartCoeff g z₀ (c x)‖ ≤ (2 * C)⁻¹ := by
    refine norm_bilin_le_of_unit _ (by positivity) fun a b ha hb => ?_
    have h := hk0 i hik 0 le_rfl (c x, a, b)
      ⟨hwK, mem_closedBall_zero_iff.mpr ha, mem_closedBall_zero_iff.mpr hb⟩
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  have hdiff : |rowPullbackForm G (L.chart i) c (c x) v v - chartCoeff g z₀ (c x) v v| ≤
      (2 * C)⁻¹ * ‖v‖ ^ 2 := by
    have h := (rowPullbackForm G (L.chart i) c (c x) - chartCoeff g z₀ (c x)).le_opNorm₂ v v
    rw [Real.norm_eq_abs] at h
    simp only [sub_apply] at h
    calc _ ≤ _ := h
      _ ≤ (2 * C)⁻¹ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
            (norm_nonneg _)
      _ = _ := by ring
  have hb := hCb (c x) hwK v
  have hhalf : (2 * C)⁻¹ * ‖v‖ ^ 2 ≤ chartCoeff g z₀ (c x) v v / 2 := by
    have : (2 * C)⁻¹ * ‖v‖ ^ 2 = C⁻¹ * ‖v‖ ^ 2 / 2 := by
      rw [mul_inv]; ring
    rw [this]
    linarith [hb.1]
  have hnn : 0 ≤ C⁻¹ * ‖v‖ ^ 2 := by positivity
  rw [← hlim, ← hrow]
  constructor <;> linarith [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2, hb.1]

/-- **Eventual metric comparison on a compact set**, by compactness from
`eventually_chartComparable_nhds`. -/
theorem SliceConvergence.eventually_chartComparable [T2Space N] (L : SliceConvergence X φ t g)
    {K : Set N} (hK : IsCompact K) : ∀ᶠ i in atTop, L.ChartComparable i K := by
  refine hK.induction_on (p := fun S => ∀ᶠ i in atTop, L.ChartComparable i S) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i => ⟨empty_subset _, fun x hx => by simp at hx⟩
  · intro s s' hss' h
    filter_upwards [h] with i hi
    exact ⟨hss'.trans hi.1, fun x hx => hi.2 x (hss' hx)⟩
  · intro s s' h h'
    filter_upwards [h, h'] with i hi hi'
    exact ⟨union_subset hi.1 hi'.1, fun x hx => hx.elim (hi.2 x) (hi'.2 x)⟩
  · intro z₀ _
    obtain ⟨W, hW, hev⟩ := L.eventually_chartComparable_nhds z₀
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, hev⟩

/-- Under the comparison, the chart is a local diffeomorphism at the points of `S`. -/
theorem SliceConvergence.ChartComparable.isLocalDiffeomorphAt (L : SliceConvergence X φ t g)
    (hd : d = Module.finrank ℝ E) {i : ℕ} {S : Set N} (h : L.ChartComparable i S) {x : N}
    (hx : x ∈ S) : IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i) x := by
  have hinj : Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x) := by
    intro u₁ u₂ h12
    by_contra hne
    have hpos := g.pos x (u₁ - u₂) (sub_ne_zero.mpr hne)
    have hc := (h.2 x hx (u₁ - u₂)).1
    have h0 : mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x (u₁ - u₂) = 0 := by
      rw [map_sub, h12, sub_self]
    rw [h0] at hc
    simp only [map_zero, mul_zero] at hc
    linarith
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 d) x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (L.chart i x)) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E
    rw [finrank_euclideanSpace_fin, hd]
  refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    (L.domain_open i) (h.1 hx) (L.chart_smooth i)
    ⟨((mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x : TangentSpace (𝓡 d) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, E) (L.chart i x)).linearEquivOfInjective hinj
        hdim).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

omit [FiniteDimensional ℝ E] in
/-- A Riemannian ball of positive radius is a neighbourhood of its centre. -/
theorem riemannianBallOf_mem_nhds' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : Type*} [TopologicalSpace P] [ChartedSpace F P]
    [IsManifold 𝓘(ℝ, F) ∞ P] [T2Space P] (h : SmoothRiemannianMetric 𝓘(ℝ, F) P) (z : P) {r : ℝ}
    (hr : 0 < r) : riemannianBallOf h z r ∈ 𝓝 z := by
  refine (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist h z)
    continuous_const).mem_nhds ?_
  change riemannianEDistOf h z z < ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr

/-- **`SliceChartBallStatement`.** Take an open `U₀ ⊇ K` with compact closure `K'` and `R > 0`
with `B̄_g(z, R) ⊆ U₀` for `z ∈ K`. Eventually `g ≤ 2 chartᵢ^* gᵢ ≤ 4 g` on `K'`, so the
charts restricted to `U₀` are injective local diffeomorphisms; the ball capture through them
gives `B_{gᵢ}(chartᵢ z, R/2) ⊆ chartᵢ '' B̄_g(z, R)`, and the Lipschitz bound gives
`chartᵢ '' B̄_g(z, s) ⊆ B_{gᵢ}(chartᵢ z, 3 s)`. The volume lower bound is
`sliceChartVolumeLower` on `B_g(z₀, r/24)`, made uniform on `K` by compactness. -/
theorem sliceChartBall [NeZero (Module.finrank ℝ E)] : SliceChartBallStatement.{u} E := by
  intro Y X φ t d N _ _ _ _ _ g hd L K hK
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 d)
  obtain ⟨U₀, hU₀o, hKU₀, hU₀c⟩ := exists_isOpen_superset_and_isCompact_closure hK
  -- a uniform radius
  obtain ⟨R, hR, hRsub⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, riemannianClosedBallOf g z R ⊆ U₀ := by
    refine hK.induction_on
      (p := fun S => ∃ R : ℝ, 0 < R ∧ ∀ z ∈ S, riemannianClosedBallOf g z R ⊆ U₀)
      ⟨1, one_pos, fun z hz => by simp at hz⟩ ?_ ?_ ?_
    · rintro s s' hss' ⟨R, hR, h⟩
      exact ⟨R, hR, fun z hz => h z (hss' hz)⟩
    · rintro s s' ⟨R, hR, h⟩ ⟨R', hR', h'⟩
      refine ⟨min R R', lt_min hR hR', fun z hz => hz.elim (fun hz => ?_) (fun hz => ?_)⟩
      · exact (riemannianClosedBallOf_mono g z (min_le_left _ _)).trans (h z hz)
      · exact (riemannianClosedBallOf_mono g z (min_le_right _ _)).trans (h' z hz)
    · intro z₀ hz₀
      obtain ⟨R₀, hR₀, hsub⟩ :=
        exists_riemannianBallOf_subset_of_mem_nhds g z₀ (hU₀o.mem_nhds (hKU₀ hz₀))
      refine ⟨riemannianBallOf g z₀ (R₀ / 2),
        mem_nhdsWithin_of_mem_nhds (riemannianBallOf_mem_nhds' g z₀ (by positivity)),
        R₀ / 4, by positivity, fun z hz y hy => hsub ?_⟩
      exact Bamler.StdParabolic.riemannianEDistOf_lt_of_lt_of_le g hz hy (by positivity)
        (by positivity) (by linarith)
  have hcmp := L.eventually_chartComparable hU₀c
  refine ⟨closure U₀, hU₀c, R / 2, by positivity, fun r hr hrρ => ?_⟩
  -- the ball capture and the Lipschitz bound through the charts
  have hcap : ∀ᶠ i in atTop, ∀ z ∈ K,
      riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) r ⊆
        L.chart i '' closure U₀ ∧
      ∀ s : ℝ, 0 < s → s < R → L.chart i '' riemannianClosedBallOf g z s ⊆
        riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) (3 * s) := by
    filter_upwards [hcmp] with i hi z hz
    set G := (X (φ i)).S.base.metric ((X (φ i)).T + t) with hG
    let U : TopologicalSpace.Opens N := ⟨U₀, hU₀o⟩
    let f' : U → (X (φ i)).M := fun x => L.chart i x
    have hf' : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ f' :=
      DifferentialGeometry.isLocalDiffeomorph_restrict_open U
        (fun x => hi.isLocalDiffeomorphAt L hd (subset_closure x.2))
    have hinj' : Function.Injective f' := fun x y hxy =>
      Subtype.ext (L.chart_injOn i (hi.1 (subset_closure x.2)) (hi.1 (subset_closure y.2)) hxy)
    have hzU : z ∈ U₀ := hKU₀ hz
    have hcpt : IsCompact (riemannianClosedBallOf g z R) :=
      hU₀c.of_isClosed_subset (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
        _ _ _) ((hRsub z hz).trans subset_closure)
    have hlow : ∀ x : U, x.val ∈ riemannianClosedBallOf g z R → ∀ v : TangentSpace (𝓡 d) x,
        g.inner x.val v v ≤ 2 ^ 2 * G.inner (f' x) (mfderiv (𝓡 d) 𝓘(ℝ, E) f' x v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) f' x v) := by
      intro x _ v
      rw [DifferentialGeometry.mfderiv_restrict_open (L.chart i) U x]
      have h1 := (hi.2 x.val (subset_closure x.2) v).1
      have h0 := metric_inner_self_nonneg G (L.chart i x)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v)
      change g.inner x.val v v ≤ 2 ^ 2 * G.inner (L.chart i x)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v)
      nlinarith
    have hup : ∀ x : U, x.val ∈ riemannianClosedBallOf g z R → ∀ v : TangentSpace (𝓡 d) x,
        G.inner (f' x) (mfderiv (𝓡 d) 𝓘(ℝ, E) f' x v) (mfderiv (𝓡 d) 𝓘(ℝ, E) f' x v) ≤
          2 ^ 2 * g.inner x.val v v := by
      intro x _ v
      rw [DifferentialGeometry.mfderiv_restrict_open (L.chart i) U x]
      have h1 := (hi.2 x.val (subset_closure x.2) v).2
      have h0 := metric_inner_self_nonneg g x.val v
      change G.inner (L.chart i x) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v) ≤ 2 ^ 2 * g.inner x.val v v
      nlinarith
    constructor
    · have h := DifferentialGeometry.Geometry.Metric.ball_subset_image_of_metric_lower_on_opens
        G g U f' hf' hinj' ⟨z, hzU⟩ hR two_pos hcpt (hRsub z hz) hlow
      intro y hy
      obtain ⟨x, _, hxy⟩ := h (riemannianBallOf_mono _ _ hrρ hy)
      exact ⟨x.val, subset_closure x.2, hxy⟩
    · intro s hs hsR
      have h :=
        DifferentialGeometry.Geometry.Metric.image_closedBall_subset_ball_of_metric_upper_on_opens
        G g U f' hf' hinj' ⟨z, hzU⟩ hs hsR two_pos (by norm_num : (2 : ℝ) < 3) (hRsub z hz) hup
      rintro _ ⟨x, hx, rfl⟩
      exact h ⟨⟨x, (hRsub z hz) (riemannianClosedBallOf_mono g z hsR.le hx)⟩, hx, rfl⟩
  -- the uniform volume lower bound
  obtain ⟨v, hv, hev⟩ : ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
      ENNReal.ofReal v ≤ sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
        (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) (r / 4)) := by
    refine hK.induction_on (p := fun S => ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, ∀ z ∈ S,
      ENNReal.ofReal v ≤ sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
        (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) (r / 4)))
      ⟨1, one_pos, Eventually.of_forall fun i z hz => by simp at hz⟩ ?_ ?_ ?_
    · rintro s s' hss' ⟨v, hv, h⟩
      exact ⟨v, hv, h.mono fun i hi z hz => hi z (hss' hz)⟩
    · rintro s s' ⟨v, hv, h⟩ ⟨v', hv', h'⟩
      refine ⟨min v v', lt_min hv hv', ?_⟩
      filter_upwards [h, h'] with i hi hi' z hz
      rcases hz with hz | hz
      · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hi z hz)
      · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hi' z hz)
    · intro z₀ _
      obtain ⟨m, hm, hA⟩ := sliceChartVolumeLower Y X φ t d N g hd L z₀
        (riemannianBallOf g z₀ (r / 24)) (riemannianBallOf_mem_nhds' g z₀ (by positivity))
      refine ⟨K ∩ riemannianBallOf g z₀ (r / 24),
        inter_mem_nhdsWithin K (riemannianBallOf_mem_nhds' g z₀ (by positivity)), m, hm, ?_⟩
      filter_upwards [hA, hcap] with i hi hic z hz
      obtain ⟨A, _, hAsub, hAvol⟩ := hi
      refine hAvol.trans (measure_mono ?_)
      intro y hy
      obtain ⟨w, hw, rfl⟩ := hAsub hy
      have hzz : riemannianEDistOf g z z₀ < ENNReal.ofReal (r / 24) := by
        rw [riemannianEDistOf_comm]
        exact hz.2
      have hwB : w ∈ riemannianClosedBallOf g z (r / 12) :=
        (Bamler.StdParabolic.riemannianEDistOf_lt_of_lt_of_le g hzz (le_of_lt hw)
          (by positivity) (by positivity) (by linarith)).le
      have h3 := (hic z hz.1).2 (r / 12) (by positivity) (by linarith)
      rw [show r / 4 = 3 * (r / 12) by ring]
      exact h3 ⟨w, hwB, rfl⟩
  refine ⟨v, hv, ?_⟩
  filter_upwards [hcap, hev] with i hi hiv z hz
  exact ⟨(hi z hz).1, hiv z hz⟩

end ChartBall

/-! ## The composite -/

/-- **`SliceRowHessianSmallStatement`, over the Hessian subsolution inequality and the
one-dimensional mean value inequality.** The chart-ball child is `sliceChartBall`; the mean
value child is `ricciFlowLocalMeanValue_of_dimOne`. -/
theorem sliceRowHessianSmall_of_subsolution_of_dimOne {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h1 : RicciFlowLocalMeanValueDimOneStatement.{u, uE})
    (hB : HeatHessianSubsolutionStatement.{u, uE}) :
    SliceRowHessianSmallStatement.{u} E k :=
  sliceRowHessianSmall_of_children (ricciFlowLocalMeanValue_of_dimOne h1) hB sliceChartBall

end RicciFlow.Bamler.Structure
