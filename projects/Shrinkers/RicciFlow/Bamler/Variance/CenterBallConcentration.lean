/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterSeparation

/-! # Mass in a center ball and in a separated ball -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every positive-radius center ball retains the mass given by the
second-moment bound, also at equal pole and slice times. -/
theorem IsHnCenter.one_sub_variance_div_le_ball_mass
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) (hr : 0 < r) :
    1 - Hn (Module.finrank ℝ E) * (t - s) / r ^ 2 ≤
      (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  have he : riemannianBallOf (g s) z r = Metric.ball z r := by
    ext y
    change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_lt_ofReal, dist_comm]
  have hm := hz.compl_ball_mass_le hK has htb hr
  rw [he, measureReal_compl measurableSet_ball, probReal_univ] at hm
  rw [he]
  linarith only [hm]

/-- A ball separated from an actual center by the sum of the two radii
has at most the center's second-moment tail. The other ball's center need
not be a center of any measure. -/
theorem IsHnCenter.separated_ball_mass_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t r R : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z w : M} (hz : IsHnCenter g K x t s z) (hR : 0 < R)
    (hsep : r + R ≤ (riemannianEDistOf (g s) w z).toReal) :
    (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) w r) ≤
      Hn (Module.finrank ℝ E) * (t - s) / R ^ 2 := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  have he (v : M) (c : ℝ) : riemannianBallOf (g s) v c = Metric.ball v c := by
    ext y
    change edist v y < ENNReal.ofReal c ↔ dist y v < c
    rw [edist_lt_ofReal, dist_comm]
  have hd : r + R ≤ dist w z := hsep
  have hsub : riemannianBallOf (g s) w r ⊆ (riemannianBallOf (g s) z R)ᶜ := by
    rw [he, he]
    exact (Metric.ball_disjoint_ball hd).subset_compl_right
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hz.compl_ball_mass_le hK has htb hR)

end RicciFlow.Analysis.Heat.Evolving
