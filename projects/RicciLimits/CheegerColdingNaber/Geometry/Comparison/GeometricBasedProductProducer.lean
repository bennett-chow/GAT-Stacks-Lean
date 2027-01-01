/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RadiusProductApproximation
import CheegerColdingNaber.Geometry.Comparison.CenteredHarmonicDistance
import CheegerColdingNaber.Geometry.Comparison.RicciBoundLimit
import CheegerColdingNaber.Topology.MetricSpace.Pointed
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import CheegerColdingNaber.Topology.MetricSpace.RemotePolesOfLine
import Mathlib.Tactic

/-! Actual based compact-product approximations produced by a line in a geometric pointed limit. -/
noncomputable section
universe uM
open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure Tensor0SBundle
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A based line in the actual pointed limit gives based product maps on every
fixed closed ball. The compact transverse factor and map are constructed. -/
theorem eventually_exists_based_product_of_pointed_limit_line
    (hn : 2 ≤ Module.finrank ℝ E)
    (M : ℕ → Type uM) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) (S κ : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (S i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    {Y : Type*} [MetricSpace Y] (p : Y) (γ : ℝ → Y)
    (hγ : Isometry γ) (hγ0 : γ 0 = p)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace I (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => MetricSpace.ofT0PseudoMetricSpace (M i)
    ∀ᶠ i in atTop, ∃ (A : Type uM) (dA : MetricSpace A),
      letI := dA
      ∃ (cA : CompactSpace A) (a : A),
        letI := cA
        let q : WithLp 2 (ℝ × A) := WithLp.toLp 2 ((0 : ℝ), a)
        ∃ F : closedBall (o i) R → closedBall q R,
          F ⟨o i, mem_closedBall_self hR.le⟩ = ⟨q, mem_closedBall_self hR.le⟩ ∧
          (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε * R) ∧
          ∀ y, ∃ x, dist (F x) y ≤ ε * R := by
  dsimp only
  obtain ⟨τ, hτ, L, hL, happ⟩ :=
    exists_based_ball_product_approximation_constants (Module.finrank ℝ E) hn hε
  let B := max L 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLB : L ≤ B := le_max_left _ _
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => MetricSpace.ofT0PseudoMetricSpace (M i)
  have hpoles := hlim.exists_remote_poles_of_line γ hγ hγ0
    (L := B * R) (ε := τ * R) (mul_nonneg hB.le hR.le) (mul_pos hτ hR)
  have hcurv := hκ.eventually (Iio_mem_nhds (div_pos hτ (sq_pos_of_pos hR)))
  filter_upwards [hpoles, hcurv, hS.eventually_ge_atTop (2 * L * R), hRic]
    with i hi hκi hSi hRici
  obtain ⟨a, b, ha, hb, he⟩ := hi
  have ha' : L * R ≤ (riemannianEDistOf (g i) (o i) a).toReal :=
    (mul_le_mul_of_nonneg_right hLB hR.le).trans ha
  have hb' : L * R ≤ (riemannianEDistOf (g i) (o i) b).toReal :=
    (mul_le_mul_of_nonneg_right hLB hR.le).trans hb
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRici' : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (2 * L * R))
      (m * (-τ) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-κ i))
    · have hh := mul_le_mul_of_nonneg_left (neg_le_neg hκi.le) hm
      simpa only [neg_div, mul_div_assoc] using hh
    · exact ricciBoundedBelowOn_mono (riemannianBallOf_mono (g i) (o i) hSi) hRici
  exact happ E rfl H I (M i) (g i) (hg i) (o i) a b R hR hRici' ha' hb' he
end DifferentialGeometry
