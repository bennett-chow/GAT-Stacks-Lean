/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointChart
import RicciFlow.Topology.MetricSpace.BoundedTentRestart

/-! # The outgoing theorem from positive joint currents -/

open Set Filter MeasureTheory
open scoped Topology

namespace Metric

/-- Start with the node potentials and the joint currents. The mixed and
spatial limits, the bound on the slopes, the weak subsequence, the sharp
representative and both outgoing metric conclusions follow. -/
theorem marked_and_gh_of_joint_currents {E T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (paths : ∀ᶠ t in p, HasShortCurves (a t))
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η →
      ∃ (R : ℝ) (H : X → ℝ) (ψ : X → ℝ → ℝ)
        (e : T → ℝ) (d : T → ℕ → ℝ) (u : T → ℕ → X → ℝ → ℝ),
        0 < R ∧ Continuous H ∧ Integrable H μ ∧ dist (b x) (b y) ≤ H x - H y + η ∧
        (∀ z, ConvexOn ℝ (Icc (-R) R) (ψ z) ∧ ∀ r ∈ Icc (-R) R,
          ψ z r ≤ ψ z 0 + r * H z + (1 + η) * r ^ 2 / 4) ∧
        Tendsto e p (𝓝 0) ∧
        ∀ᶠ t in p, HasJointTentCharts μ m (a t) (u t) ∧
          Tendsto (d t) atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < d t i) ∧
          ∃ L : ℝ, ∀ᶠ i in atTop, Continuous (Function.uncurry (u t i)) ∧
            ∀ z, ConvexOn ℝ (Icc (-R) R) (u t i z) ∧
              (∀ r ∈ Icc (-R) R, |u t i z r - ψ z r| ≤ e t) ∧
              (∀ r ∈ Icc (-R) R, |u t i z r - u t i z 0| ≤ L * |r|) ∧
              u t i z (d t i) + u t i z (-(d t i)) - 2 * u t i z 0 ≤
                (1 + η) * d t i ^ 2 / 2) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_bounded_tents m μ π onto a b paths cover upper ?_
  intro x y η hη
  obtain ⟨R, H, ψ, e, d, u, hR, hH, iH, detects, terminal, he, data⟩ := tests x y η hη
  refine ⟨R, H, ψ, e, d, u, hR, hH, iH, detects, terminal, he, ?_⟩
  filter_upwards [data] with t ht
  obtain ⟨charts, hd, pd, L, nodes⟩ := ht
  have small := hd.eventually (gt_mem_nhds hR)
  have osc : ∀ᶠ i in atTop, ∀ z, ∀ r ∈ Icc (-(d t i)) (d t i),
      |u t i z r - u t i z 0| ≤ L * |r| := by
    filter_upwards [nodes, small] with i hi sm
    intro z r hr
    exact (hi.2 z).2.2.1 r ⟨(neg_le_neg sm.le).trans hr.1, hr.2.trans sm.le⟩
  have cap : ∀ᶠ i in atTop, ∀ z, Real.tentDiagonal (u t i z) (d t i) ≤ (1 + η) / 8 := by
    filter_upwards [nodes, pd] with i hi pos
    intro z
    unfold Real.tentDiagonal
    rw [div_le_iff₀ (by positivity : 0 < 4 * d t i ^ 2)]
    linarith [(hi.2 z).2.2.2]
  refine ⟨charts.blockTests hd pd cap osc, hd, pd, ?_, L, ?_⟩
  · filter_upwards [nodes] with i hi
    intro z
    have hz : Continuous (u t i z) := hi.1.comp (continuous_const.prodMk continuous_id)
    exact ⟨(hi.2 z).1, hz.continuousOn, (hi.2 z).2.1⟩
  · filter_upwards [nodes, pd, osc] with i hi pos var
    constructor
    · apply Continuous.aestronglyMeasurable
      unfold Real.tentSlope
      simp_rw [intervalIntegral.integral_of_le pos.le, ← integral_Icc_eq_integral_Ioc]
      apply Continuous.div_const
      apply continuous_parametric_integral_of_continuous _ isCompact_Icc
      exact hi.1.sub (hi.1.comp (continuous_fst.prodMk continuous_snd.neg))
    · filter_upwards with z
      have hz : Continuous (u t i z) := hi.1.comp (continuous_const.prodMk continuous_id)
      rw [Real.norm_eq_abs]
      exact Real.abs_tentSlope_le_of_center pos hz.continuousOn (var z)

end Metric
