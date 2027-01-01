/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.BoundedLipschitzExtension
import RicciFlow.MeasureTheory.WassersteinOne.Lipschitz
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Bounded Lipschitz integrals on changing isometrically embedded sources -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory.ProbabilityMeasure
universe u v w
/-- Uniformly bounded, uniformly Lipschitz tests on changing isometric source spaces
have convergent integrals when the mapped probabilities converge in transport and
every limiting point admits actual point and test-value approximations. The limit
test is not assumed measurable: dominated convergence supplies the integral limit. -/
theorem tendsto_integral_of_varying_isometric_sources
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, OpensMeasurableSpace (X n)]
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (μn : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y)
    (i : ∀ n, X n → Z) (hi : ∀ n, Isometry (i n)) (j : Y → Z) (hj : Isometry j)
    (f : ∀ n, X n → ℝ) {L : ℝ≥0} (hf : ∀ n, LipschitzWith L (f n))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ n x, ‖f n x‖ ≤ M) (g : Y → ℝ)
    (hW : Tendsto (fun n => wassersteinOnePrimal ((μn n).map (i n)) (ν.map j))
      atTop (𝓝 0))
    (ha : ∀ y, ∃ x : ∀ n, X n,
      Tendsto (fun n => i n (x n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => f n (x n)) atTop (𝓝 (g y))) :
    Tendsto (fun n => ∫ x, f n x ∂(μn n : Measure (X n))) atTop
      (𝓝 (∫ y, g y ∂(ν : Measure Y))) := by
  choose G hGL hGe hGb using fun n =>
    (hf n).exists_bounded_extension_of_isometry (hi n) hM (hb n)
  have hpoint (y : Y) : Tendsto (fun n => G n (j y)) atTop (𝓝 (g y)) := by
    obtain ⟨x, hx, hfx⟩ := ha y
    apply hfx.congr_dist
    have hdist : Tendsto (fun n => (L : ℝ) * dist (i n (x n)) (j y)) atTop (𝓝 0) := by
      simpa only [dist_self, mul_zero] using
        (hx.dist (tendsto_const_nhds (x := j y))).const_mul (L : ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
      (fun _ => dist_nonneg)
    intro n
    dsimp only
    rw [← hGe n (x n)]
    exact (hGL n).dist_le_mul _ _
  have hdom : Tendsto (fun n => ∫ y, G n (j y) ∂(ν : Measure Y)) atTop
      (𝓝 (∫ y, g y ∂(ν : Measure Y))) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => ((G n).continuous.comp hj.continuous).aestronglyMeasurable)
      (integrable_const M) (fun n => ae_of_all _ fun y => hGb n (j y))
      (ae_of_all _ hpoint)
  have hmap (n : ℕ) :
      (∫ z, G n z ∂((μn n).map (i n) : Measure Z)) =
      ∫ x, f n x ∂(μn n : Measure (X n)) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map_of_stronglyMeasurable (hi n).continuous.measurable
        (G n).continuous.stronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ (hGe n))
  have hmapj (n : ℕ) : (∫ z, G n z ∂(ν.map j : Measure Z)) =
      ∫ y, G n (j y) ∂(ν : Measure Y) :=
    integral_map_of_stronglyMeasurable hj.continuous.measurable
      (G n).continuous.stronglyMeasurable
  have hcost : Tendsto (fun n => edist
      (∫ x, f n x ∂(μn n : Measure (X n)))
      (∫ y, G n (j y) ∂(ν : Measure Y))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n => (L : ℝ≥0∞) *
        wassersteinOnePrimal ((μn n).map (i n)) (ν.map j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞))
        hW (Or.inr ENNReal.coe_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => bot_le)
    intro n
    dsimp only
    rw [← hmap n, ← hmapj n]
    exact (edist_integral_le_lipschitz_mul_wassersteinOne _ _ (G n) (hGL n)).trans
      (mul_le_mul' le_rfl (wassersteinOne_le_wassersteinOnePrimal _ _))
  apply tendsto_iff_edist_tendsto_0.mpr
  have hsum := hcost.add (tendsto_iff_edist_tendsto_0.mp hdom)
  simp only [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun n => edist_triangle _ _ _)
end MeasureTheory.ProbabilityMeasure
