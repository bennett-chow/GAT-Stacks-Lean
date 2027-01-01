/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FineBallCompactness
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # A whole compact physically marked band survives in the limiting measured slice -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- A common weak correspondence recovers a single limit marking on an entire
compact parameter space from uniform spatial Lipschitz control and positive mass
of every small physical ball. Mass constants may depend on the marked point. -/
theorem exists_uniform_slice_marking_of_ball_mass
    {X Y Z : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure Y) {e : Y → Z} (he : Isometry e) (ν : ℕ → ProbabilityMeasure Z)
    (hν : Tendsto ν atTop (𝓝 (μ.map e))) (F : ℕ → X → Z) (L : ℝ≥0)
    (hL : ∀ n, LipschitzWith L (F n))
    (hb : ∀ x : X, ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, c ≤ (ν n : Measure Z) (ball (F n x) r)) :
    ∃ (κ : ℕ → ℕ) (u : X → Y), StrictMono κ ∧ LipschitzWith L u ∧
      TendstoUniformly (fun n => F (κ n)) (e ∘ u) atTop := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hpt (x : X) : ∃ y : Y, Tendsto (fun n => F n x) (U : Filter ℕ) (𝓝 (e y)) := by
    obtain ⟨y, hcomp, hy⟩ := exists_compact_tracks_of_fine_ball_mass μ he ν hν _ (hb x)
    obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds' (U.map y)
      (show closure (range y) ∈ U.map y from
        show ∀ᶠ n in (U : Filter ℕ), y n ∈ closure (range y) from
          Eventually.of_forall fun n => subset_closure (mem_range_self n))
    have hyz : Tendsto y (U : Filter ℕ) (𝓝 z) := hz
    refine ⟨z, ((he.continuous.tendsto _).comp hyz).congr_dist ?_⟩
    exact (hy.mono_left hU).congr fun n => dist_comm _ _
  choose u hu using hpt
  have hlu : LipschitzWith L u := LipschitzWith.of_dist_le_mul fun x y => by
    rw [← he.dist_eq]
    exact le_of_tendsto ((hu x).dist (hu y)) (Eventually.of_forall fun n => (hL n).dist_le_mul x y)
  have hequi := (LipschitzWith.uniformEquicontinuous F L hL).equicontinuous
  have hsing : TendstoUniformly F (e ∘ u) (U : Filter ℕ) :=
    UniformFun.tendsto_iff_tendstoUniformly.mp
      ((hequi.tendsto_uniformFun_iff_pi (U : Filter ℕ) (e ∘ u)).mpr (tendsto_pi_nhds.mpr hu))
  have hevent (j : ℕ) : ∃ᶠ n in atTop, ∀ x, dist (e (u x)) (F n x) < 1 / ((j : ℝ) + 1) :=
    ((Metric.tendstoUniformly_iff.mp hsing) _ (Nat.one_div_pos_of_nat (n := j))).frequently.mono
      (fun _ h => h) |>.filter_mono hU
  obtain ⟨κ, hκ, hclose⟩ := extraction_forall_of_frequently hevent
  refine ⟨κ, u, hκ, hlu, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
  exact fun x => (hclose n x).trans hn

/-- A physical two-sided distance bound survives in the same single marking.
In particular a positive lower bound gives a topological embedding of the
entire compact band, including its transverse sphere. -/
theorem isEmbedding_of_uniform_lower_dist {X Y Z : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] [MetricSpace Z] {F : ℕ → X → Z}
    {e : Y → Z} {u : X → Y} (hu : Continuous u)
    (hF : TendstoUniformly F (e ∘ u) atTop) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, ∀ᶠ n in atTop, c * dist x y ≤ dist (F n x) (F n y)) :
    Topology.IsEmbedding u := by
  apply (hu.isClosedEmbedding ?_).isEmbedding
  intro x y h
  have hbound := ge_of_tendsto ((hF.tendsto_at x).dist (hF.tendsto_at y)) (hlo x y)
  change c * dist x y ≤ dist (e (u x)) (e (u y)) at hbound
  rw [h, dist_self] at hbound
  exact dist_le_zero.mp (nonpos_of_mul_nonpos_right hbound hc)

end BryantBlueprint.SphericalEnd
