/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashRetainedSlice

/-! # One-sided pointed Nash transfer for the actual native two-point kernels
At a common retained slice, original regular charts covering almost all of the
limiting recentered mass suffice. The elapsed times may vary with the sequence.
The calculation uses the probability-valued conclusion of Bamler II, Theorem 6.13(b),
and the chartwise kernel convergence in Theorem 9.21.
-/
open Set Filter MeasureTheory Topology Bamler
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal
noncomputable section
universe u v w
namespace BryantBlueprint
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {H : ℝ≥0}

/-- Lower transfer for continuous transformations of the actual recentered potentials. -/
theorem eventually_recentered_test_gt_of_retained_slice
    (hS : Setting P C J H) (x : ∀ o, (P o).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J₀)
    (n : ℕ) {s : ℝ} (hs : ∀ o, s ∈ C.times o) (hg : ∀ o, s < (x o).time)
    (htw : Setting P C (J ∪ {s}) H) {Λ : Type w} (K : Λ → ConvergenceChart P C J)
    (G : ℝ → ℝ) (hG : Continuous G) :
    let τ := fun o => (⟨s, C.subset_domain _ (hs o)⟩ : (P o).times)
    let u := fun o (y : (P o).flow.Slice (τ o)) =>
      (P o).flow.regularPartHeatKernel (x o) ⟨τ o, y⟩
    let μ := fun o => (P o).flow.kernelProbability (τ o) (x o).time (hg o).le (x o).point
    let f := fun o => G ∘ perelmanPotential n (((x o).time : ℝ)-s) (u o)
    (∀ o, Integrable (f o) (μ o).toMeasure) →
    (∃ b : ℝ, ∀ i y, b ≤ f (some i) y) →
    (∀ᵐ y ∂(μ none).toMeasure, 0 < u none y ∧
      ∃ a : Λ, ∃ h : s ∈ interior (K a).lim.times, ∃ p : (K a).lim.Carrier,
        (K a).lim.slice ⟨s, interior_subset h⟩ p = y) →
    ∀ q < ∫ y, f none y ∂μ none, ∀ᶠ i in atTop, q < ∫ y, f (some i) y ∂μ (some i) := by
  intro τ u μ f hi hf hfull q hq
  obtain ⟨b, hb⟩ := hf
  let e (o : Option ℕ) : (P o).flow.Slice (τ o) → C.Space ⟨s, C.subset_ambient none (hs none)⟩ :=
    C.embedding o ⟨s, hs o⟩
  have hme (o : Option ℕ) : Measurable (e o) := (C.continuous_embedding o _).measurable
  have ht := tendsto_recentered_probability_on_retained_slice htw hx (mem_union_right J rfl) hs hg
  have hweak (F : C.Space ⟨s, C.subset_ambient none (hs none)⟩ → ℝ)
      (hL : ∃ L : ℝ≥0, LipschitzWith L F) (hB : ∃ B : ℝ, ∀ z, |F z| ≤ B) :
      Tendsto (fun i => ∫ y, F (e (some i) y) ∂μ (some i)) atTop
        (𝓝 (∫ y, F (e none y) ∂μ none)) := by
    obtain ⟨B, hB⟩ := hB
    have hh := tendsto_iff_forall_lipschitz_integral_tendsto.mp ht F ⟨2*B, fun z w =>
      (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (by linarith [hB z, hB w]))⟩ hL
    have he (o : Option ℕ) : (∫ y, F y ∂((μ o).map (e o)).toMeasure) =
        ∫ y, F (e o y) ∂μ o :=
      integral_map (hme o).aemeasurable hL.choose_spec.continuous.aestronglyMeasurable
    exact ((he none) ▸ hh).congr' (Eventually.of_forall fun i => he (some i))
  have hX : extend (x none) (fun i => x (some i)) = x := funext fun o => by cases o <;> rfl
  have hx' := (pointConvergesWithin_congr (C := C) hX J₀).mpr hx
  have hg₀ : 0 < ((x none).time : ℝ) - s := sub_pos.mpr (hg none)
  have hl : ∀ᵐ y ∂(μ none).toMeasure, ∀ a < f none y, ∃ δ > 0, ∀ᶠ i in atTop,
      ∀ y' : (P (some i)).flow.Slice (τ (some i)), dist (e none y) (e (some i) y') < δ →
        a ≤ f (some i) y' := by
    filter_upwards [hfull] with y hy
    obtain ⟨hp, a, ha, p, rfl⟩ := hy
    apply local_lower_bound_of_subsequence_evaluations
      (Z := C.Space ⟨s, C.subset_ambient none (hs none)⟩)
      (fun i => e (some i)) (fun i => f (some i))
    intro κ hκ ys hy c hc
    have hu := tendsto_recentered_heat_density_of_embedded hS (K a) (x none) (fun i => x (some i))
      hx' κ hκ p ha (hg none) hs htw.converges ys hy
    have hgap := ((hx.1.comp hκ.tendsto_atTop).sub_const s)
    have hbase := (hgap.const_mul (4 * Real.pi)).rpow_const
      (p := -(n:ℝ)/2) (Or.inl (mul_pos (by positivity) hg₀).ne')
    have hden := hu.div hbase (prefactor_pos n hg₀).ne'
    exact (hG.continuousAt.tendsto.comp
      (hden.log (div_pos hp (prefactor_pos n hg₀)).ne').neg).eventually_const_lt hc
      |>.mono fun _ h => h.le
  exact eventually_integral_gt_of_embedded_weak_convergence (fun i => e (some i))
    (fun i => f (some i)) (μ none) (fun i => μ (some i)) (e none)
    (fun _ hc => hc.measurable.comp (hme none)) (fun i _ hc => hc.measurable.comp (hme (some i)))
    hweak (f none) (hi none) (fun i => hi (some i)) hb hl hq


/-- The limiting regular locus has full recentered mass at the chosen time, the source
potentials are uniformly bounded below, and the limit density is positive almost everywhere.
Under these conditions, the liminf of the actual source Nash integrals dominates the limit
Nash integral. The strict sublevel formulation avoids any extended-real integrability convention. -/
theorem eventually_kernelNashIntegral_gt_of_retained_slice
    (hS : Setting P C J H) (x : ∀ o, (P o).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J₀)
    (n : ℕ) {s : ℝ} (hs : ∀ o, s ∈ C.times o) (hg : ∀ o, s < (x o).time)
    (htw : Setting P C (J ∪ {s}) H) {Λ : Type w} (K : Λ → ConvergenceChart P C J) :
    let τ := fun o => (⟨s, C.subset_domain _ (hs o)⟩ : (P o).times)
    let u := fun o (y : (P o).flow.Slice (τ o)) =>
      (P o).flow.regularPartHeatKernel (x o) ⟨τ o, y⟩
    let μ := fun o => (P o).flow.kernelProbability (τ o) (x o).time (hg o).le (x o).point
    let f := fun o => perelmanPotential n (((x o).time : ℝ)-s) (u o)
    (∀ o, Integrable (f o) (μ o).toMeasure) →
    (∃ b : ℝ, ∀ i y, b ≤ f (some i) y) →
    (∀ᵐ y ∂(μ none).toMeasure, 0 < u none y ∧
      ∃ a : Λ, ∃ h : s ∈ interior (K a).lim.times, ∃ p : (K a).lim.Carrier,
        (K a).lim.slice ⟨s, interior_subset h⟩ p = y) →
    ∀ q < kernelNashIntegral (P none).flow n (τ none) (x none).time (hg none) (x none).point
        (u none),
      ∀ᶠ i in atTop, q < kernelNashIntegral (P (some i)).flow n (τ (some i))
        (x (some i)).time (hg (some i)) (x (some i)).point (u (some i)) := by
  intro τ u μ f hi hb hfull q hq
  have hq' : q+n/2 < ∫ y, f none y ∂μ none := by
    change q < (∫ y, f none y ∂μ none) - n/2 at hq
    linarith
  have hh := eventually_recentered_test_gt_of_retained_slice hS x hx n hs hg htw K id
    continuous_id hi hb hfull (q+n/2) hq'
  filter_upwards [hh] with i hi
  change q+n/2 < ∫ y, f (some i) y ∂μ (some i) at hi
  change q < (∫ y, f (some i) y ∂μ (some i)) - n/2
  linarith

end BryantBlueprint
