/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAnchorMean
import OriginalUniformTranslationSources

/-! # Uniform potential control near a compact anchor set -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

universe uE uV uW

/-- Fix one law for all charts, including the spatial bound. -/
def nativeSpatialLaw {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] (ρ π : Measure E) (C L : ℝ) : Prop :=
  nativeDiscLaw ρ π C ∧ nativeChartEstimates.{uE, uV, uW} ρ π ∧ 0 < L ∧
  ∀ (u : E → ℝ) (M t : ℝ), Measurable u → 0 ≤ M → (∀ x, |u x| ≤ M) → 0 < t →
    let P := fun x => ∫ w, u (x + t • w) ∂π
    (∀ x, |P x| ≤ M) ∧ ∀ x y, |P x - P y| ≤ L * M / t * dist x y

/-- One vanishing error controls the outer excess, all means
and their endpoint difference. No continuity through the
singular set is required. -/
def nativeAnchorLimitContract : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (π : Measure E) (C L : ℝ), nativeSpatialLaw.{uE, uV, uW} ρ π C L ∧
      ∀ (K : Set E) (v : E → ℝ) (a J R : ℝ), IsCompact K → Measurable v → 0 ≤ J → 0 < R →
        (∀ p ∈ K, v p = a ∧ UpperSemicontinuousAt v p) →
        (∃ M : ℝ, ∀ p ∈ K, ∀ z ∈ Metric.ball p R, |v z| ≤ M) →
        (∀ p ∈ K, ∀ z ∈ Metric.ball p R,
          v p ≤ Real.circleAverage (fun c : ℂ => v (p + c • (z - p))) 0 1) →
        let V := fun x (t : ℝ) => ∫ w, v (x + t • w) ∂π
        ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
          ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ e r ∧
            ∀ p ∈ K, (∀ z ∈ Metric.closedBall p (Real.sqrt r), v z ≤ a + e r) ∧
            ∀ x, dist x p ≤ J * r →
              (∀ t ∈ Icc r (Real.sqrt r), |V x t - a| ≤ e r) ∧
              |V x (Real.sqrt r) - V x r| ≤ e r

open Metric

private theorem uniform_upper_error {E : Type*} [MetricSpace E]
    (K : Set E) (v : E → ℝ) (a : ℝ) (hk : IsCompact K)
    (ha : ∀ p ∈ K, v p = a ∧ UpperSemicontinuousAt v p)
    (s : ℝ → ℝ) (hs : Tendsto s (𝓝[>] 0) (𝓝 0)) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ b r ∧
        ∀ p ∈ K, ∀ z ∈ closedBall p (s r), v z ≤ a + b r := by
  let S := fun r => insert 0 {t : ℝ | ∃ p ∈ K, ∃ z ∈ closedBall p (s r), v z - a = t}
  have hub (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ε ∈ upperBounds (S r) := by
    have hsub : K ⊆ interior {z | v z < a + ε} := by
      intro p hp
      apply mem_interior_iff_mem_nhds.mpr
      exact (upperSemicontinuousAt_iff.mp (ha p hp).2) (a + ε)
        (by rw [(ha p hp).1]; linarith)
    obtain ⟨δ, hδ, hd⟩ := hk.exists_cthickening_subset_open isOpen_interior hsub
    filter_upwards [hs.eventually (gt_mem_nhds hδ)] with r hr
    rintro t (rfl | ⟨p, hp, z, hz, rfl⟩)
    · exact hε.le
    · have h : v z < a + ε := interior_subset (s := {z | v z < a + ε})
        (hd (closedBall_subset_cthickening hp δ (closedBall_subset_closedBall
          (show s r ≤ δ from le_of_lt hr) hz)))
      linarith
  have hbd : ∀ᶠ r in 𝓝[>] (0 : ℝ), BddAbove (S r) :=
    (hub 1 zero_lt_one).mono fun r hr => ⟨1, hr⟩
  refine ⟨fun r => sSup (S r), Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [hbd, hub (ε / 2) (half_pos hε)] with r hr he
    have h0 : 0 ∈ S r := Or.inl rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup hr h0)]
    exact (csSup_le ⟨0, h0⟩ (fun _ h => he h)).trans_lt (half_lt_self hε)
  · filter_upwards [hbd] with r hr
    refine ⟨le_csSup hr (Or.inl rfl), fun p hp z hz => ?_⟩
    exact sub_le_iff_le_add'.mp (le_csSup hr (Or.inr ⟨p, hp, z, hz, rfl⟩))

/-- The same compact upper error controls every comparison
ball. The lower estimate uses the anchor even when the actual
sampling center is displaced, with no lower continuity input. -/
theorem native_anchor_limit : nativeAnchorLimitContract.{uE, uV, uW} := by
  intro E _ _ _ _ _ ρ _
  obtain ⟨π, C, L, hπ, hc, hL, hl⟩ := native_lipschitz_law.{uE, uV, uW} ρ
  refine ⟨π, C, L, ⟨hπ, hc, hL, hl⟩, ?_⟩
  intro K v a J R hk hv hJ hR ha hb hsub V
  let s := fun r => Real.sqrt r * (J + 1)
  have hs : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    simpa [s] using
      (Real.continuous_sqrt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul_const
        (J + 1)
  obtain ⟨b, hlim, he⟩ := uniform_upper_error K v a hk ha s hs
  let D := C * ρ.real (Metric.ball 0 (J + 1))
  have hD : 0 ≤ D := mul_nonneg hπ.1.le measureReal_nonneg
  refine ⟨fun r => (1 + D) * b r, by simpa using hlim.const_mul (1 + D), ?_⟩
  filter_upwards [he, hs.eventually (gt_mem_nhds hR), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr hsR hr0 hr1
  change 0 < r at hr0
  change r < 1 at hr1
  have hrs : r ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hb0 := hr.1
  have hbD := mul_nonneg hD hb0
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hs' : Real.sqrt r ≤ s r := by
    unfold s
    nlinarith [Real.sqrt_nonneg r]
  constructor
  · intro z hz
    exact (hr.2 p hp z (closedBall_subset_closedBall hs' hz)).trans (by linarith)
  intro x hx
  obtain ⟨M, hm⟩ := hb
  have hu (t : ℝ) (ht : t ∈ Icc r (Real.sqrt r)) :
      a + b r - V x t ∈ Icc 0 (D * b r) := by
    have hts : t * (J + 1) ≤ s r := mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hB : Metric.ball p (t * (J + 1)) ⊆ Metric.ball p R :=
      ball_subset_ball (hts.trans (le_of_lt hsR))
    rw [← (ha p hp).1]
    exact native_anchor_mean ρ π C hπ v p x J t (b r) hJ (hr0.trans_le ht.1)
      (hx.trans (mul_le_mul_of_nonneg_left ht.1 hJ)) hv
      ⟨M, fun z hz => hm p hp z (hB hz)⟩ (fun z hz => hsub p hp z (hB hz))
      (fun z hz => by
        rw [(ha p hp).1]
        exact hr.2 p hp z (closedBall_subset_closedBall hts (ball_subset_closedBall hz)))
  constructor
  · intro t ht
    obtain ⟨h₁, h₂⟩ := hu t ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨h₁, h₂⟩ := hu r (left_mem_Icc.mpr hrs)
    obtain ⟨h₃, h₄⟩ := hu _ (right_mem_Icc.mpr hrs)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_anchor_limit))

end DifferentialGeometry.PDE.RicciFlow
end
