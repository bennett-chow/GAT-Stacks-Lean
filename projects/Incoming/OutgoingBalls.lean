/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import OutgoingCenters
import RicciFlow.Geometry.Measure.IntrinsicSobolevAE
import RicciFlow.Geometry.Measure.IntrinsicBallDyadicVolume
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Positivity

/-! # Uniform outgoing ball masses and simultaneous graph centers

Apply the native Sobolev and dyadic estimates on each smooth slice separately.
The Sobolev constants are fixed before choosing the time or the center.
The cutoff sequence may depend on the slice.
-/

open Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compactly supported Sobolev tests and a sequence of cutoffs of vanishing
energy for the same metric and its own Riemannian volume. -/
def OutgoingSobolev (g : SmoothRiemannianMetric I M) (S q : ℝ) : Prop :=
  let ρ := riemannianVolumeMeasure I M g
  let energy := fun (f : M → ℝ) => ∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂ρ
  (∃ χ : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k)) ∧
    (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
    (∀ᵐ x ∂ρ, Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
    Tendsto (fun k => energy (χ k)) atTop (𝓝 0)) ∧
  ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
    Real.rpow (∫ x, Real.rpow |f x| (2 * q) ∂ρ) (1 / q) ≤
      S * (energy f + ∫ x, (f x) ^ 2 ∂ρ)

variable [PreconnectedSpace M] {T G : Type*} [MeasurableSpace G]
    {Z : T → Type*} [∀ t, MetricSpace (Z t)] {l : Filter T}

/-- Pull the intrinsic lower bound back along the common labels. Only the
inequality from intrinsic distance to completed distance is needed. -/
theorem outgoing_regular_balls (g : T → SmoothRiemannianMetric I M)
    (j : G → M) (a : ∀ t, G → Z t) (μ : T → Measure G) (ν : Measure G)
    [IsFiniteMeasure ν] (dom : ∀ᶠ t in l, μ t ≤ ν)
    (hpush : ∀ᶠ t in l, MeasurePreserving j (μ t) (riemannianVolumeMeasure I M (g t)))
    (hshort : ∀ᶠ t in l, ∀ x y,
      edist (a t x) (a t y) ≤ riemannianEDistOf (g t) (j x) (j y))
    {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (sob : ∀ᶠ t in l, OutgoingSobolev (g t) S q) :
    ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ t in l, ∀ x, c ≤ μ t {y | dist (a t x) (a t y) < r} := by
  intro r hr
  let s := min r 1
  have hs : 0 < s := lt_min hr zero_lt_one
  let c := (Real.rpow (5 * S) (-(q / (q - 1))) * Real.rpow 2 (-(2 * q / (q - 1) ^ 2))) *
    Real.rpow s (2 * q / (q - 1))
  have hc : 0 < c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos (by positivity) hS) _)
      (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos hs _)
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_pos.mpr hc, ?_⟩
  filter_upwards [dom, hpush, hshort, sob] with t hd hp ha ht
  have : IsFiniteMeasure (μ t) := isFiniteMeasure_of_le ν hd
  have : IsFiniteMeasure (riemannianVolumeMeasure I M (g t)) := by
    rw [← hp.map_eq]
    infer_instance
  obtain ⟨⟨χ, hχ, hb, hl, he⟩, hsob⟩ := ht
  have recu := fun p u hu hu' =>
    intrinsic_ball_dyadic_recurrence_of_ae_core_sobolev (g t) hS hq χ hχ hb hl he hsob
      p (r := u) hu hu'
  intro x
  have h := intrinsic_ball_volume_lower_of_dyadic_recurrence (g t) hS hq recu (j x)
    hs (min_le_right r 1)
  have hm : MeasurableSet {z | riemannianEDistOf (g t) (j x) z < ENNReal.ofReal s} := by
    have hcont : Continuous (fun z => riemannianEDistOf (g t) (j x) z) :=
      continuous_riemannianEDist (g t) (j x)
    exact (isOpen_lt hcont continuous_const).measurableSet
  rw [← hp.measure_preimage hm.nullMeasurableSet] at h
  refine h.trans (measure_mono ?_)
  intro y hy
  exact (edist_lt_ofReal.mp ((ha x y).trans_lt hy)).trans_le (min_le_left r 1)

/-- The graph-cover conclusion of the restart argument, with its ball premise
now deduced from the uniform Sobolev constants on the outgoing slices. -/
theorem outgoing_centers_of_sobolev [TopologicalSpace G] [OpensMeasurableSpace G]
    [IsCountablyGenerated l] {Y B : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace B]
    (π : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y)
    (ι : Y → B) (hi : Continuous ι) (hj : Function.Injective ι)
    (ha : ∀ᶠ t in l, Continuous (a t) ∧ DenseRange (a t))
    (hp : ∀ᶠ t in l, Continuous (π t) ∧ ∀ x, π t (a t x) = b x)
    (C : ℝ) (hC : 0 < C)
    (horiz : ∀ᶠ t in l, ∀ x y,
      dist (ι (b x)) (ι (b y)) ≤ C * dist (a t x) (a t y))
    (g : T → SmoothRiemannianMetric I M) (j : G → M)
    (μ : T → Measure G) (ν : Measure G) [IsFiniteMeasure ν]
    (dom : ∀ᶠ t in l, μ t ≤ ν)
    (hpush : ∀ᶠ t in l, MeasurePreserving j (μ t) (riemannianVolumeMeasure I M (g t)))
    (hshort : ∀ᶠ t in l, ∀ x y,
      edist (a t x) (a t y) ≤ riemannianEDistOf (g t) (j x) (j y))
    {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (sob : ∀ᶠ t in l, OutgoingSobolev (g t) S q)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in l, dist (a t x) (a t y) ≤ dist (b x) (b y) + r) :
    ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
      ∀ᶠ t in l, ∀ z, ∃ i, dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r :=
  outgoing_centers π a b ι hi hj ha hp C hC horiz μ ν dom
    (outgoing_regular_balls g j a μ ν dom hpush hshort hS hq sob) upper

end MMPCheck.Projective
