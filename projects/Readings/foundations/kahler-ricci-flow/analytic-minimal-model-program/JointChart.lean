/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointTent
import RicciFlow.Analysis.Distribution.WeakBlock

/-! # Passing from joint currents to the hypotheses for weak extraction

The chart potentials are allowed to be extended by cutoffs. Their values
must match the given nodes on the testing region and parameter strip.
-/

open Filter Set Function
open scoped ContDiff Topology RealInnerProductSpace

namespace MeasureTheory

variable {X E Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [MetricSpace Z]

/-- Geometric inputs at one positive time. In addition to chart, metric
and volume comparisons, require joint positivity and uniform convergence
at the central parameter on the small patch. The metric identity uses
the limiting central potential, with no tent averages or mixed estimates. -/
def HasJointTentCharts (ν : Measure X) (μ : Measure E) (a : X → Z)
    (u : ℕ → X → ℝ → ℝ) : Prop :=
  ∀ x : X, ∀ C : ℝ, 1 < C →
    ∃ (W : Set X) (c : X → E) (ι : E → X) (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
      (J : E → E) (b : E → E → ℝ) (R : ℝ) (V : ℕ → E → ℝ → ℝ) (F : E → ℝ) (e : ℕ → ℝ),
      IsOpen W ∧ x ∈ W ∧ c x = 0 ∧ ContinuousOn c W ∧ LeftInvOn ι c W ∧
      Measure.QuasiMeasurePreserving c (ν.restrict W) μ ∧
      (∀ y ∈ W, ∀ z ∈ W, dist (c y) (c z) ≤ C * dist (a y) (a z)) ∧
      U ∈ 𝓝 (0 : E) ∧ Continuous g ∧ (∀ v, g 0 v v ≤ ‖v‖ ^ 2) ∧
      (∀ f : Lp ℝ 2 ν, LocallyIntegrable (fun y => f (ι y)) μ) ∧
      0 < R ∧ Continuous F ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, HasPositiveJointCurrent μ U R J b (V i) ∧
        ∀ y ∈ U, EqOn (V i y) (u i (ι y)) (Ioo (-R) R) ∧ |V i y 0 - F y| ≤ e i) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∀ y, 0 ≤ φ y) → (∫ y, φ y ∂μ) = 1 → ∀ v : E,
        (∫ y, φ y * b y v ∂μ) + (∫ y, Real.spatialWeight J φ v y * F y ∂μ) =
          (∫ y, φ y * g y v v ∂μ) ∧
        ∃ θ : Lp ℝ 2 ν, ∀ (f : Lp ℝ 2 ν) (h : X → ℝ), f =ᵐ[ν] h →
          (∫ y, fderiv ℝ φ y v * h (ι y) ∂μ) = ⟪θ, f⟫

private theorem diagonal_eq {f g : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (eq : EqOn f g (Icc (-d) d)) : Real.tentDiagonal f d = Real.tentDiagonal g d := by
  unfold Real.tentDiagonal
  rw [eq (show d ∈ Icc (-d) d from ⟨by linarith, le_rfl⟩),
    eq (show -d ∈ Icc (-d) d from ⟨le_rfl, by linarith⟩),
    eq (show (0 : ℝ) ∈ Icc (-d) d from ⟨by linarith, hd.le⟩)]

variable [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {ν : Measure X} {a : X → Z} {u : ℕ → X → ℝ → ℝ} {d : ℕ → ℝ} {B L : ℝ}

/-- Produce the pre-extraction block tests from the current and bounds
on the actual nodes. The error in the central values need not be small
relative to the width. No weak limit appears on either side. -/
theorem HasJointTentCharts.blockTests (data : HasJointTentCharts ν μ a u)
    (hd : Tendsto d atTop (𝓝 0)) (pd : ∀ᶠ i in atTop, 0 < d i)
    (cap : ∀ᶠ i in atTop, ∀ x, Real.tentDiagonal (u i x) (d i) ≤ B / 8)
    (osc : ∀ᶠ i in atTop, ∀ x, ∀ r ∈ Icc (-(d i)) (d i), |u i x r - u i x 0| ≤ L * |r|) :
    HasL2BlockTests ν μ a (fun i x => Real.tentSlope (u i x) (d i)) B := by
  intro x C hC
  obtain ⟨W, c, ι, U, g, J, b, R, V, F, e, op, mem, zero, cont, inv, quasi, near, hU, hg,
    h₀, localInt, hR, hF, he, raw, tests⟩ := data x C hC
  refine ⟨W, c, ι, U, g, op, mem, zero, cont, inv, quasi, near, hU, hg, h₀, localInt, ?_⟩
  intro φ hφ hc hs hp hi v
  obtain ⟨metric, θ, pair⟩ := tests φ hφ hc hs hp hi v
  let ρ := Real.spatialWeight J φ v
  let A := fun i => (∫ y, φ y * b y v ∂μ) + ∫ y, ρ y * Real.tentValue (V i y) (d i) ∂μ
  let D := fun i => ∫ y, φ y * Real.tentDiagonal (V i y) (d i) ∂μ
  have small := hd.eventually (gt_mem_nhds hR)
  have sub (i : ℕ) (sm : d i < R) : Icc (-(d i)) (d i) ⊆ Ioo (-R) R :=
    fun _ hy => ⟨lt_of_lt_of_le (neg_lt_neg sm) hy.1, hy.2.trans_lt sm⟩
  refine ⟨θ, A, D, fun _ => 0, pair, ?_, tendsto_const_nhds, ?_, ?_⟩
  · obtain ⟨hr, sr⟩ := Real.spatialWeight_regular J hφ v
    have cr : HasCompactSupport ρ := hc.of_isClosed_subset (isClosed_tsupport _) sr
    have ir : Integrable ρ μ := hr.integrable_of_hasCompactSupport cr
    have iF : Integrable (fun y => ρ y * F y) μ :=
      (hr.mul hF).integrable_of_hasCompactSupport cr.mul_right
    rw [← metric]
    apply Tendsto.const_add
    apply tendsto_integral_tentValue (u := V) (L := |L|) ir iF hd he
    filter_upwards [raw, pd, small, osc] with i h pos sm var
    have hv := h.1.1
    refine ⟨pos, (hr.mul (continuous_tentValue hv pos)).integrable_of_hasCompactSupport
      cr.mul_right, ?_⟩
    intro y hy
    obtain ⟨matchV, err⟩ := h.2 y (hs (sr (subset_tsupport ρ hy)))
    have eq := matchV.mono (sub i sm)
    have cy : Continuous (V i y) := hv.comp (continuous_const.prodMk continuous_id)
    refine ⟨cy.continuousOn, err, ?_⟩
    intro r hr'
    rw [eq hr', eq (show (0 : ℝ) ∈ Icc (-(d i)) (d i) from ⟨by linarith, pos.le⟩)]
    exact (var _ _ hr').trans (mul_le_mul (le_abs_self _) (abs_le.mpr hr')
      (abs_nonneg _) (abs_nonneg _))
  · filter_upwards [raw, pd, small, cap] with i h pos sm last
    have hv (r : ℝ) : Continuous (fun y => V i y r) :=
      h.1.1.comp (continuous_id.prodMk continuous_const)
    have cv : Continuous (fun y => Real.tentDiagonal (V i y) (d i)) :=
      (((hv _).add (hv _)).sub (continuous_const.mul (hv _))).div_const _
    calc
      D i ≤ ∫ y, φ y * (B / 8) ∂μ := by
        apply integral_mono
        · exact (hφ.continuous.mul cv).integrable_of_hasCompactSupport hc.mul_right
        · exact (hφ.continuous.integrable_of_hasCompactSupport hc).mul_const _
        intro y
        by_cases hy : φ y = 0
        · simp [hy]
        have eq := (h.2 y (hs (subset_tsupport φ hy))).1.mono (sub i sm)
        dsimp only
        rw [diagonal_eq pos eq]
        exact mul_le_mul_of_nonneg_left (last _) (hp y)
      _ = _ := by rw [integral_mul_const, hi, one_mul, add_zero]
  · intro s
    filter_upwards [raw, pd, small] with i h pos sm
    have mix : (∫ y, fderiv ℝ φ y v * Real.tentSlope (u i (ι y)) (d i) ∂μ) =
        ∫ y, fderiv ℝ φ y v * Real.tentSlope (V i y) (d i) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : fderiv ℝ φ y v = 0
      · simp [hy]
      have hy' := hs (tsupport_fderiv_apply_subset ℝ v
        (subset_tsupport (fun z => fderiv ℝ φ z v) hy))
      rw [Real.tentSlope_congr pos ((h.2 y hy').1.mono (sub i sm))]
    rw [mix]
    exact h.1.tent hφ hc hs hp v s pos sm

end MeasureTheory
