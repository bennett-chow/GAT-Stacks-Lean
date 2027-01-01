/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeBlowup
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashKernelCap

/-! # The actual kernel cap gives uniform rescaled scalar bounds

The normalization exponent is the genuine native dimension. The original
atlas-dimension producer identifies it with ambient finrank before this
lemma is applied. The cap constant precedes the age and every spatial point.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A scale-independent positive-age scalar bound for the same true native
kernel blowups. Time admission is derived from an actual neighborhood of
the retained time, and no bound on off-chart derivatives is assumed. -/
theorem regularNativeKernelBlowup_eventually_scalar_bounded
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (ht : φ.times ∈ 𝓝 (t : ℝ)) {C τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hcap : ∀ (s : ℝ) (_hs : s ∈ φ.openTimes),
      0 < (t : ℝ) - s → (t : ℝ) - s < τ₀ → ∀ q : φ.Carrier,
        φ.kernelDensity (φ.toSpaceTime (p,t)) s q ≤
          Real.exp (C - (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - s))))
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ σ ∈ Icc a b, ∀ x : φ.Coord,
      |regularNativeKernelBlowup φ p t (r n) σ x| ≤ M := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  have hmin : 0 < min τ₀ ε := lt_min hτ₀ hε
  have hsmall : ∀ᶠ n in atTop, (r n : ℝ) ^ 2 * b < min τ₀ ε := by
    have hc : Tendsto (fun n => (r n : ℝ) ^ 2 * b) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using
        (hr₀.pow 2).mul_const b
    exact hc.eventually (Iio_mem_nhds hmin)
  refine ⟨Real.exp (C - (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * a)),
    Real.exp_pos _, ?_⟩
  filter_upwards [hsmall] with n hn
  intro σ hσ x
  have hrn : (0 : ℝ) < r n := by exact_mod_cast hr n
  have hσpos : 0 < σ := ha.trans_le hσ.1
  have hage : 0 < (r n : ℝ) ^ 2 * σ := by positivity
  have hage_small : (r n : ℝ) ^ 2 * σ < min τ₀ ε :=
    (mul_le_mul_of_nonneg_left hσ.2 (sq_nonneg _)).trans_lt hn
  let s : ℝ := (t : ℝ) - (r n : ℝ) ^ 2 * σ
  have hgap : (t : ℝ) - s = (r n : ℝ) ^ 2 * σ := by dsimp only [s]; ring
  have hsin : s ∈ Metric.ball (t : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |s - (t : ℝ)| = (r n : ℝ) ^ 2 * σ := by
      rw [show s - (t : ℝ) = -((r n : ℝ) ^ 2 * σ) by dsimp only [s]; ring,
        abs_neg, abs_of_pos hage]
    rw [habs]
    exact hage_small.trans_le (min_le_right _ _)
  have hs : s ∈ φ.openTimes := ⟨hball hsin,
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (Metric.isOpen_ball.mem_nhds hsin) hball)⟩
  have hst : s < (t : ℝ) := by rw [← sub_pos, hgap]; exact hage
  have hkt := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2
    (φ.times_subset hs.1) (φ.times_subset t.2) hst
  rw [regularNativeKernelBlowup_eq_actual_density hI hIl φ p t (r n) σ x hs hst]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (φ.kernelDensity_nonneg (φ.toSpaceTime (p,t)) hkt _))]
  have hbound := hcap s hs (by rw [hgap]; exact hage)
    (by rw [hgap]; exact hage_small.trans_le (min_le_left _ _))
  calc
    _ ≤ (r n : ℝ) ^ φ.dim * Real.exp
        (C - (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - s))) :=
      mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (by positivity) _)
    _ = Real.exp (C - (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * σ)) := by
      rw [hgap]
      exact rescaled_normalized_potential_cap φ.dim C (r n) σ hrn hσpos
    _ ≤ Real.exp (C - (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * a)) := by
      apply Real.exp_le_exp.mpr
      have hlog := Real.log_le_log (by positivity : 0 < 4 * Real.pi * a)
        (mul_le_mul_of_nonneg_left hσ.1 (by positivity : 0 ≤ 4 * Real.pi))
      nlinarith [Nat.cast_nonneg (α := ℝ) φ.dim]

end RicciFlow.VolumeDichotomy.Closing
