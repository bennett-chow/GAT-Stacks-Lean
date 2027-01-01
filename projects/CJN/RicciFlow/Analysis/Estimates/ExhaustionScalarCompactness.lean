/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.CountableScalarCompactness
import RicciFlow.Analysis.Estimates.CompatibleScalarLimits

/-! A single scalar limit on an entire compatible proper metric exhaustion.
The common subsequence, original maps and overlap errors remain explicit. The
next radius supplies the local bounds on each closed ball, without a global
boundedness assumption or an energy identification. -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- A compatible countable family of distance approximations yields one
continuous scalar limit on the whole target and one common source subsequence.
The Lipschitz and scalar bounds are local and may grow with the radius. -/
theorem exists_scalar_limit_on_compatible_exhaustion
    {X : ℕ → ℕ → Type*} [∀ m n, PseudoMetricSpace (X m n)]
    [∀ m n, Nonempty (X m n)] {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (z : Y) (R : ℕ → ℝ) (hR : StrictMono R) (hRtop : Tendsto R atTop atTop)
    (F : ∀ m n, X m n → Y)
    (hImage : ∀ m n x, F m n x ∈ Metric.closedBall z (R m))
    (j : ∀ m n, X m n → X (m + 1) n)
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ m n, 0 ≤ δ m n)
    (hδlim : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hεlim : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdist : ∀ m n x y, dist x y ≤ dist (F m n x) (F m n y) + δ m n)
    (hdense : ∀ m n y, y ∈ Metric.ball z (R m) → ∃ x, dist (F m n x) y ≤ δ m n)
    (hclose : ∀ m n x, dist (F m n x) (F (m + 1) n (j m n x)) ≤ ε m n)
    (f : ∀ m n, X m n → ℝ)
    (hfcompat : ∀ m n x, f (m + 1) n (j m n x) = f m n x)
    (L C : ℕ → ℝ≥0) (hLip : ∀ m n, LipschitzWith (L m) (f m n))
    (hbound : ∀ m n x, |f m n x| ≤ C m) :
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (u : Y → ℝ), Continuous u ∧
      (∀ m, LipschitzOnWith (L (m + 1)) u (Metric.closedBall z (R m))) ∧
      (∀ m y, y ∈ Metric.closedBall z (R m) → |u y| ≤ C (m + 1)) ∧
      ∀ m η, 0 < η → ∀ᶠ n in atTop,
        ∀ x : X m (ι n), |f m (ι n) x - u (F m (ι n) x)| < η := by
  obtain ⟨ι, hι, φ, hφ, hφC, hconv⟩ :=
    exists_common_lipschitz_limits_along_distance_approximations
      (fun m => isCompact_closedBall z (R m)) F hImage δ hδ hδlim hdist f L C hLip hbound
  have hcompat (m : ℕ) : EqOn (φ m) (φ (m + 1)) (Metric.ball z (R m)) := by
    apply eqOn_of_uniform_scalar_limits_of_close_maps
      (fun n => F m (ι n)) (fun n x => F (m + 1) (ι n) (j m (ι n) x))
      (fun n => f m (ι n)) (φ m) (φ (m + 1)) (φ m).continuous (φ (m + 1)).continuous
      (fun n => δ m (ι n)) (fun n => ε m (ι n))
      ((hδlim m).comp hι.tendsto_atTop) ((hεlim m).comp hι.tendsto_atTop)
      (fun n y hy => hdense m (ι n) y hy) (fun n x => hclose m (ι n) x) (hconv m)
    intro η hη
    filter_upwards [hconv (m + 1) η hη] with n hn
    intro x
    simpa only [hfcompat] using hn (j m (ι n) x)
  obtain ⟨u, hu, hueq⟩ := exists_continuous_gluing_on_ball_exhaustion z R hR.monotone
    hRtop (fun m => φ m) (fun m => (φ m).continuous) hcompat
  have hin (m : ℕ) : Metric.closedBall z (R m) ⊆ Metric.ball z (R (m + 1)) := by
    intro y hy
    exact hy.trans_lt (hR (Nat.lt_succ_self m))
  refine ⟨ι, hι, u, hu, ?_, ?_, ?_⟩
  · intro m x hx y hy
    rw [hueq (m + 1) (hin m hx), hueq (m + 1) (hin m hy)]
    exact hφ (m + 1) x y
  · intro m y hy
    rw [hueq (m + 1) (hin m hy)]
    exact hφC (m + 1) y
  · intro m η hη
    have hsmall : Tendsto (fun n => (L (m + 1) : ℝ) * ε m (ι n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((hεlim m).comp hι.tendsto_atTop).const_mul (L (m + 1) : ℝ)
    filter_upwards [hconv (m + 1) (η / 2) (half_pos hη),
      hsmall.eventually (gt_mem_nhds (half_pos hη))] with n hn hs
    intro x
    rw [hueq (m + 1) (hin m (hImage m (ι n) x))]
    have ha : |f m (ι n) x - φ (m + 1) (F (m + 1) (ι n) (j m (ι n) x))| < η / 2 := by
      simpa only [hfcompat] using hn (j m (ι n) x)
    have hb : |φ (m + 1) (F (m + 1) (ι n) (j m (ι n) x)) -
        φ (m + 1) (F m (ι n) x)| ≤ (L (m + 1) : ℝ) * ε m (ι n) := by
      exact ((hφ (m + 1)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using hclose m (ι n) x)
          (L (m + 1)).coe_nonneg)
    have hh := abs_sub_le (f m (ι n) x)
      (φ (m + 1) (F (m + 1) (ι n) (j m (ι n) x))) (φ (m + 1) (F m (ι n) x))
    linarith

end RicciFlow.Analysis.Estimates
