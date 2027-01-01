/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeConvergence

/-!
# Strong canonical-slope convergence of exact Lipschitz recovery

Exact scalar and energy recovery forces strong convergence of actual raw slopes
when they are L2. Discarding a finite initial segment always gives this condition.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Every finite raw-slope recovery with exact energy converges strongly to
its actual canonical minimal relaxed slope. -/
theorem tendsto_slope_of_cheegerEnergy_recovery {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (hK : ∀ n, LipschitzWith (K n) (f n))
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hs : ∀ n, MemLp (fun x => (asymptoticLipschitz (f n) x).toReal) 2 μ)
    (hlim : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u))
    (hE : Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u))) :
    Tendsto (fun n => (hs n).toLp (fun x => (asymptoticLipschitz (f n) x).toReal))
      atTop (𝓝 (minimalRelaxedSlope u hu)) := by
  refine tendsto_relaxedSlope_of_energy_convergence (fun n => (hf n).toLp (f n)) _
    (fun n => ?_) u hu hlim ?_
  · apply subset_closure
    refine ⟨f n, K n, hK n, hf n, rfl, ?_⟩
    filter_upwards [(hs n).coeFn_toLp] with x hx
    exact hx.symm.le
  · convert hE using 1
    funext n
    exact (lipschitzPreEnergy_eq_half_norm_slope_toLp_sq (hK n) (hs n)).symm

/-- Every exact scalar and Cheeger-energy recovery has a subsequence whose
raw slopes belong to L2 and converge to the canonical slope. -/
theorem exists_subsequence_slope_tendsto_minimalRelaxedSlope {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (hK : ∀ n, LipschitzWith (K n) (f n))
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hlim : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u))
    (hE : Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ hs : ∀ n, MemLp (fun x => (asymptoticLipschitz (f (σ n)) x).toReal) 2 μ,
        Tendsto (fun n => (hs n).toLp
          (fun x => (asymptoticLipschitz (f (σ n)) x).toReal))
          atTop (𝓝 (minimalRelaxedSlope u hu)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hu)))
  have hs (n : ℕ) : MemLp (fun x => (asymptoticLipschitz (f (n + N)) x).toReal) 2 μ :=
    (memLp_asymptoticLipschitz_toReal_iff (hK (n + N))).mpr
      (hN (n + N) (Nat.le_add_left N n)).ne
  refine ⟨fun n => n + N, strictMono_id.add_const N, hs, ?_⟩
  exact tendsto_slope_of_cheegerEnergy_recovery u hu (fun n => f (n + N))
    (fun n => K (n + N)) (fun n => hK (n + N)) (fun n => hf (n + N)) hs
    (hlim.comp (tendsto_add_atTop_nat N)) (hE.comp (tendsto_add_atTop_nat N))
end MeasureTheory
