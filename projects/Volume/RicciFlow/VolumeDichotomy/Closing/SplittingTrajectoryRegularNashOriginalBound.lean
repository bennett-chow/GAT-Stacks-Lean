/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalDimension
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashRescaledBound
import RicciFlow.VolumeDichotomy.ClosedOriginalSmallAgeKernelCap
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit

/-! # Uniform scalar bounds for actual original regular kernel blowups

The physical small-age cap and the same-law dimension overlap provide
the scalar bound needed by native local parabolic compactness.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- The actual original closed limit supplies the scalar bounds needed by
parabolic compactness for its native regular-coordinate kernel blowups.
The scale sequence and the entire spatial slice share one bound on each
fixed positive-age slab. -/
theorem original_native_rescaled_kernel_eventually_bounded
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (φ : (P.originalOpenPairs none).flow.RegularChart) (p : φ.Carrier)
    (t : φ.times) (ht : (t : ℝ) ∈ φ.openTimes)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hrpos : ∀ j, 0 < r j)
    {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, ∀ σ ∈ Icc a b, ∀ x,
      |regularNativeKernelBlowup φ p t (r j) σ x| ≤ M := by
  let tF : (P.originalOpenPairs none).times := ⟨t, φ.times_subset t.2⟩
  have hdimφ := original_native_regular_chart_dim_four P hdim full hpole hH h17 hthree
    φ p tF ht
  have hI : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full none]
    exact ordConnected_Iio
  have hIl : ∀ s ∈ (P.originalOpenPairs none).times,
      ∃ v ∈ (P.originalOpenPairs none).times, v < s := by
    intro s hs
    have hs' : s < h := (congrArg (fun A : Set ℝ => s ∈ A)
      (P.originalOpenPairs_times full none)).mp hs
    refine ⟨s - 1, ?_, by linarith⟩
    apply (congrArg (fun A : Set ℝ => s - 1 ∈ A)
      (P.originalOpenPairs_times full none)).mpr
    change s - 1 < h
    linarith
  have htime : (P.originalOpenPairs none).times ∈ 𝓝 (t : ℝ) := by
    apply (congrArg (fun A : Set ℝ => A ∈ 𝓝 (t : ℝ))
      (P.originalOpenPairs_times full none)).mpr
    have hbefore : (t : ℝ) < h := (congrArg (fun A : Set ℝ => (t : ℝ) ∈ A)
      (P.originalOpenPairs_times full none)).mp (φ.times_subset t.2)
    exact Iio_mem_nhds hbefore
  have hφtime : φ.times ∈ 𝓝 (t : ℝ) := by
    have hh' := ht.2
    rwa [nhdsWithin_eq_nhds.mpr htime] at hh'
  let z := φ.toSpaceTime (p,t)
  obtain ⟨C,_,cap⟩ := P.original_regular_kernel_cap_of_closed_regularity
    hdim full hpole hH h17 hthree z
  apply regularNativeKernelBlowup_eventually_scalar_bounded hI hIl φ p t hφtime
    (C := C) (τ₀ := 1 / (4 * Real.pi)) (by positivity) ?_ r hrpos ?_ ha
  · intro s hs before small q
    have before' : s < (t : ℝ) := sub_pos.mp before
    have hsmall : 4 * Real.pi * ((t : ℝ) - s) ≤ 1 := by
      have hp : 0 < 4 * Real.pi := by positivity
      have := (lt_div_iff₀ hp).mp small
      nlinarith
    have hk := cap ⟨s,φ.times_subset hs.1⟩ before' hsmall φ hs q
    rw [regularPartHeatKernel_toSpaceTime_eq hI hIl φ z hs before'] at hk
    simpa only [z, RegularChart.toSpaceTime_time, hdimφ, Nat.cast_ofNat,
      show (4 : ℝ) / 2 = 2 by norm_num] using hk
  · exact NNReal.tendsto_coe.mpr hr

end RicciFlow.VolumeDichotomy.Closing
