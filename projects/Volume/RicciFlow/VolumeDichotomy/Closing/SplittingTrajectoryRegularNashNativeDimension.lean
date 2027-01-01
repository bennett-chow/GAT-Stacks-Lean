/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashDimension
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeConcentration

/-! # The native regular pole has the ambient atlas dimension

Shrinking-ball concentration chooses one actual earlier slice of positive
transition mass. The full earlier atlas then gives an actual chart overlap.
-/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u v
attribute [local instance] borelOf

/-- The dimension in the native Gaussian blowup is forced by the dimensions
of full-transition-mass earlier charts. No full-mass distinguished-law claim
is substituted for the actual moving-pole transition law. -/
theorem regular_pole_dim_eq_of_full_mass_earlier_atlases
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.openTimes)
    (n : ℕ)
    (hatlas : ∀ (s : I) (hst : s < t),
      ∃ (ι : Type v) (ψ : ι → F.RegularChart) (hs : ∀ i, (s : ℝ) ∈ (ψ i).times),
        (∀ i, (ψ i).Carrier → (ψ i).dim = n) ∧
        F.kernel s t hst.le (φ.slice ⟨t, ht.1⟩ p)
          (⋃ i, range ((ψ i).slice ⟨s, hs i⟩)) = 1) :
    φ.dim = n := by
  obtain ⟨D, hD, τ, hτ, hcon⟩ :=
    regular_pole_exists_shrinking_kernel_ball_concentration hI hIl hH hai φ p t ht
      (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨c, hc, hct⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl φ ht
  obtain ⟨s, hs₀, hst⟩ := exists_between
    (max_lt hct (by linarith : (t : ℝ) - τ < t))
  have hs : s ∈ φ.times := φ.ordConnected_times.out hc ht.1
    ⟨(le_max_left c ((t : ℝ) - τ)).trans hs₀.le, hst.le⟩
  let sI : I := ⟨s, φ.times_subset hs⟩
  let μ := F.kernel sI t hst.le (φ.slice ⟨t, ht.1⟩ p)
  let : IsProbabilityMeasure μ :=
    (F.kernelProbability sI t hst.le (φ.slice ⟨t, ht.1⟩ p)).property
  obtain ⟨ι, ψ, hψ, hdim, hfull⟩ := hatlas sI hst
  have hpos : 0 < μ (range (φ.slice ⟨s, hs⟩)) := by
    have hb := hcon sI hs hst ((le_max_right c ((t : ℝ) - τ)).trans_lt hs₀)
    have hm : μ (φ.slice ⟨s, hs⟩ ''
        riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s))) ≤
        μ (range (φ.slice ⟨s, hs⟩)) := measure_mono (image_subset_range _ _)
    have hh : (0 : ℝ≥0∞) < 1 - ENNReal.ofReal (1 / 2 : ℝ) := by norm_num
    exact hh.trans_le (hb.trans hm)
  exact regularChart_dim_eq_of_positive_mass_and_full_mass_atlas φ hs
    (isLeftAccumulationTime_of_leftOpen hI hIl sI.2) μ ψ hψ n hdim hpos hfull

end RicciFlow.VolumeDichotomy.Closing
