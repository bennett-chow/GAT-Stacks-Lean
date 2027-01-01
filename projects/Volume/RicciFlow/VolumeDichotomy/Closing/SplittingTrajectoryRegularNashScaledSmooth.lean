/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashScaling

/-! # Eventual smoothness of the actual locally defined rescaled coefficients -/
noncomputable section
open Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- A coefficient smooth only near the retained pole becomes smooth on
any fixed compact rescaled cylinder. Finite initial scales are not required
to be admitted by the original chart. -/
theorem eventually_regular_coordinate_scaled_smooth_on_compact
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ V]
    {U : Set (ℝ × V)} (hU : IsOpen U) (T : ℝ) (hT : (T, (0 : V)) ∈ U)
    (f : ℝ × V → F) (hf : ContDiffOn ℝ ∞ f U)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (d : ℕ)
    (K : Set (ℝ × V)) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (fun q : ℝ × V => (r n) ^ d • f (T - (r n) ^ 2 * q.1, (r n) • q.2)) K := by
  have h := regular_coordinate_scaled_coefficient_converges
    (V := (univ : Set (ℝ × V))) isOpen_univ T (mem_univ _)
    (fun z : ℝ × V => z) contDiffOn_id r hr 0
  have hconv : MapCInfConvergenceOnCompacts (univ : Set (ℝ × V))
      (fun n (q : ℝ × V) => (T - (r n) ^ 2 * q.1, (r n) • q.2))
      (fun _ => (T, (0 : V))) := by
    simpa only [pow_zero, one_smul] using h
  have hadmit := hconv.eventually_mapsTo hK (subset_univ K) continuousOn_const
    hU (fun _ _ => hT)
  filter_upwards [hadmit] with n hn
  have hmap : ContDiff ℝ ∞
      (fun q : ℝ × V => (T - (r n) ^ 2 * q.1, (r n) • q.2)) := by fun_prop
  exact (hf.comp hmap.contDiffOn hn).const_smul _

end RicciFlow.VolumeDichotomy.Closing
