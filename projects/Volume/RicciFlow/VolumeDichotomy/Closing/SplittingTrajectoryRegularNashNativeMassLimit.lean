/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeLimit
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeDensity
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatConcentration
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LimitIdentities

/-! # Local Fatou estimates for the rescaled physical kernel densities -/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Topology ENNReal Manifold ContDiff NNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
/-- The prelimit densities need only be measurable and have mass at most one
on each fixed ball after a ball-dependent finite prefix. In particular no
claim about the total mass of a globally extended chart representative is
needed. -/
theorem lintegral_limit_le_one_of_eventual_local_subprobability_densities
    (m : Measure X) (p : X) (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hlocal : ∀ R : ℕ, ∀ᶠ n in atTop,
      AEMeasurable (f n) (m.restrict (Metric.ball p (R : ℝ))) ∧
        (∫⁻ x in Metric.ball p (R : ℝ), f n x ∂m) ≤ 1)
    (hconv : ∀ x : X, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∫⁻ x, g x ∂m ≤ 1 := by
  have hball (R : ℕ) : (∫⁻ x in Metric.ball p (R : ℝ), g x ∂m) ≤ 1 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlocal R)
    apply lintegral_limit_le_one_of_subprobability_densities
      (m.restrict (Metric.ball p (R : ℝ))) (fun n => f (n + N)) g
    · intro n
      exact (hN (n + N) (Nat.le_add_left _ _)).1
    · exact ae_of_all _ (fun x => (hconv x).comp (tendsto_add_atTop_nat N))
    · exact Eventually.of_forall (fun n => (hN (n + N) (Nat.le_add_left _ _)).2)
  have hdir : Directed (· ⊆ ·) (fun R : ℕ => Metric.ball p (R : ℝ)) := by
    intro i j
    refine ⟨max i j,Metric.ball_subset_ball ?_,Metric.ball_subset_ball ?_⟩
    · exact_mod_cast le_max_left i j
    · exact_mod_cast le_max_right i j
  have hsup := setLIntegral_iUnion_of_directed (μ := m) g hdir
  rw [Metric.iUnion_ball_nat,Measure.restrict_univ] at hsup
  rw [hsup]
  exact iSup_le hball

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The true rescaled kernel and its physical volume Jacobian have the
same-pole local density limit on the retained subsequence. The Jacobian
is a density factor, and is not inserted into the heat potential. -/
theorem RegularNativeKernelBlowupLimit.weighted_density_tendsto
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {σ : ℝ} (hσ : 0 < σ) (x : φ.Coord) :
    Tendsto (fun n => ENNReal.ofReal
      (regularNativeKernelBlowup φ p t (r (B.subsequence n)) σ x *
        chartDensityOnE (φ.metric ((t : ℝ) - (r (B.subsequence n) : ℝ)^2 * σ)) p
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
            (regularNativeCoordinateCenter φ p + (r (B.subsequence n) : ℝ) • x))))
      atTop (𝓝 (ENNReal.ofReal (B.kernelLimit σ x *
        Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det))) := by
  let S : Set (ℝ × φ.Coord) := Ioi 0 ×ˢ univ
  have hq : (σ,x) ∈ S := ⟨hσ,mem_univ _⟩
  have hu := MapCInfConvergenceOnCompacts.tendsto_comp
    (isOpen_Ioi.prod isOpen_univ) B.converges
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (σ,x)) atTop (𝓝 (σ,x)))
    hq (B.smooth.continuousOn (σ,x) hq)
  have hj := regularNativeDensity_scaled_converge φ p t hc hd hct htd
    (fun n => (r n : ℝ)) hlim
  have hjpoint := MapCInfConvergenceOnCompacts.tendsto_comp isOpen_univ hj
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (σ,x)) atTop (𝓝 (σ,x)))
    (mem_univ _) continuousWithinAt_const
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hu.mul (hjpoint.comp B.strictMono.tendsto_atTop))

end RicciFlow.VolumeDichotomy.Closing
