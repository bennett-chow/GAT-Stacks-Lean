/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashChartMass
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashMassScaling

/-! # Subprobability of the actual rescaled physical kernel on admitted balls -/
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The locally rescaled kernel times its evolving physical volume density
has mass at most one on every admitted coordinate ball. This is derived
from the actual transition probability; the raw total chart representative
is never asserted to have global subprobability mass. -/
theorem regularNativeKernelBlowup_local_weighted_mass_le_one
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (r : ℝ≥0) (hr : 0 < r) (σ R : ℝ)
    (hs : (t : ℝ) - (r : ℝ) ^ 2 * σ ∈ φ.openTimes)
    (hbefore : (t : ℝ) - (r : ℝ) ^ 2 * σ < (t : ℝ))
    (hball : Metric.closedBall (regularNativeCoordinateCenter φ p) ((r : ℝ) * R) ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target) :
    (∫⁻ x in Metric.ball (0 : φ.Coord) R,
      ENNReal.ofReal (regularNativeKernelBlowup φ p t r σ x *
        chartDensityOnE (I := 𝓡 φ.dim) (φ.metric ((t : ℝ) - (r : ℝ) ^ 2 * σ)) p
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
            (regularNativeCoordinateCenter φ p + (r : ℝ) • x)))) ≤ 1 := by
  let s : ℝ := (t : ℝ) - (r : ℝ) ^ 2 * σ
  let pole := φ.toSpaceTime (p,t)
  let x₀ := regularNativeCoordinateCenter φ p
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let K := fun x : φ.Coord => φ.reflectedKernelChart p pole (-s) x
  let J := fun x : φ.Coord => chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p (e.symm x)
  have hclosed : (∫⁻ x in Metric.closedBall x₀ ((r : ℝ) * R),
      ENNReal.ofReal (K x * J x)) ≤ 1 := by
    have htarget : e ⁻¹' Metric.closedBall x₀ ((r : ℝ) * R) ⊆
        (extChartAt (𝓡 φ.dim) p).target := by
      intro y hy
      have hh := hball hy
      change e.symm (e y) ∈ (extChartAt (𝓡 φ.dim) p).target at hh
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
    have hm := regular_kernel_compact_coordinate_mass_eq hI hIl φ p pole hs hbefore
      (isCompact_closedBall x₀ ((r : ℝ) * R)) htarget
    change (∫⁻ x in Metric.closedBall x₀ ((r : ℝ) * R),
      ENNReal.ofReal (φ.reflectedKernelChart p pole (-s) x *
        chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p (e.symm x))) ≤ 1
    rw [hm]
    let μ := F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time hbefore.le pole.point
    let : IsProbabilityMeasure μ :=
      (F.kernelProbability ⟨s,φ.times_subset hs.1⟩ pole.time hbefore.le pole.point).property
    exact prob_le_one
  have hmass := dilated_slice_mass_le_one (volume : Measure φ.Coord) (r : ℝ)
    (by exact_mod_cast hr) x₀ R K J
    ((lintegral_mono_set Metric.ball_subset_closedBall).trans hclosed)
  have hvalue (x : φ.Coord) : regularNativeKernelBlowup φ p t r σ x =
      (r : ℝ) ^ φ.dim * K (x₀ + (r : ℝ) • x) := by
    unfold regularNativeKernelBlowup parabolicRescaleAt
    change (r : ℝ) ^ φ.dim * φ.reflectedKernelChart p pole
      (-(t : ℝ) + (r : ℝ) ^ 2 * σ) (x₀ + (r : ℝ) • x) = _
    have hclock : -(t : ℝ) + (r : ℝ) ^ 2 * σ = -s := by dsimp only [s]; ring
    rw [hclock]
  simp_rw [hvalue]
  simpa only [regularNativeCoordinate_finrank] using hmass

end RicciFlow.VolumeDichotomy.Closing
