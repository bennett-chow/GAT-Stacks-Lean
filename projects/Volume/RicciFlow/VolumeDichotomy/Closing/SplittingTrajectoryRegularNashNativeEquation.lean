/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeBlowup
import RicciFlow.Analysis.Parabolic.LocalCylinder.EuclideanOperatorBridge

/-! # The actual reflected kernel equation in native nondivergence coordinates -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The true regular two-point kernel satisfies the nondivergence equation,
with the actual reflected metric and volume-rate potential. The evaluation
is interior to the time slab, so the native within-time derivative agrees
with the ordinary derivative; no off-chart regularity is assumed. -/
theorem reflected_regular_kernel_nondivergence_equation
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (x₀ : φ.Coord) {R a b τ₀ τ₂ : ℝ}
    (hball : Metric.closedBall x₀ R ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target)
    (ha : a < τ₀) (hb : τ₂ < b) (h₀ : τ₀ ∈ φ.openTimes)
    (h₂ : τ₂ ∈ φ.openTimes) (h02 : τ₀ < τ₂)
    (pole : F.SpaceTime) (hxp : τ₂ < pole.time)
    {τ : ℝ} (hτ : τ ∈ Ioo (-τ₂) (-τ₀)) {y : φ.Coord} (hy : y ∈ Metric.ball x₀ R) :
    parabolicNondivergenceOperator
      (fun i j q => parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j q)
      (fun i q => parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i q)
      (fun q => parabolicChartPotentialCoefficient (I := 𝓡 φ.dim)
        (fun s z => RicciFlow.Analysis.Heat.Evolving.volumeRateWithin φ.metric a b (-s) z) p q)
      (φ.reflectedKernelChart p pole) (parabolicPoint τ y) = 0 := by
  have heq := (reflectedKernelChart_estimateData hI hIl φ p x₀ hball ha hb
    h₀ h₂ h02 pole hxp).2.1 τ ⟨hτ.1.le, hτ.2.le⟩ y hy
  have hbridge := cylinderOperator_eq_time_sub_euclidean_terms (-τ₂) (-τ₀)
    (fun t y => Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j (parabolicPoint t y)))
    (fun t y i => parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i
      (parabolicPoint t y)) (φ.reflectedKernelChart p pole) (parabolicPoint τ y)
  simp only [parabolicPoint_time, parabolicPoint_space] at hbridge
  rw [hbridge] at heq
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)] at heq
  change parabolicTimeDerivative (φ.reflectedKernelChart p pole) (parabolicPoint τ y) -
      parabolicVariableMatrixLap
        (fun i j q => parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j q)
        (φ.reflectedKernelChart p pole) (parabolicPoint τ y) -
      parabolicDriftTerm
        (fun i q => parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i q)
        (φ.reflectedKernelChart p pole) (parabolicPoint τ y) = _ at heq
  unfold parabolicNondivergenceOperator parabolicVariableMatrixOperator
    parabolicLowerOrderTerm parabolicPotentialTerm
  simp only [Pi.sub_apply, Pi.add_apply, smul_eq_mul, parabolicPoint_time, parabolicPoint_space]
  linarith only [heq]

end RicciFlow.VolumeDichotomy.Closing
