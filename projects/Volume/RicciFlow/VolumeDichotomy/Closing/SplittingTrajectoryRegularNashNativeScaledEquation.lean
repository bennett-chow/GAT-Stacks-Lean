/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeEquation
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashAmplitude

/-! # The true normalized kernel equation on every admitted blowup patch -/
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual principal matrix under the retained physical dilation. -/
def regularNativeRescaledPrincipal (φ : F.RegularChart) (p : φ.Carrier)
    (t : φ.times) (r : ℝ≥0) :=
  parabolicMatrixCoefficientRescale r
    (parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p))
    (fun i j q => parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j q)

/-- The actual first-order coefficient and its required scale factor. -/
def regularNativeRescaledDrift (φ : F.RegularChart) (p : φ.Carrier)
    (t : φ.times) (r : ℝ≥0) :=
  parabolicDriftCoefficientRescale r
    (parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p))
    (fun i q => parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i q)

/-- The actual evolving-volume potential on the original physical slab. -/
def regularNativeRescaledPotential (φ : F.RegularChart) (p : φ.Carrier)
    (t : φ.times) (r : ℝ≥0) (a b : ℝ) :=
  parabolicPotentialCoefficientRescale r
    (parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p))
    (fun q => parabolicChartPotentialCoefficient (I := 𝓡 φ.dim)
      (fun s z => RicciFlow.Analysis.Heat.Evolving.volumeRateWithin φ.metric a b (-s) z) p q)

/-- The actual normalized kernel solves the scaled nondivergence equation.
Only literal native chart and metric-slab admission is assumed. -/
theorem regularNativeKernelBlowup_nondivergence_equation
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (r : ℝ≥0) (hr : 0 < r)
    {R a b τ₀ τ₂ σ : ℝ} {y : φ.Coord}
    (hball : Metric.closedBall (regularNativeCoordinateCenter φ p) R ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target)
    (ha : a < τ₀) (hb : τ₂ < b) (h₀ : τ₀ ∈ φ.openTimes)
    (h₂ : τ₂ ∈ φ.openTimes) (h02 : τ₀ < τ₂) (hpt : τ₂ < (t : ℝ))
    (hσ : -(t : ℝ) + (r : ℝ) ^ 2 * σ ∈ Ioo (-τ₂) (-τ₀))
    (hy : regularNativeCoordinateCenter φ p + (r : ℝ) • y ∈
      Metric.ball (regularNativeCoordinateCenter φ p) R) :
    parabolicNondivergenceOperator (regularNativeRescaledPrincipal φ p t r)
      (regularNativeRescaledDrift φ p t r) (regularNativeRescaledPotential φ p t r a b)
      (regularNativeKernelBlowup φ p t r) (parabolicPoint σ y) = 0 := by
  let z := φ.toSpaceTime (p,t)
  let p₀ := parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p)
  let q := parabolicPoint σ y
  let A := fun i j q => parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j q
  let B := fun i q => parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i q
  let c := fun q => parabolicChartPotentialCoefficient (I := 𝓡 φ.dim)
    (fun s z => RicciFlow.Analysis.Heat.Evolving.volumeRateWithin φ.metric a b (-s) z) p q
  let v := parabolicRescaleAt r p₀ (φ.reflectedKernelChart p z)
  have heq := reflected_regular_kernel_nondivergence_equation hI hIl φ p
    (regularNativeCoordinateCenter φ p) hball ha hb h₀ h₂ h02 z hpt hσ hy
  have hsmooth := (reflectedKernelChart_estimateData hI hIl φ p
    (regularNativeCoordinateCenter φ p) hball ha hb h₀ h₂ h02 z hpt).1
  have htarget := hball (Metric.ball_subset_closedBall hy)
  have hU : IsOpen ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p).target) :=
    (isOpen_extChartAt_target p).preimage
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm.continuous
  have hpoint := hsmooth.contDiffAt
    (prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2) (hU.mem_nhds htarget))
  have hmap : ContDiff ℝ ∞ (fun x : φ.Coord =>
      (-(t : ℝ) + (r : ℝ) ^ 2 * σ, regularNativeCoordinateCenter φ p + (r : ℝ) • x)) := by
    fun_prop
  have hcomp := ContDiffAt.comp
    (f := fun x : φ.Coord => (-(t : ℝ) + (r : ℝ) ^ 2 * σ,
      regularNativeCoordinateCenter φ p + (r : ℝ) • x))
    (g := Function.uncurry (φ.reflectedKernelChart p z)) y hpoint hmap.contDiffAt
  have hvSmooth : ContDiffAt ℝ ∞ (v σ) y := hcomp
  have hv : ContDiffAt ℝ 2 (v σ) y := hvSmooth.of_le (by norm_num)
  change parabolicNondivergenceOperator (parabolicMatrixCoefficientRescale r p₀ A)
    (parabolicDriftCoefficientRescale r p₀ B) (parabolicPotentialCoefficientRescale r p₀ c)
    (fun s x => (r : ℝ) ^ φ.dim * v s x) q = 0
  rw [parabolicNondivergenceOperator_const_mul _ _ _ _ _ _ hv,
    parabolicNondivergenceOperator_rescaleAt_positive r hr]
  change (r : ℝ) ^ φ.dim * ((r : ℝ) ^ 2 *
    parabolicNondivergenceOperator A B c (φ.reflectedKernelChart p z)
      (parabolicDilationAt r p₀ q)) = 0
  have heq' : parabolicNondivergenceOperator A B c (φ.reflectedKernelChart p z)
      (parabolicDilationAt r p₀ q) = 0 := heq
  rw [heq', mul_zero, mul_zero]

end RicciFlow.VolumeDichotomy.Closing
