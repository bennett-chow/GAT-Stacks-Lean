/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeScaledEquation
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashCoefficients
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashScaledSmooth

/-! # Smooth convergence of the literal coefficients entering the kernel cylinder equation -/
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual scalar drift coefficients assembled in the canonical Euclidean basis. -/
def regularNativeRescaledDriftVector (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (r : ℝ≥0) (q : ParabolicPoint φ.Coord) : φ.Coord :=
  ∑ i, regularNativeRescaledDrift φ p t r i q •
    EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ i

private theorem reflected_scaled_clock (T ρ s : ℝ) : -(T - ρ ^ 2 * s) = -T + ρ ^ 2 * s := by ring

/-- The exact principal, drift and volume-potential operands in the actual
normalized cylinder PDE converge smoothly on every fixed compact rescaled
set. Their limiting covariance is the inverse of this same physical Gram
matrix; the lower-order terms vanish. -/
theorem regularNativeRescaledCoefficients_converge
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) {a b : ℝ}
    (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hat : a < (t : ℝ)) (htb : (t : ℝ) < b)
    (r : ℕ → ℝ≥0) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) :
    (∀ i j, MapCInfConvergenceOnCompacts (univ : Set (ℝ × φ.Coord))
      (fun n q => regularNativeRescaledPrincipal φ p t (r n) i j (parabolicPoint q.1 q.2))
      (fun _ => (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹ i j)) ∧
    MapCInfConvergenceOnCompacts (univ : Set (ℝ × φ.Coord))
      (fun n q => regularNativeRescaledDriftVector φ p t (r n) (parabolicPoint q.1 q.2))
      (fun _ => 0) ∧
    MapCInfConvergenceOnCompacts (univ : Set (ℝ × φ.Coord))
      (fun n q => regularNativeRescaledPotential φ p t (r n) a b (parabolicPoint q.1 q.2))
      (fun _ => 0) := by
  have h := regularNativeCoefficients_scaled_converge φ p t ha hb hat htb
    (fun n => (r n : ℝ)) hr
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa only [regularNativeRescaledPrincipal, parabolicMatrixCoefficientRescale,
      parabolicDilationAt, parabolicTranslation, parabolicDilation, parabolicPoint_time,
      parabolicPoint_space, reflected_scaled_clock] using h.1 i j
  · simpa only [regularNativeRescaledDriftVector, regularNativeRescaledDrift,
      parabolicDriftCoefficientRescale, parabolicDilationAt, parabolicTranslation,
      parabolicDilation, parabolicPoint_time, parabolicPoint_space, reflected_scaled_clock,
      Finset.smul_sum, smul_smul, smul_eq_mul] using h.2.1
  · simpa only [regularNativeRescaledPotential, parabolicPotentialCoefficientRescale,
      parabolicDilationAt, parabolicTranslation, parabolicDilation, parabolicPoint_time,
      parabolicPoint_space, reflected_scaled_clock, smul_eq_mul] using h.2.2

/-- Only a finite prefix needs to be discarded for smoothness on each
compact cylinder. No global smoothness of a finite-scale chart inverse is
asserted. The physical volume-rate window stays fixed. -/
theorem eventually_regularNativeRescaledCoefficients_smooth_on_compact
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) {a b : ℝ}
    (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hat : a < (t : ℝ)) (htb : (t : ℝ) < b)
    (r : ℕ → ℝ≥0) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (K : Set (ℝ × φ.Coord)) (hK : IsCompact K) :
    ∀ᶠ n in atTop,
      (∀ i j, ContDiffOn ℝ ∞
        (fun q : ℝ × φ.Coord => regularNativeRescaledPrincipal φ p t (r n) i j
          (parabolicPoint q.1 q.2)) K) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × φ.Coord =>
        regularNativeRescaledDriftVector φ p t (r n) (parabolicPoint q.1 q.2)) K ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × φ.Coord =>
        regularNativeRescaledPotential φ p t (r n) a b (parabolicPoint q.1 q.2)) K := by
  obtain ⟨V,hV,hpoint,hA,hB,hc⟩ := regularNativeCoefficients_smooth_near_pole φ p t ha hb hat htb
  have hAprincipal (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) :
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞
        (fun q : ℝ × φ.Coord => regularNativeRescaledPrincipal φ p t (r n) i j
          (parabolicPoint q.1 q.2)) K := by
    have hh := eventually_regular_coordinate_scaled_smooth_on_compact hV (t : ℝ) hpoint
      _ (hA i j) (fun n => (r n : ℝ)) hr 0 K hK
    simpa only [pow_zero, one_smul, regularNativeRescaledPrincipal,
      parabolicMatrixCoefficientRescale, parabolicDilationAt, parabolicTranslation,
      parabolicDilation, parabolicPoint_time, parabolicPoint_space, reflected_scaled_clock] using hh
  have hAll := eventually_all.mpr (fun i => eventually_all.mpr (fun j => hAprincipal i j))
  have hDrift := eventually_regular_coordinate_scaled_smooth_on_compact hV (t : ℝ) hpoint
    _ hB (fun n => (r n : ℝ)) hr 1 K hK
  have hPotential := eventually_regular_coordinate_scaled_smooth_on_compact hV (t : ℝ) hpoint
    _ hc (fun n => (r n : ℝ)) hr 2 K hK
  have hDrift' : ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (fun q : ℝ × φ.Coord => regularNativeRescaledDriftVector φ p t (r n)
        (parabolicPoint q.1 q.2)) K := by
    simpa only [pow_one, regularNativeRescaledDriftVector, regularNativeRescaledDrift,
      parabolicDriftCoefficientRescale, parabolicDilationAt, parabolicTranslation,
      parabolicDilation, parabolicPoint_time, parabolicPoint_space, reflected_scaled_clock,
      Finset.smul_sum, smul_smul, smul_eq_mul] using hDrift
  have hPotential' : ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (fun q : ℝ × φ.Coord => regularNativeRescaledPotential φ p t (r n) a b
        (parabolicPoint q.1 q.2)) K := by
    simpa only [regularNativeRescaledPotential, parabolicPotentialCoefficientRescale,
      parabolicDilationAt, parabolicTranslation, parabolicDilation, parabolicPoint_time,
      parabolicPoint_space, reflected_scaled_clock, smul_eq_mul] using hPotential
  filter_upwards [hAll, hDrift', hPotential'] with n hAn hBn hcn
  exact ⟨hAn,hBn,hcn⟩

end RicciFlow.VolumeDichotomy.Closing
