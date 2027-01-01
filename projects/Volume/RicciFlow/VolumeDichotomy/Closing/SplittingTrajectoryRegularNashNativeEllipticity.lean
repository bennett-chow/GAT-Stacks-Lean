/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeScaledEquation
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashCoefficients
import RicciFlow.Analysis.LinearAlgebra.Matrix.UniformEllipticity

/-! # Actual uniform parabolicity of the native regular-coordinate blowups -/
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

/-- The actual principal matrix is symmetric at every coordinate point.
The metric Gram matrix is symmetric even before chart admission; its total
inverse retains that symmetry. -/
theorem regularNativeRescaledPrincipal_isHermitian
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (r : ℝ≥0)
    (q : ParabolicPoint φ.Coord) :
    (Matrix.of (fun i j => regularNativeRescaledPrincipal φ p t r i j q)).IsHermitian := by
  let q' := parabolicDilationAt r
    (parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p)) q
  change ((Tensor.Coordinates.chartGramMatrix (φ.metric (-q'.time)) p
    (euclideanChartPoint p q'))⁻¹).IsHermitian
  exact (Tensor.Coordinates.chartGramMatrix_isHermitian (φ.metric (-q'.time)) p
    (euclideanChartPoint p q')).inv


/-- The literal coordinate principal matrix is symmetric even before local
chart admission is used; the inverse Gram convention preserves symmetry. -/
theorem regularNativePrincipal_isHermitian
    (φ : F.RegularChart) (p : φ.Carrier) (q : ParabolicPoint φ.Coord) :
    (Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j q)).IsHermitian := by
  change ((Tensor.Coordinates.chartGramMatrix (φ.metric (-q.time)) p
    (euclideanChartPoint p q))⁻¹).IsHermitian
  exact (Tensor.Coordinates.chartGramMatrix_isHermitian _ _ _).inv

/-- On every fixed compact rescaled cylinder one positive ellipticity
constant works at all sufficiently small scales. It comes from the actual
retained metric Gram matrix and the proved coefficient convergence. -/
theorem regularNative_scaled_principal_eventually_uniformly_elliptic
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) {a b : ℝ}
    (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hat : a < (t : ℝ)) (htb : (t : ℝ) < b)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (K : Set (ℝ × φ.Coord)) (hK : IsCompact K) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ q ∈ K,
      ∀ z : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) → ℝ,
        ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j,
          parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j
            (parabolicPoint (-(t : ℝ) + (r n) ^ 2 * q.1)
              (regularNativeCoordinateCenter φ p + r n • q.2)) * z i * z j := by
  let A := fun n (q : ℝ × φ.Coord) => Matrix.of (fun i j =>
    parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j
      (parabolicPoint (-(t : ℝ) + (r n) ^ 2 * q.1)
        (regularNativeCoordinateCenter φ p + r n • q.2)))
  let G := Tensor.Coordinates.chartGramMatrix (φ.metric t) p p
  have hpos : G.PosDef := regularNativeGramMatrix_posDef φ p t
  apply RicciFlow.Analysis.Matrix.exists_eventual_uniform_coordinate_ellipticity hK
    A (fun _ => G⁻¹) (fun _ _ => continuousOn_const) (fun _ _ => hpos.inv)
  intro i j
  have h := (regularNativeCoefficients_scaled_converge φ p t ha hb hat htb r hr).1 i j
  have hh := tendstoUniformlyOn_of_cPConvergence (h K hK (subset_univ K) 0)
  have hclock (n : ℕ) (s : ℝ) : -((t : ℝ) - (r n) ^ 2 * s) =
      -(t : ℝ) + (r n) ^ 2 * s := by ring
  simpa only [A, G, Matrix.of_apply, hclock] using hh

end RicciFlow.VolumeDichotomy.Closing
