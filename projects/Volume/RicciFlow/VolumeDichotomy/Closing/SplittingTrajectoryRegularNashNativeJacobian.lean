/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeDensity
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashScaledSmooth

/-! # Eventual admitted smoothness of the physical rescaled chart density -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- On every fixed rescaled compact set the genuine physical Jacobian is
smooth after a finite prefix. This is only local admitted smoothness, and
does not assert smoothness of a total inverse chart outside its target. -/
theorem eventually_regularNativeDensity_scaled_smooth_on_compact
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) {a b : ℝ}
    (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hat : a < (t : ℝ)) (htb : (t : ℝ) < b)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (K : Set (ℝ × φ.Coord)) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (fun q : ℝ × φ.Coord => chartDensityOnE (φ.metric ((t : ℝ) - (r n)^2 * q.1)) p
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
          (regularNativeCoordinateCenter φ p + r n • q.2))) K := by
  let U : Set φ.Coord :=
    (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p).target
  let V : Set (ℝ × φ.Coord) := Ioo a b ×ˢ
    ((fun x : φ.Coord => regularNativeCoordinateCenter φ p + x) ⁻¹' U)
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
    (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm.continuous
  have hV : IsOpen V := isOpen_Ioo.prod (hU.preimage (by fun_prop))
  have hcenter : regularNativeCoordinateCenter φ p ∈ U := by
    change (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
      (toEuclidean ((extChartAt (𝓡 φ.dim) p) p)) ∈ (extChartAt (𝓡 φ.dim) p).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target p
  have hpoint : ((t : ℝ), (0 : φ.Coord)) ∈ V :=
    ⟨⟨hat, htb⟩, by
      change regularNativeCoordinateCenter φ p + 0 ∈ U
      simpa only [add_zero] using hcenter⟩
  have hab : a < b := hat.trans htb
  let D := RealTimeInterval.closed a b hab.le
  have hS := φ.isRicciFlowOn.isSolutionOn_closed_of_ordConnected
    φ.ordConnected_times ha hb hab
  have hg : MetricFamilySmoothOn (I := 𝓡 φ.dim) (M := φ.Carrier) D φ.metric :=
    hS.smoothMetric
  have hd := chartDensityOnE_family_contDiffOn hg (Subset.rfl : Ioo a b ⊆ D.regular) p
  let j (q : ℝ × φ.Coord) := chartDensityOnE (φ.metric q.1) p
    ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
      (regularNativeCoordinateCenter φ p + q.2))
  let f : ℝ × φ.Coord → ℝ × EuclideanSpace ℝ (Fin φ.dim) := fun q =>
    (q.1, (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
      (regularNativeCoordinateCenter φ p + q.2))
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hm : MapsTo f V (Ioo a b ×ˢ (extChartAt (𝓡 φ.dim) p).target) :=
    fun q hq => ⟨hq.1, hq.2⟩
  have hj : ContDiffOn ℝ ∞ j V := by
    simpa only [j, f, Function.comp_def] using hd.comp hf.contDiffOn hm
  have hs := eventually_regular_coordinate_scaled_smooth_on_compact
    hV (t : ℝ) hpoint j hj r hr 0 K hK
  simpa only [pow_zero,one_smul,j] using hs

end RicciFlow.VolumeDichotomy.Closing
