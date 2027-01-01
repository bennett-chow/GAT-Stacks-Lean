/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeBlowup
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashScaling
import RicciFlow.Geometry.Metric.Family.AdjointChartCoefficients

/-! # The actual kernel coefficients are smooth near the retained pole

The time reflection, fixed chart center and volume-rate potential are the
ones occurring in the native regular kernel equation. No independent smooth
coefficient family is postulated.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {J : Set ℝ} {F : MetricFlow.{u} J}

/-- A genuine physical chart slab produces one open coefficient neighborhood
of the same pole. This is the geometric input to the shrinking-parameter
smooth convergence theorem. -/
theorem regularNativeCoefficients_smooth_near_pole
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) {a b : ℝ}
    (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hat : a < (t : ℝ)) (htb : (t : ℝ) < b) :
    let A := fun q : ℝ × φ.Coord => fun i j =>
      parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j
        (parabolicPoint (-q.1) (regularNativeCoordinateCenter φ p + q.2))
    let B := fun q : ℝ × φ.Coord =>
      ∑ i, parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i
        (parabolicPoint (-q.1) (regularNativeCoordinateCenter φ p + q.2)) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ i
    let c := fun q : ℝ × φ.Coord => parabolicChartPotentialCoefficient (I := 𝓡 φ.dim)
      (fun s y => RicciFlow.Analysis.Heat.Evolving.volumeRateWithin φ.metric a b (-s) y) p
        (parabolicPoint (-q.1) (regularNativeCoordinateCenter φ p + q.2))
    ∃ V : Set (ℝ × φ.Coord), IsOpen V ∧ ((t : ℝ), 0) ∈ V ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun q => A q i j) V) ∧
      ContDiffOn ℝ ∞ B V ∧ ContDiffOn ℝ ∞ c V := by
  intro A B c
  let U : Set φ.Coord := (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
    (extChartAt (𝓡 φ.dim) p).target
  let V : Set (ℝ × φ.Coord) := Ioo a b ×ˢ
    ((fun x : φ.Coord => regularNativeCoordinateCenter φ p + x) ⁻¹' U)
  have hU : IsOpen U :=
    (isOpen_extChartAt_target p).preimage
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
  have hg := φ.isRicciFlowOn.locallySmooth a ha b hb hab.le
  have hs := RicciFlow.Geometry.Metric.Family.reflected_adjoint_chart_coefficients_contDiffOn
    φ.metric (c := -b) (d := -a) hab hg (by linarith) (by linarith) p
  let f : ℝ × φ.Coord → ℝ × φ.Coord :=
    fun q => (-q.1, regularNativeCoordinateCenter φ p + q.2)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hm : MapsTo f V (Icc (-b) (-a) ×ˢ U) := by
    intro q hq
    exact ⟨⟨by dsimp [f]; linarith [hq.1.2], by dsimp [f]; linarith [hq.1.1]⟩, hq.2⟩
  refine ⟨V, hV, hpoint, ?_, ?_, ?_⟩
  · intro i j
    simpa only [A, f, Function.comp_def] using (hs.1 i j).comp hf.contDiffOn hm
  · simpa only [B, f, Function.comp_def] using hs.2.1.comp hf.contDiffOn hm
  · simpa only [c, f, Function.comp_def] using hs.2.2.comp hf.contDiffOn hm

/-- All scaled actual coefficient jets converge on every compact rescaled
cylinder: the principal entries to the same inverse Gram matrix, and the
actual drift and volume-rate potential to zero. -/
theorem regularNativeCoefficients_scaled_converge
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) {a b : ℝ}
    (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hat : a < (t : ℝ)) (htb : (t : ℝ) < b)
    (r : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (𝓝 0)) :
    let A := fun q : ℝ × φ.Coord => fun i j =>
      parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j
        (parabolicPoint (-q.1) (regularNativeCoordinateCenter φ p + q.2))
    let B := fun q : ℝ × φ.Coord =>
      ∑ i, parabolicChartDriftCoefficient (fun s => φ.metric (-s)) p i
        (parabolicPoint (-q.1) (regularNativeCoordinateCenter φ p + q.2)) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ i
    let c := fun q : ℝ × φ.Coord => parabolicChartPotentialCoefficient (I := 𝓡 φ.dim)
      (fun s y => RicciFlow.Analysis.Heat.Evolving.volumeRateWithin φ.metric a b (-s) y) p
        (parabolicPoint (-q.1) (regularNativeCoordinateCenter φ p + q.2))
    (∀ i j, MapCInfConvergenceOnCompacts (univ : Set (ℝ × φ.Coord))
      (fun n q => A ((t : ℝ) - (r n) ^ 2 * q.1, (r n) • q.2) i j)
      (fun _ => (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹ i j)) ∧
    MapCInfConvergenceOnCompacts (univ : Set (ℝ × φ.Coord))
      (fun n q => r n • B ((t : ℝ) - (r n) ^ 2 * q.1, (r n) • q.2)) (fun _ => 0) ∧
    MapCInfConvergenceOnCompacts (univ : Set (ℝ × φ.Coord))
      (fun n q => (r n) ^ 2 * c ((t : ℝ) - (r n) ^ 2 * q.1, (r n) • q.2))
      (fun _ => 0) := by
  intro A B c
  obtain ⟨V, hV, hpoint, hA, hB, hc⟩ :=
    regularNativeCoefficients_smooth_near_pole φ p t ha hb hat htb
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h := regular_coordinate_scaled_coefficient_converges hV (t : ℝ) hpoint
      (fun q => A q i j) (hA i j) r hr 0
    have hcenter : A ((t : ℝ), 0) i j =
        (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹ i j := by
      simpa only [A, add_zero] using regularNativePrincipalCoefficient_center φ p t i j
    simpa only [pow_zero, one_smul, hcenter] using h
  · have h := regular_coordinate_scaled_coefficient_converges hV (t : ℝ) hpoint B hB r hr 1
    simpa only [pow_one, zero_smul] using h
  · have h := regular_coordinate_scaled_coefficient_converges hV (t : ℝ) hpoint c hc r hr 2
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_smul, smul_eq_mul, zero_mul] using h

end RicciFlow.VolumeDichotomy.Closing
