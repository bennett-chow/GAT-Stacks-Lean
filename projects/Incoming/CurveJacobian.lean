/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two chart volume conventions on a curve.
-/
import ClassCurvature
import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvescalar

/-! # From a prescribed measure to the centered curve density

The two fixed real bases change the logarithmic density by a constant.
Moving the center of the chart contributes a variable real Jacobian.
-/

noncomputable section
open Set Filter Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

/-- The determinant comparing the two model bases is independent of the
metric, chart and point. -/
theorem curve_gram_factor {m : ℕ} (b : Module.Basis (Fin m) ℝ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : SmoothRiemannianMetric II V) (x : V) (z : F),
      z ∈ (chartAt F x).target →
      MixedTrace.chartGramDensity h (chartAt F x) b z =
        c * chartDensity h x ((chartAt F x).symm z) := by
  have hm : m = Module.finrank ℝ F := by simpa using (Module.finrank_eq_card_basis b).symm
  subst m
  let a := chartModelBasis F
  refine ⟨|a.det b|, abs_pos.mpr (a.isUnit_det b).ne_zero, ?_⟩
  intro h x z hz
  let y := (chartAt F x).symm z
  let L := (trivializationAt F (TangentSpace II) x).symmL ℝ y
  let B := (h.inner y).toBilinForm.comp L.toLinearMap L.toLinearMap
  have hL : (L : F →L[ℝ] F) = (mfderiv II II (chartAt F x).symm z : F →L[ℝ] F) := by
    have he := TangentBundle.symmL_trivializationAt (I := II) ((chartAt F x).map_target hz)
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at he
    change (L : F →L[ℝ] F) =
      (mfderiv II II (chartAt F x).symm (chartAt F x y) : F →L[ℝ] F) at he
    rwa [show chartAt F x y = z from (chartAt F x).right_inv hz] at he
  have ha : LinearMap.BilinForm.toMatrix a B = chartGramMatrix h x y := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, chartGramMatrix_apply]
    rfl
  have hb : LinearMap.BilinForm.toMatrix b B = Matrix.of (fun i j =>
      h.inner y (mfderiv II II (chartAt F x).symm z (b i))
        (mfderiv II II (chartAt F x).symm z (b j))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
    change h.inner y (L (b i)) (L (b j)) = _
    rw [hL]
    rfl
  have eq := B.sqrt_det_toMatrix_basis_change a b
  rw [ha, hb] at eq
  exact eq

variable [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The curvature clause of the curve scalar equation follows from the
local law of the prescribed measure on the entire chart germ. -/
theorem curve_density_slope (hd : Module.finrank ℂ F = 1) (E : Module.Basis Iₙ ℂ F)
    (h : SmoothRiemannianMetric II V) {R : V → ℝ} (hR : Continuous R)
    (hp : ∀ y, 0 < R y) {χ : Form F V 2} (hχ : DensitySlope (adaptedVolume h R) E χ) :
    let D := fun y => R y * chartDensity h y y
    ∀ (x : V) (v w : TangentSpace II x),
      let L := fun z =>
        let y := (extChartAt II x).symm z
        Real.log (|(tangentCoordChange II x y y : F →L[ℝ] F).det| * D y)
      χ x ![v, w] = 2 * modelDdc L (extChartAt II x x) v w := by
  intro D x v w L
  obtain ⟨P, hP, he, H⟩ := hχ x
  obtain ⟨c, hc, hc'⟩ := curve_gram_factor (V := V) (complexRealBasis (E := F) E)
  have hf : ((Module.finrank ℂ F).factorial : ℝ) = 1 := by
    rw [hd, Nat.factorial_one, Nat.cast_one]
  have hg : Real.log ∘ adaptedDensity E h R x =ᶠ[𝓝 (chartAt F x x)]
      fun z => Real.log c + L z := by
    filter_upwards [(chartAt F x).open_target.eventually_mem
      ((chartAt F x).map_source (mem_chart_source F x))] with z hz
    let y := (chartAt F x).symm z
    have hx : y ∈ (trivializationAt F (TangentSpace II) x).baseSet :=
      (chartAt F x).map_target hz
    have hy : y ∈ (trivializationAt F (TangentSpace II) y).baseSet := mem_chart_source F y
    have hj := chartDensity_pullback_eq_abs_det_jacobian h y x hy hx
    have hpos := mul_pos (hp y) (chartDensity_pos h x hx)
    change Real.log (R y * (((Module.finrank ℂ F).factorial : ℝ) *
      MixedTrace.chartGramDensity h (chartAt F x) (complexRealBasis (E := F) E) z)) =
      Real.log c + Real.log (|(tangentCoordChange II x y y : F →L[ℝ] F).det| *
        (R y * chartDensity h y y))
    rw [hf, one_mul, hc' h x z hz, mul_left_comm (R y) c, Real.log_mul hc.ne' hpos.ne']
    rw [hj, mul_left_comm (R y)]
  have hder : fderiv ℝ (Real.log ∘ adaptedDensity E h R x) =ᶠ[𝓝 (chartAt F x x)]
      fderiv ℝ L := by
    filter_upwards [hg.fderiv (𝕜 := ℝ)] with z hz
    exact hz.trans (fderiv_const_add (Real.log c))
  rw [H v w, measure_curvature E h hR x P hP he v w]
  change _ = 2 * modelDdc L (chartAt F x x) v w
  unfold modelDdc
  rw [hder.fderiv_eq]

end MMPCheck
end
