/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import IncomingWeight
import CurveJacobian

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


open FCapacityReferenceVolumeRicciProof

/-- The density in the measure germ differs from the preferred metric
density by a constant basis factor, the factorial, and the function R. -/
theorem chart_slope (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (h : SmoothRiemannianMetric II N) {R : N → ℝ} (hr : Continuous R) (hp : ∀ x, 0 < R x)
    {χ : Form E N 2} (hs : DensitySlope (adaptedVolume h R) B χ) :
    ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y)) ∧
    ∀ (x : N) (u w : TangentSpace II x), χ x ![u, w] =
      2 * modelDdc (fun z => logDensityE h x z + Real.log (R ((extChartAt II x).symm z)))
        (extChartAt II x x) u w := by
  obtain ⟨c, hc, hgram⟩ := curve_gram_factor (V := N) (complexRealBasis (E := E) B)
  let a := ((Module.finrank ℂ E).factorial : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let L := fun (x : N) z => logDensityE h x z + Real.log (R ((extChartAt II x).symm z))
  have hg (x : N) (P : E → ℝ) (hP : ContDiffAt ℝ ∞ P (chartAt E x x))
      (he : HasVolumeGerm (adaptedVolume h R) B x (Real.exp ∘ P)) :
      P =ᶠ[𝓝 (chartAt E x x)] fun z => Real.log (a * c) + L x z := by
    refine (log_density_germ B h hr x P hP he).trans ?_
    filter_upwards [(chartAt E x).open_target.eventually_mem
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    let y := (chartAt E x).symm z
    have hd : 0 < chartDensity h x y := chartDensity_pos h x ((chartAt E x).map_target hz)
    change Real.log (R y * (a * MixedTrace.chartGramDensity h (chartAt E x)
      (complexRealBasis (E := E) B) z)) =
        Real.log (a * c) + (Real.log (chartDensity h x y) + Real.log (R y))
    rw [hgram h x z hz, ← mul_assoc a c, mul_comm (R y), mul_assoc,
      Real.log_mul (mul_pos ha hc).ne' (mul_pos hd (hp y)).ne', Real.log_mul hd.ne' (hp y).ne']
  constructor
  · intro x
    obtain ⟨P, hP, he, -⟩ := hs x
    have hq := (logDensityE_contDiffOn h x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    let F := fun z => P z - Real.log (a * c) - logDensityE h x z
    have hf : ContDiffAt ℝ ∞ F (chartAt E x x) := (hP.sub contDiffAt_const).sub hq
    have hj := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) x) (mem_chart_source E x)
    refine (hf.contMDiffAt.comp x hj).congr_of_eventuallyEq ?_
    filter_upwards [hj.continuousAt.eventually (hg x P hP he),
      (chartAt E x).open_source.eventually_mem (mem_chart_source E x)] with y hy hx
    change Real.log (R y) = P (chartAt E x y) - Real.log (a * c) - logDensityE h x (chartAt E x y)
    rw [hy]
    change Real.log (R y) = Real.log (a * c) + (logDensityE h x (chartAt E x y) +
      Real.log (R ((chartAt E x).symm (chartAt E x y)))) -
      Real.log (a * c) - logDensityE h x (chartAt E x y)
    rw [(chartAt E x).left_inv hx]
    ring
  intro x u w
  obtain ⟨P, hP, he, hχ⟩ := hs x
  have hder : fderiv ℝ P =ᶠ[𝓝 (chartAt E x x)] fderiv ℝ (L x) := by
    filter_upwards [(hg x P hP he).fderiv (𝕜 := ℝ)] with z hz
    exact hz.trans (fderiv_const_add (Real.log (a * c)))
  rw [hχ]
  change _ = 2 * modelDdc (L x) (chartAt E x x) u w
  unfold modelDdc
  rw [hder.fderiv_eq]

end MMPCheck
end
