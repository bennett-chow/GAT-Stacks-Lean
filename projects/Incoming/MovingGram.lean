/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted fixed-chart volume calculation. The local derivative argument
uses Peng Lu's comparison in HolomorphicPullbackHarmonic.
-/
import ChartGramCenter

/-! # The volume density throughout one fixed holomorphic chart

The inverse chart contributes the squared modulus of its complex
Jacobian. Both Gram determinants use the real basis induced by E.
-/

noncomputable section

open Manifold ComplexManifold Filter
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

open private metricGram_det_change chartParam from
  RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

private theorem moving_real_derivative {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    (f : U → V) (x : U) (hc : MDifferentiableAt IC IC f x) :
    (mfderiv II II f x : F →L[ℝ] F) =
      (mfderiv IC IC f x : F →L[ℂ] F).restrictScalars ℝ := by
  have hr := ComplexManifold.mdifferentiableAt_real_of_complex hc
  let H : F → F := fun y => chartAt F (f x) (f ((chartAt F x).symm y))
  have hH : DifferentiableAt ℂ H (chartAt F x x) := by
    simpa only [H, mfld_simps, differentiableWithinAt_univ, Function.comp_def] using
      hc.differentiableWithinAt_writtenInExtChartAt
  ext v
  simp only [mfderiv, hc, hr, ↓reduceIte, mfld_simps, fderivWithin_univ]
  exact congrArg (fun A : F →L[ℝ] F => A v) (hH.fderiv_restrictScalars ℝ)

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]

/-- In the chart centered at v, compare the volume coefficient at y
with the coefficient in the tangent basis at the corresponding point. -/
theorem moving_gram (E : Module.Basis Iₙ ℂ F)
    (h : SmoothRiemannianMetric II V) (v : V) :
    let b := chartAt F v
    ∀ᶠ y in 𝓝 (b v), ((Module.finrank ℂ F).factorial : ℝ) *
      MixedTrace.chartGramDensity h b (complexRealBasis (E := F) E) y =
      kltCoefficient E h (b.symm y) *
        ‖LinearMap.det (mfderiv IC IC b.symm y : F →L[ℂ] F).toLinearMap‖ ^ 2 := by
  intro b
  have hb : b ∈ IsManifold.maximalAtlas IC ∞ V := IsManifold.chart_mem_maximalAtlas v
  filter_upwards [b.open_target.eventually_mem (b.map_source (mem_chart_source F v))] with y hy
  let e := complexRealBasis (E := F) E
  let L := paramDerivEquiv (chartParam b hb) hy
  let B : Module.Basis (Fin (Module.finrank ℂ F * 2)) ℝ F := e.map L.toLinearEquiv
  let A : F →L[ℝ] F := mfderiv II II b.symm y
  let K : F →L[ℂ] F := mfderiv IC IC b.symm y
  have hA : A = K.restrictScalars ℝ :=
    moving_real_derivative b.symm y
      ((contMDiffAt_symm_of_mem_maximalAtlas hb hy).mdifferentiableAt (by simp))
  have hdet : |(e.toMatrix B).det| = ‖LinearMap.det K.toLinearMap‖ ^ 2 := by
    have ht : e.toMatrix B = LinearMap.toMatrix e e A.toLinearMap := by
      ext i j
      rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    rw [ht, LinearMap.det_toMatrix, hA]
    exact (abs_det_restrictScalars K).trans (Complex.normSq_eq_norm_sq _)
  have hD : MixedTrace.chartGramDensity h b e y =
      Real.sqrt (MixedTrace.metricGram h (b.symm y) B).det := rfl
  rw [hD, metricGram_det_change h (b.symm y) e B, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  change ((Module.finrank ℂ F).factorial : ℝ) *
      (|(e.toMatrix B).det| * Real.sqrt (MixedTrace.metricGram h (b.symm y) e).det) =
    kltCoefficient E h (b.symm y) * ‖LinearMap.det K.toLinearMap‖ ^ 2
  rw [hdet, mul_comm (‖LinearMap.det K.toLinearMap‖ ^ 2), ← mul_assoc]
  rfl

end MMPCheck
end
