/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar equation.
-/
import ScalarSpectrum
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullbackMetric

/-! # The incoming speed in the chart used for the initial current

Both metrics use the same inverse chart derivative and the same real
basis. Consequently the constant converting a coordinate determinant
to model Haar measure cancels from the ratio.
-/

open Set Bundle Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold

noncomputable section
namespace MMPCheck

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "B" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

def scalarGram (b : B) (G : E →L[ℝ] E →L[ℝ] ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j => G (b i) (b j)

omit [FiniteDimensional ℂ E] in
theorem scalar_gram_continuous (b : B) (g : SmoothRiemannianMetric II M)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas IC ∞ M) :
    ContinuousOn (fun y => (scalarGram b (pullbackMetricCoefficients g c.symm y)).det)
      c.target := by
  have h : Continuous (scalarGram b) := by
    apply continuous_matrix
    intro i j
    exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact h.matrix_det.comp_continuousOn (native_disc_pullback_metric g c hc).2.1.continuousOn

theorem scalar_gram_posDef (b : B) (g : SmoothRiemannianMetric II M)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas IC ∞ M)
    {z : E} (hz : z ∈ c.target) :
    (scalarGram b (pullbackMetricCoefficients g c.symm z)).PosDef := by
  let d := mfderiv II II c.symm z
  have hi : Function.Injective d :=
    ((native_disc_pullback_metric g c hc).1.symm.mfderiv hz).injective
  let D := LinearEquiv.ofInjectiveOfFinrankEq d.toLinearMap hi rfl
  exact MixedTrace.metricGram_posDef g (c.symm z) (b.map D)

variable [T2Space M] [SigmaCompactSpace M]

/-- The chart speed for the multiplier R of the reference metric h.
When b is real orthonormal, the rightmost sum is twice the complex
trace with respect to the flat form. -/
theorem scalar_frame_speed (b : B) (h g : SmoothRiemannianMetric II M)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas IC ∞ M)
    {z : E} (hz : z ∈ c.target) (hn : 0 < Module.finrank ℂ E)
    {R : M → ℝ} (hR : 0 < R (c.symm z)) :
    let H := scalarGram b (pullbackMetricCoefficients h c.symm z)
    let G := scalarGram b (pullbackMetricCoefficients g c.symm z)
    let ρ := Real.sqrt H.det * R (c.symm z)
    let e : Fin (Module.finrank ℂ E) → ℝ := fun _ =>
      G.det ^ ((Module.finrank ℝ E : ℝ)⁻¹)
    0 < ρ ∧ (∀ i, 0 < e i) ∧
      2 * Real.log (riemannianVolumeDensity h g (c.symm z) / R (c.symm z)) =
        2 * Real.log ((∏ i, e i) / ρ) ∧
      2 * (∑ i, e i) ≤ ∑ i, G i i := by
  intro H G ρ e
  let d := mfderiv II II c.symm z
  have hi : Function.Injective d :=
    ((native_disc_pullback_metric g c hc).1.symm.mfderiv hz).injective
  obtain ⟨_, hH, _, hv⟩ := native_disc_volume_ratio h g (c.symm z) d b hi
  have hd : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  obtain ⟨hp, he, hle⟩ := scalar_matrix_factors (scalar_gram_posDef b g hc hz) hn hd
  refine ⟨mul_pos (Real.sqrt_pos.mpr hH) hR, hp, ?_, hle⟩
  have hv' : riemannianVolumeDensity h g (c.symm z) = Real.sqrt G.det / Real.sqrt H.det := hv
  have he' : (∏ i, e i) = Real.sqrt G.det := he
  rw [hv', he', div_div]

end MMPCheck
end
