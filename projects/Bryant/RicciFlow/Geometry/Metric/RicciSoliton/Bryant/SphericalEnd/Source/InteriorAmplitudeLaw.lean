/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorAmplitude
import RicciFlow.MeasureTheory.ProbabilityDensityMoment

/-! # Normalization and logarithm of the global square-root heat density -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Euclidean
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- The regular amplitude has the canonical logarithm and its square is the actual
regular heat density. -/
theorem ZoomAtlas.amplitude_log_density_on {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j)
    (h : Euc 4 → ℝ) (hh : EqOn h
      (fun y => (4 * Real.pi * (-(s : ℝ)))⁻¹ * Real.exp (-(embeddedPotential j y / 2)))
      (j '' A.interiorChartDomain s)) (y : Euc 4) (hy : y ∈ j '' A.interiorChartDomain s) :
    Real.log (h y ^ 2) = -2 * Real.log (4 * Real.pi * (-(s : ℝ))) - embeddedPotential j y ∧
      h y ^ 2 = embeddedDensity j y := by
  let c := 4 * Real.pi * (-(s : ℝ))
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hs)
  have hp : 0 < h y := hh hy ▸ mul_pos (inv_pos.mpr hc) (Real.exp_pos _)
  have hlog : Real.log (h y ^ 2) = -2 * Real.log c - embeddedPotential j y := by
    rw [hh hy,Real.log_pow,Real.log_mul (inv_ne_zero hc.ne') (Real.exp_ne_zero _),
      Real.log_inv,Real.log_exp]
    dsimp only [c]
    push_cast
    ring
  refine ⟨hlog,?_⟩
  apply Real.log_injOn_pos (sq_pos_of_pos hp) (A.embeddedDensity_regular hs j hj y hy).1
  rw [hlog]
  change -2 * Real.log c - (-Real.log (embeddedDensity j y) - 2 * Real.log c) = _
  ring

/-- The global representative gives the entire distinguished probability and converts
the moment into the correct Euclidean logarithmic integrand, including missing points. -/
theorem ZoomAtlas.amplitude_law_and_log {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) (h φ : Euc 4 → ℝ) (b : ℝ)
    (hh : EqOn h
      (fun y => (4 * Real.pi * (-(s : ℝ)))⁻¹ * Real.exp (-(embeddedPotential j y / 2)))
      (j '' A.interiorChartDomain s))
    (hz : ∀ᵐ y, y ∉ j '' A.interiorChartDomain s → h y = 0)
    (hφ : EqOn φ (fun y => embeddedPotential j y + b) (j '' A.interiorChartDomain s))
    (hP : ((P).conjugate.probability s).toMeasure.map j = volume.withDensity
      ((j '' A.interiorChartDomain s).indicator (ENNReal.ofReal ∘ embeddedDensity j))) :
    ((P).conjugate.probability s).toMeasure.map j =
      volume.withDensity (fun y => ENNReal.ofReal (h y ^ 2)) ∧
    ∀ᵐ y, h y ^ 2 * Real.log (h y ^ 2) =
      (b - 2 * Real.log (4 * Real.pi * (-(s : ℝ)))) * h y ^ 2 - h y ^ 2 * φ y := by
  classical
  constructor
  · rw [hP]
    apply withDensity_congr_ae
    filter_upwards [hz] with y hz'
    by_cases hy : y ∈ j '' A.interiorChartDomain s
    · rw [indicator_of_mem hy,(A.amplitude_log_density_on hs j hj h hh y hy).2]
      rfl
    · simp [indicator_of_notMem hy,hz' hy]
  · filter_upwards [hz] with y hz'
    by_cases hy : y ∈ j '' A.interiorChartDomain s
    · rw [(A.amplitude_log_density_on hs j hj h hh y hy).1,hφ hy]
      ring
    · simp [hz' hy]

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
