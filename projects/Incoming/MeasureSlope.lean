/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted affine change on the given Borel measure.
-/
import GaugeVolumeGerm
import GaugeSlope
import ClassCurvature

/-! # The affine slope in the germ of the given measure

This version of the density calculation needs no auxiliary reference metric.
-/

noncomputable section
open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private gauge_model_add from GaugeSlope

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Adding ddᶜb to the slope requires multiplication of the measure by exp(b/2). -/
theorem measure_slope {E : Module.Basis Iₙ ℂ F} {μ : Measure V}
    (b : C^∞⟮II, V; ℝ⟯) {χ χ' : Form F V 2}
    (hχ : χ = χ' + manifoldDdc J b b.contMDiff)
    (hold : DensitySlope μ E χ') : DensitySlope (gaugeVolume μ b) E χ := by
  intro v
  let c := chartAt F v
  let Q := fun y => (1/2 : ℝ) * b (c.symm y)
  obtain ⟨P, hP, he, hval⟩ := hold v
  have hc' := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) v)
    (c.map_source (mem_chart_source F v))
  have hQ : ContDiffAt ℝ ∞ Q (c v) :=
    contDiffAt_const.mul ((b.contMDiff _).comp (c v) hc').contDiffAt
  refine ⟨fun y => P y + Q y, hP.add hQ, ?_, ?_⟩
  · have H := gauge_volume_germ he b.contMDiff.continuous
    have hi : (Real.exp ∘ fun y => P y + Q y) =
        (fun z => Real.exp (b (c.symm z) / 2) * (Real.exp ∘ P) z) := by
      funext y
      rw [Function.comp_apply, Real.exp_add, mul_comm]
      simp only [Function.comp_apply, Q, one_div, inv_mul_eq_div]
    rw [hi]
    exact H
  intro u w
  have hloc : localDdc (fun y => (1/2 : ℝ) * b y) v u w = modelDdc Q (c v) u w :=
    localDdc_eq_modelDdc _ v u w
  rw [localDdc_const_mul] at hloc
  rw [hχ]
  erw [gauge_model_add hP hQ u w]
  change χ' v ![u, w] + manifoldDdc J b b.contMDiff v ![u, w] =
    2 * (modelDdc P (c v) u w + modelDdc Q (c v) u w)
  rw [hval, manifoldDdc_eq_localDdc, ← hloc]
  unfold c
  ring

end MMPCheck
end
