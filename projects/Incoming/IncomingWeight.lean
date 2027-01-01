/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import TerminalAffine
import GaugeSlope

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
open private gauge_model_add from GaugeSlope

/-- One proper speed identifies the smooth log density, even when
the local weights are given only as continuous functions. -/
theorem incoming_weight (h g : SmoothRiemannianMetric II N) (W : N → ℝ)
    (hW : ∀ x, 0 < W x) (v : C^∞⟮II, N; ℝ⟯)
    (hv : ∀ x, v x = 2 * Real.log (riemannianVolumeDensity h g x / W x)) :
    Continuous W ∧ ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (W x)) := by
  have hlog : (fun x => Real.log (W x)) =
      fun x => Real.log (riemannianVolumeDensity h g x) - v x / 2 := by
    funext x
    rw [hv x, Real.log_div (riemannianVolumeDensity_pos _ _ _).ne' (hW x).ne']
    ring
  have hs : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (W x)) := by
    rw [hlog]
    have hl : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (riemannianVolumeDensity h g x)) :=
      fun x => (Real.contDiffAt_log.mpr (riemannianVolumeDensity_pos h g x).ne').contMDiffAt.comp
        x (riemannianVolumeDensity_contMDiff h g x)
    exact hl.sub (v.contMDiff.div_const 2)
  refine ⟨?_, hs⟩
  simpa only [Real.exp_log (hW _)] using hs.continuous.rexp

omit [SigmaCompactSpace N] in
/-- The reference form in the two gauge identities has the Ricci
components of the chosen smooth Kähler metric. -/
theorem weight_curvature (h : SmoothRiemannianMetric II N)
    (hh : CanonicalKahlerPotential.IsKahler h) (W : N → ℝ)
    (hs : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (W x))) (χ : Form E N 2)
    (hχ : ∀ (x : N) (u w : TangentSpace II x), χ x ![u, w] =
      2 * modelDdc (fun z => logDensityE h x z + Real.log (W ((extChartAt II x).symm z)))
        (extChartAt II x x) u w) :
    ∀ (x : N) (u w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) x ![u, w] = ricciFormAt h x u w := by
  intro x u w
  have hp := (logDensityE_contDiffOn h x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hq : ContDiffAt ℝ ∞ (fun z => Real.log (W ((extChartAt II x).symm z)))
      (extChartAt II x x) :=
    (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  rw [form_add_apply, form_smul_apply, hχ, gauge_model_add hp hq u w,
    ricciFormAt_eq_neg_modelDdc _ hh.1 hh.2, manifoldDdc_eq_modelDdc]
  ring

end MMPCheck
end
