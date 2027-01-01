/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets

/-! # The adapted volume from one interior reference clock -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- A common logarithmic coefficient in each chart suffices.
Choose the reference metric at any single interior time. -/
def nativeDiscClockReferenceContract (χ : Form E M 2) : Prop :=
  ∀ (T τ : ℝ) (g : ℝ → SmoothRiemannianMetric II M) (v : ℝ → C^∞⟮II, M; ℝ⟯)
    (L : M → E → ℝ), τ ∈ Ioo 0 T → CanonicalKahlerPotential.IsKahler (g τ) →
    (∀ (x : M) (u w : TangentSpace II x),
      χ x ![u, w] = 2 * modelDdc (L x) (extChartAt II x x) u w) →
    (∀ t ∈ Ioo 0 T, ∀ x, ∀ z ∈ (extChartAt II x).target,
      v t ((extChartAt II x).symm z) = 2 * (logDensityE (g t) x z - L x z)) →
    let R := fun x => Real.exp (-(v τ x) / 2)
    ∃ hR : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y)),
      (∀ (x : M) (u w : TangentSpace II x), χ x ![u, w] =
        -2 * (ricciFormAt (g τ) x u w - manifoldDdc J (fun y => Real.log (R y)) hR x ![u, w])) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, v t x = 2 * Real.log (riemannianVolumeDensity (g τ) (g t) x / R x)

/-- Recover both the intrinsic gauge and the scalar equation in
the volume of one interior slice. Smoothness of the chart logarithm
on the target follows from the equation on that slice. -/
theorem native_disc_clock_reference (χ : Form E M 2) :
    nativeDiscClockReferenceContract χ := by
  intro T τ g v L ht hh hχ he R
  have hR : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y)) := by
    simp only [R, Real.log_exp]
    exact (v τ).contMDiff.neg.div_const 2
  refine ⟨hR, ?_, ?_⟩
  · intro x u w
    have h₁ : ContDiffOn ℝ ∞ (fun z => Real.log (R ((extChartAt II x).symm z)))
        (extChartAt II x).target :=
      (hR.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
    have hr : ∀ z ∈ (extChartAt II x).target,
        Real.log (R ((extChartAt II x).symm z)) = L x z - logDensityE (g τ) x z := by
      intro z hz
      simp only [R, Real.log_exp, he τ ht x z hz]
      ring
    have hL : ContDiffOn ℝ ∞ (L x) (extChartAt II x).target :=
      (h₁.add (logDensityE_contDiffOn (g τ) x)).congr (fun z hz => by
        simp only [hr z hz, sub_add_cancel])
    have hsub := modelDdc_sub_of_eqOn (isOpen_extChartAt_target x) (mem_extChartAt_target x)
      hL (logDensityE_contDiffOn (g τ) x) hr u w
    rw [hχ, ricciFormAt_eq_neg_modelDdc _ hh.1 hh.2, manifoldDdc_eq_modelDdc]
    linarith only [hsub]
  intro t hT x
  have h (s) (hs : s ∈ Ioo 0 T) :
      v s x = 2 * (logDensityE (g s) x (extChartAt II x x) - L x (extChartAt II x x)) := by
    simpa only [(extChartAt II x).left_inv (mem_extChartAt_source x)] using
      he s hs x _ (mem_extChartAt_target x)
  have hm : Real.log (riemannianVolumeDensity (g τ) (g t) x) =
      logDensityE (g t) x (extChartAt II x x) - logDensityE (g τ) x (extChartAt II x x) := by
    have hx := mem_chart_source E x
    rw [metricDensityRatioPOUContract E M _ _ x, metricDensityRatio_eq_chart _ _ x hx,
      Real.log_div (chartDensity_pos (g t) x hx).ne' (chartDensity_pos (g τ) x hx).ne']
    simp only [logDensityE, chartDensityOnE, (extChartAt II x).left_inv (mem_extChartAt_source x)]
  rw [Real.log_div (riemannianVolumeDensity_pos _ _ _).ne' (Real.exp_pos _).ne', hm]
  simp only [Real.log_exp]
  linarith only [h t hT, h τ ht]

end DifferentialGeometry.PDE.RicciFlow
end
