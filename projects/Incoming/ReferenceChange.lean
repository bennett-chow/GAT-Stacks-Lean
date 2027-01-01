/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import LiftCurvature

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

/-- Use h to express the same adapted measure previously expressed
against q. The new weight is the old one times dV_q/dV_h. -/
theorem reference_change (h q : SmoothRiemannianMetric II N)
    (hh : CanonicalKahlerPotential.IsKahler h) (hq : CanonicalKahlerPotential.IsKahler q)
    (R : N → ℝ) (pr : ∀ x, 0 < R x) (hr : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y)))
    (χ : Form E N 2)
    (hc : ∀ (x : N) (u w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hr) x ![u, w] = ricciFormAt q x u w) :
    let p := fun x => riemannianVolumeDensity h q x * R x
    Continuous p ∧ (∀ x, 0 < p x) ∧ adaptedVolume q R = adaptedVolume h p ∧
    ∃ hs : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (p y)),
      ∀ (x : N) (u w : TangentSpace II x),
        ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) x ![u, w] = ricciFormAt h x u w := by
  intro p
  have cr : Continuous R := by simpa only [Real.exp_log (pr _)] using hr.continuous.rexp
  have hd := riemannianVolumeDensity_contMDiff h q
  have hp := riemannianVolumeDensity_pos h q
  refine ⟨hd.continuous.mul cr, fun x => mul_pos (hp x) (pr x), ?_, ?_⟩
  · have md : Measurable (fun x => ENNReal.ofReal (riemannianVolumeDensity h q x)) :=
      ENNReal.measurable_ofReal.comp hd.continuous.measurable
    have mr : Measurable (fun x => ENNReal.ofReal (((Module.finrank ℂ E).factorial : ℝ) * R x)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul cr).measurable
    unfold adaptedVolume
    rw [riemannianVolumeMeasure_eq_withDensity h q, ← withDensity_mul _ md mr]
    congr 1
    funext x
    dsimp only [p, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hp x).le, mul_left_comm]
  have hl : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (riemannianVolumeDensity h q x)) :=
    fun x => (Real.contDiffAt_log.mpr (hp x).ne').contMDiffAt.comp x (hd x)
  have hs : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (p y)) := by
    simp only [p, Real.log_mul (hp _).ne' (pr _).ne']
    exact hl.add hr
  refine ⟨hs, ?_⟩
  intro x u w
  have hmq := metricOfForm_of_hermitian hq.1
  have hmh := metricOfForm_of_hermitian hh.1
  have he (y : N) : Real.log (p y) - Real.log (R y) =
      Real.log (volumeRatio (canonicalFundamentalForm q) (canonicalFundamentalForm h) y) := by
    rw [← metricDensityRatio_eq_volumeRatio q h _ _ hmq hmh, ← metricDensityRatioPOUContract E N,
      show p y = riemannianVolumeDensity h q y * R y from rfl,
      Real.log_mul (hp _).ne' (pr _).ne', add_sub_cancel_right]
  have hdiff := ricciFormAt_sub_eq q h _ _ _ (hs.sub hr) hmq hmh hq.2 hh.2 he x u w
  rw [manifoldDdc_sub_apply hs hr] at hdiff
  rw [form_add_apply]
  have h₁ := hc x u w
  rw [form_add_apply] at h₁
  linarith only [h₁, hdiff]

end MMPCheck
end
