/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import OutgoingWeight
import ResolutionKahler
import SectionRatio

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


omit [SigmaCompactSpace N] in
/-- The same Ricci components determine both gauge equations. In
particular, no independent reference form is part of the input. -/
theorem matched_curvature (h : SmoothRiemannianMetric II N)
    (p m : N → ℝ) (hs : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (p y)))
    (ht : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (m y))) (χ σ : Form E N 2)
    (hp : ∀ (x : N) (v w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) x ![v, w] = ricciFormAt h x v w)
    (hm : ∀ (x : N) (v w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • σ + manifoldDdc J _ ht) x ![v, w] = ricciFormAt h x v w) :
    ∃ ρ : Form E N 2, (-(1 / 2 : ℝ)) • χ = ρ - manifoldDdc J _ hs ∧
      (-(1 / 2 : ℝ)) • σ = ρ - manifoldDdc J _ ht := by
  refine ⟨(-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs, (add_sub_cancel_right _ _).symm, ?_⟩
  apply eq_sub_iff_add_eq.mpr
  apply ContMDiffSection.ext
  intro x
  ext u
  rw [show u = ![u 0, u 1] by funext i; fin_cases i <;> rfl]
  exact (hm x _ _).trans (hp x _ _).symm

/-- Continuous positive weights for the same adapted measure coincide
pointwise. This identifies the geometric weight with the one extracted
from any proper solution slice. -/
theorem unique_weight (h : SmoothRiemannianMetric II N) (p q : N → ℝ)
    (cp : Continuous p) (cq : Continuous q) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (he : adaptedVolume h p = adaptedVolume h q) : p = q := by
  let μ := riemannianVolumeMeasure II N h
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite h
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let a : ℝ := (Module.finrank ℂ E).factorial
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have mp : Measurable (fun x => ENNReal.ofReal (a * p x)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul cp).measurable
  have mq : Measurable (fun x => ENNReal.ofReal (a * q x)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul cq).measurable
  have hv := (withDensity_eq_iff_of_sigmaFinite (μ := μ) mp.aemeasurable mq.aemeasurable).mp he
  refine Measure.eq_of_ae_eq (μ := μ) ?_ cp cq
  filter_upwards [hv] with x hx
  have hr := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (mul_pos ha (hp x)).le,
    ENNReal.toReal_ofReal (mul_pos ha (hq x)).le] at hr
  exact mul_left_cancel₀ ha.ne' hr

end MMPCheck
end
