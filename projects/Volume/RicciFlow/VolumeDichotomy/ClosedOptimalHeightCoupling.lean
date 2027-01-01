/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Horizontal projections of measures which saturate transport along a height -/

noncomputable section
open Function Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- If the change of the mean height accounts for the full transport distance,
an optimal coupling moves almost every point only in the height direction. -/
theorem closedLine_projected_law_of_saturated_height_transport
    {A X : Type*} [MetricSpace A] [CompleteSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] (μ ν : ProbabilityMeasure A)
    (h : A → ℝ) (π : A → X) (hc : Continuous h) (hm : Measurable π)
    (hlip : ∀ a b, |h a - h b| ≤ dist a b)
    (onlyVertical : ∀ a b, |h a - h b| = dist a b → π a = π b)
    (hi : Integrable h (μ : Measure A)) (hj : Integrable h (ν : Measure A))
    (cost : wassersteinOnePrimal μ ν ≤ ENNReal.ofReal
      |(∫ a, h a ∂(μ : Measure A)) - ∫ a, h a ∂(ν : Measure A)|) :
    (μ : Measure A).map π = (ν : Measure A).map π := by
  obtain ⟨q,hq,optimal⟩ := exists_isCoupling_lintegral_edist_eq μ ν
  let d (p : A × A) := dist p.1 p.2
  let δ (p : A × A) := h p.1 - h p.2
  have qfst : q.map Prod.fst = (μ : Measure A) := hq.fst_eq
  have qsnd : q.map Prod.snd = (ν : Measure A) := hq.snd_eq
  have h₁ : Integrable (fun p : A × A => h p.1) q :=
    (qfst.symm ▸ hi : Integrable h (q.map Prod.fst)).comp_measurable measurable_fst
  have h₂ : Integrable (fun p : A × A => h p.2) q :=
    (qsnd.symm ▸ hj : Integrable h (q.map Prod.snd)).comp_measurable measurable_snd
  have hδ : Integrable δ q := h₁.sub h₂
  have mean : ∫ p, δ p ∂q = (∫ a, h a ∂(μ : Measure A)) - ∫ a, h a ∂(ν : Measure A) := by
    rw [← qfst,← qsnd,integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]
    exact integral_sub h₁ h₂
  have cd : Continuous d := continuous_fst.dist continuous_snd
  have nonneg : 0 ≤ᵐ[q] d := .of_forall fun _ => dist_nonneg
  have upper : (∫⁻ p, ENNReal.ofReal (d p) ∂q) ≤ ENNReal.ofReal |∫ p, δ p ∂q| := by
    simpa only [d,← edist_dist,optimal,mean] using cost
  have hd : Integrable d q :=
    ⟨cd.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal nonneg).2
      (upper.trans_lt ENNReal.ofReal_lt_top)⟩
  have ind : ∫ p, d p ∂q ≤ |∫ p, δ p ∂q| := by
    rw [integral_eq_lintegral_of_nonneg_ae nonneg cd.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top upper).trans_eq
      (ENNReal.toReal_ofReal (abs_nonneg _))
  have le : (fun p => |δ p|) ≤ᵐ[q] d := .of_forall fun p => hlip p.1 p.2
  have eqn := (integral_eq_iff_of_ae_le hδ.abs hd le).mp
    (le_antisymm (integral_mono_ae hδ.abs hd le) (ind.trans abs_integral_le_integral_abs))
  have same : (π ∘ Prod.fst) =ᵐ[q] (π ∘ Prod.snd) :=
    eqn.mono fun p hp => onlyVertical p.1 p.2 hp
  rw [← qfst,← qsnd,Measure.map_map hm measurable_fst,Measure.map_map hm measurable_snd]
  exact Measure.map_congr same

end RicciFlow.VolumeDichotomy
