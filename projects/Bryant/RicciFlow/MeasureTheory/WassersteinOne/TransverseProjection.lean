/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling
import Mathlib.MeasureTheory.Function.L2Space

/-! # Orthogonal projections in the equality case of the barycentric Wasserstein bound

If two measures have first moments and the cost of coupling them is at most the
distance between their distinct barycenters, optimal transport moves every point
in the direction of their displacement. Their transverse marginals therefore agree.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal RealInnerProductSpace
namespace MeasureTheory.ProbabilityMeasure
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]

/-- The marginal of any linear functional perpendicular to the displacement of the
barycenters agrees for a pair saturating the barycentric transport bound. -/
theorem map_inner_eq_of_wassersteinOnePrimal_le_barycenter_dist (μ ν : ProbabilityMeasure V)
    (hμ : Integrable (id : V → V) (μ : Measure V)) (hν : Integrable (id : V → V) (ν : Measure V))
    {x y : V} (hx : ∫ z, z ∂(μ : Measure V) = x) (hy : ∫ z, z ∂(ν : Measure V) = y)
    (hc : wassersteinOnePrimal μ ν ≤ edist x y) (hxy : x ≠ y)
    (u : V) (hu : ⟪u, y - x⟫ = 0) :
    (μ : Measure V).map (fun z => ⟪u,z⟫) = (ν : Measure V).map (fun z => ⟪u,z⟫) := by
  obtain ⟨q,hq,hr⟩ := exists_isCoupling_lintegral_edist_eq μ ν
  have hfst : MeasurePreserving Prod.fst q (μ : Measure V) := ⟨measurable_fst,hq.fst_eq⟩
  have hsnd : MeasurePreserving Prod.snd q (ν : Measure V) := ⟨measurable_snd,hq.snd_eq⟩
  have hf : Integrable (Prod.fst : V × V → V) q := hfst.integrable_comp_of_integrable hμ
  have hs : Integrable (Prod.snd : V × V → V) q := hsnd.integrable_comp_of_integrable hν
  let w (p : V × V) := p.2-p.1
  let d := y-x
  have hw : Integrable w q := hs.sub hf
  have hwmean : ∫ p, w p ∂q = d := by
    rw [show (∫ p, w p ∂q) = (∫ p, p.2 ∂q) - ∫ p, p.1 ∂q from integral_sub hs hf]
    change (∫ p, p.2 ∂q) - (∫ p, p.1 ∂q) = y - x
    have h₁ := integral_map (μ := q) measurable_fst.aemeasurable
      (f := (id : V → V)) continuous_id.aestronglyMeasurable
    have h₂ := integral_map (μ := q) measurable_snd.aemeasurable
      (f := (id : V → V)) continuous_id.aestronglyMeasurable
    simp only [id_eq, hfst.map_eq, hsnd.map_eq, hx, hy] at h₁ h₂
    exact congrArg₂ (· - ·) h₂.symm h₁.symm
  have hcost : ∫ p, ‖w p‖ ∂q ≤ ‖d‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hw.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simpa only [edist_dist, dist_eq_norm', w, d] using hr.le.trans hc
  have hnonneg : 0 ≤ᵐ[q] (fun p => ‖d‖ * ‖w p‖ - ⟪d, w p⟫) :=
    Eventually.of_forall fun _ => sub_nonneg.mpr (real_inner_le_norm _ _)
  have hint := (hw.norm.const_mul ‖d‖).sub (hw.const_inner d)
  have hmean : ∫ p, (‖d‖ * ‖w p‖ - ⟪d, w p⟫) ∂q = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnonneg)
    rw [integral_sub (hw.norm.const_mul _) (hw.const_inner d), integral_const_mul,
      integral_inner hw, hwmean, real_inner_self_eq_norm_sq]
    nlinarith only [mul_le_mul_of_nonneg_left hcost (norm_nonneg d)]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hmean
  have hsame : (fun p : V × V => ⟪u,p.1⟫) =ᵐ[q] fun p => ⟪u,p.2⟫ := by
    filter_upwards [hae] with p hp
    have heq : ⟪d,w p⟫ = ‖d‖ * ‖w p‖ := (sub_eq_zero.mp hp).symm
    have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hpar := (inner_eq_norm_mul_iff_div hd).mp heq
    have ho : ⟪u,w p⟫ = 0 := by rw [← hpar, real_inner_smul_right, hu, mul_zero]
    exact (sub_eq_zero.mp (by simpa only [w, inner_sub_right] using ho)).symm
  have hu' : Measurable (fun z : V => ⟪u,z⟫) := (continuous_const.inner continuous_id).measurable
  rw [← hfst.map_eq, ← hsnd.map_eq, Measure.map_map hu' measurable_fst,
    Measure.map_map hu' measurable_snd]
  exact Measure.map_congr hsame

end MeasureTheory.ProbabilityMeasure
