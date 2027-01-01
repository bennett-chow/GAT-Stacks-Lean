/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Structure.SelfsimilarBracketEnergy
import RicciFlow.Bamler.Structure.WeightedGradientFourth
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual scalar and potential-gradient moments on a selfsimilar subband

The original almost-selfsimilarity and single unit Nash anchor supply both
moments needed for the scalar-gradient cost. No staticity or caller-supplied
moment bound is used. The backward age is bounded away from zero on this
literal earlier-time band.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same original selfsimilar row supplies both genuine second moments
on every earlier compact subband, including equal endpoints. -/
theorem closedTangent_selfsimilar_scalar_gradient_moments
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b c d T δ η r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ η / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hcd : c ≤ d)
    (hband : Icc c d ⊆ Icc (splittingStart T η r) (splittingEnd T η r)) :
    let g := S.base.metric
    let ν (t : ℝ) := conjugateKernelMeasure g K T p t
    let W := pointedNashEntropy g K (T - r ^ 2) T p
    let f (t : ℝ) := kernelPotential g K t T p
    let e (t : ℝ) (x : M) := perelmanDifferentialBracket (g t) (T-t) (f t) x-W
    let Q (t : ℝ) := normGradSqFun (g t) (f t)
    IntegrableOn (fun t => ∫ x, e t x^2 ∂ν t) (Icc c d) ∧
      IntegrableOn (fun t => ∫ x, Q t x^2 ∂ν t) (Icc c d) ∧
      (∫ t in c..d, ∫ x, e t x^2 ∂ν t) ≤
        r^2*selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y η ∧
      (∫ t in c..d, ∫ x, Q t x^2 ∂ν t) ≤
        (T-d)^(-4:ℤ)*((T-c)^3*selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y η) := by
  intro g ν W f e Q
  have he := h.bracket_sq_integrable_and_le_on hS hK hg ha hTb hflow hcarrier
    hη hsmall hanchor hcd hband
  have hα : (0 : ℝ) ∈ Icc 0 (1/(5120*((Module.finrank ℝ E : ℝ)+2))) := by
    constructor
    · exact le_rfl
    · positivity
  have hfour := h.weighted_gradient_fourth_on_subband hS hK hg ha hTb hflow hcarrier
    hη hsmall hα hanchor hcd hband
  simp only [mul_zero,zero_mul,Real.exp_zero,mul_one] at hfour
  have hδε : δ ≤ η := by linarith only [hsmall,hη.1]
  have hstart : splittingStart T δ r ≤ splittingStart T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg r)) T
  have hc : a ≤ c := (ha.trans hstart).trans (hband (left_mem_Icc.mpr hcd)).1
  have hdT : d < T := (hband (right_mem_Icc.mpr hcd)).2.trans_lt
    (splitting_time_order (T := T) hη.1 hη.2 h.radius_pos).2
  have htime : Icc c d ⊆ Icc a T := fun t ht => ⟨hc.trans ht.1,ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
      (Icc c d ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (fun t ht => ⟨(htime ht).1,ht.2.trans_lt hdT⟩) Subset.rfl)
  have hQc := (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hf).continuousOn
  have hQ2c : ContinuousOn (Function.uncurry (fun t x => Q t x^2))
      (Icc c d ×ˢ univ) := by
    intro z hz
    exact (hQc z hz).pow 2
  have hQ2 := hK.continuousOn_conjugate_moving_integral hg
    (hc.trans_lt (hcd.trans_lt hdT)) hTb p htime (fun t x => Q t x^2) hQ2c
  have hp (t : ℝ) (ht : t ∈ Icc c d) :
      (T-d)^4*(∫ x, Q t x^2 ∂ν t) ≤ ∫ x, (T-t)^4*Q t x^2 ∂ν t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (htime ht).2 hTb p
    have hs : Continuous (fun x => Q t x^2) := hQ2c.comp_continuous
      (f := fun x : M => (t,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,mem_univ _⟩)
    have hi := hs.integrable_of_hasCompactSupport (μ := ν t) (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul]
    exact integral_mono (hi.const_mul _) (hi.const_mul _) (fun x =>
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hdT.le) (sub_le_sub_left ht.2 T) 4) (sq_nonneg _))
  have hti : IntervalIntegrable (fun t => ∫ x, (T-t)^4*Q t x^2 ∂ν t) volume c d :=
    IntegrableOn.intervalIntegrable (by
      simpa only [uIcc_of_le hcd, Q, f, ν, g, SolutionOn.family_metric] using hfour.1)
  have hb := intervalIntegral.integral_mono_on hcd
    ((hQ2.intervalIntegrable_of_Icc hcd).const_mul ((T-d)^4)) hti hp
  rw [intervalIntegral.integral_const_mul] at hb
  have hfinal : (∫ t in c..d, ∫ x, Q t x^2 ∂ν t) ≤
      ((T-c)^3*selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y η)/(T-d)^4 := by
    apply (le_div_iff₀ (pow_pos (sub_pos.mpr hdT) 4)).mpr
    simpa only [mul_comm] using hb.trans hfour.2
  refine ⟨he.1,hQ2.integrableOn_Icc,he.2,?_⟩
  simpa only [zpow_neg,zpow_ofNat,div_eq_mul_inv,mul_comm] using hfinal

end RicciFlow.VolumeDichotomy
