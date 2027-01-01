/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualActualGradientCost
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualRowTensorEnergy
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGradientMoments
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEnergy

/-! # Vanishing of the actual adjoint-gradient scalar error on the original rows

True terminal test caps, the original scalar/potential moments and the
actual vanishing tensor energy give a uniform derived dual fourth moment.
Every observable retains the original kernel, pole and time band.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem negative_band_parameter {c d : ℝ} (hcd : c < d) (hd : d < 0) :
    ∃ η ∈ Ioo (0 : ℝ) 1, Icc c d ⊆ Icc (splittingStart 0 η 1) (splittingEnd 0 η 1) := by
  have hc : 0 < -c := neg_pos.mpr (hcd.trans hd)
  have hcap : (0 : ℝ) < min 1 (min (-d) (-c)⁻¹) :=
    lt_min (by norm_num) (lt_min (neg_pos.mpr hd) (inv_pos.mpr hc))
  obtain ⟨η,hη0,hηcap⟩ := exists_between hcap
  have hη1 : η < 1 := hηcap.trans_le (min_le_left _ _)
  have hηd : η < -d := (hηcap.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hηc : η < (-c)⁻¹ := (hηcap.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hinv : -c < η⁻¹ := by
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hc) hη0).mpr hηc
  refine ⟨η,⟨hη0,hη1⟩,?_⟩
  simp only [splittingStart,splittingEnd,one_pow,mul_one,zero_sub]
  exact Icc_subset_Icc (by linarith only [hinv]) (by linarith only [hηd])

/-- On every fixed negative band, the additional adjoint-gradient term
vanishes for the literal same-kernel terminal duals. Their fourth moments
are derived from terminal C1/amplitude caps and the original geometric
moments. No dual derivative budget or varying-pole entropy floor is input. -/
theorem scalar_defect_doob_dual_gradient_cost_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d C A C₁ : ℝ} (hcd : c < d) (hd : d < 0) (hC : 0 ≤ C)
    (ψ : ℕ → N → ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i))
    (hamp : ∀ i x, |ψ i x| ≤ A)
    (hterminal : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i d) (ψ i) x ≤ C₁)
    (u : ℕ → ℝ → N → ℝ)
    (hu : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (u i)) (Icc c d ×ˢ univ))
    (hheat : ∀ᶠ i in atTop, ∀ t ∈ Ioo c d, ∀ x,
      HasDerivAt (fun r => u i r x) (sliceLaplacian (P.metric i) t (u i t) x) t)
    (hgrad : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i c) (u i c) x ≤ C) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let v i := closedTangentDoobDualTest (P.metric i) (K i) 0 (P.pole i) d (ψ i)
    let f i t := kernelPotential (P.metric i) (K i) t 0 (P.pole i)
    let w i t x := perelmanDifferentialBracket (P.metric i t) (0-t) (f i t) x
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    let e i t x := |P.unitNashAnchor i-w i t x|
    let G i t x := (P.metric i t).inner x (gradientFun (P.metric i t) (v i t) x)
      (gradientFun (P.metric i t) (u i t) x)
    let cost i t x := e i t x*|G i t x|
    (∀ᶠ i in atTop, (∀ t ∈ Icc c d, Integrable (cost i t) (ν i t)) ∧
      IntegrableOn (fun t => ∫ x, cost i t x ∂ν i t) (Icc c d)) ∧
      Tendsto (fun i => ∫ t in c..d, ∫ x, cost i t x ∂ν i t) atTop (𝓝 0) := by
  intro K v f w ν e G cost
  obtain ⟨η,hη,hηband⟩ := negative_band_parameter hcd hd
  let D₁ := selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) (-L) η
  let D₂ := (-d)^(-4:ℤ)*((-c)^3*selfsimilarWeightedEnergyBound (Module.finrank ℝ E) (-L) η)
  let α := 8*((Module.finrank ℝ E:ℝ)+4)*A^2
  let β := 4*A^4
  let M := max (α*C₁+4*α^2+2*β*D₂) 0
  have hDlim := P.scalar_dual_tensor_energy_tendsto_zero hε hgood hcd.le hd
  have hDbound : ∀ᶠ i in atTop,
      (∫ t in c..d, ∫ x, kernelSolitonDefectSq (P.metric i) (K i) t 0 (P.pole i) x ∂ν i t) ≤ 1 :=
    (hDlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).mono (fun _ h => h.le)
  have hinv : Tendsto (fun i => (ε i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hε,hgood.mono fun _ h => h.epsilon_pos⟩)
  have hband : ∀ᶠ i in atTop, Icc c d ⊆ Icc (splittingStart 0 (ε i) 1)
      (splittingEnd 0 (ε i) 1) := by
    filter_upwards [hinv.eventually (eventually_gt_atTop (-c)),
      hε.eventually (Iio_mem_nhds (neg_pos.mpr hd))] with i hlo hhi
    change ε i < -d at hhi
    simp only [splittingStart,splittingEnd,one_pow,mul_one,zero_sub]
    exact Icc_subset_Icc (by linarith only [hlo]) (by linarith only [hhi])
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hsmall : ∀ᶠ i in atTop, ε i ≤ η/2 :=
    (hε.eventually (Iio_mem_nhds (half_pos hη.1))).mono (fun _ h => h.le)
  have hbounds : ∀ᶠ i in atTop,
      (∀ t ∈ Icc c d, Integrable (cost i t) (ν i t)) ∧
      IntegrableOn (fun t => ∫ x, cost i t x ∂ν i t) (Icc c d) ∧
      (∫ t in c..d, ∫ x, cost i t x ∂ν i t) ≤
        Real.sqrt (ε i*(d-c))*Real.sqrt (C*(Real.sqrt D₁*Real.sqrt M)) := by
    filter_upwards [hgood,hband,hdepth.eventually (eventually_gt_atTop (-c)),P.entropy,
      hsmall,hu,hheat,hgrad,hψ,hterminal,hDbound] with
      i hi hb hdepth hN hδ hui hheati hgradi hψi htermi hDi
    let q := -((P.depth i : ℝ)+1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
    have hqc : q ≤ c := by dsimp only [q]; linarith only [hdepth]
    let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) 0 le_rfl) :=
      {base.metric := P.metric i}
    have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hq (P.ricciFlow i)
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hg := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hflow : Ioo c d ⊆ (closedPoleSlab (P.depth i) 0 le_rfl).regular :=
      fun t ht => ⟨hqc.trans_lt ht.1,ht.2.trans hd⟩
    have herr (t : ℝ) (ht : t ∈ Icc c d) :
        (∫ x, |w i t x-P.unitNashAnchor i| ∂ν i t) ≤ ε i := by
      have he := hi.scalar_error t (hb ht)
      change selfsimilarScalarError (P.metric i) (K i) 0 1 (P.pole i) t ≤
        ENNReal.ofReal (ε i) at he
      rw [selfsimilarScalarError_eq_ofReal_integral hK (hqc.trans ht.1)
        (ht.2.trans_lt hd) le_rfl 1 (P.pole i)] at he
      apply (ENNReal.ofReal_le_ofReal_iff hi.epsilon_pos.le).mp
      simpa only [w,f,ν,unitNashAnchor,one_pow,zero_sub] using he
    have htime : Icc c d ⊆ Icc q 0 := fun t ht => ⟨hqc.trans ht.1,ht.2.trans hd.le⟩
    have hw :=
      (kernelPotential_bracket_contMDiffOn_closed_band hK hg hqc hd le_rfl (P.pole i)).continuousOn
    have hF := hK.continuousOn_conjugate_moving_integral hg
      (hqc.trans_lt (hcd.trans hd)) le_rfl (P.pole i) htime
      (fun t x => e i t x) (continuousOn_const.sub hw).abs
    have hJ : (∫ t in c..d, ∫ x, e i t x ∂ν i t) ≤ ε i*(d-c) := by
      have hh := intervalIntegral.integral_mono_on (μ := volume) hcd.le
        (hF.intervalIntegrable_of_Icc hcd.le) (intervalIntegrable_const)
        (fun t ht => by simpa only [e,abs_sub_comm] using herr t ht)
      simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
    have hst : splittingStart 0 (ε i) 1 ≤ 0 := by
      simp only [splittingStart,one_pow,mul_one,zero_sub]
      exact neg_nonpos.mpr (inv_nonneg.mpr hi.epsilon_pos.le)
    have has : q ≤ splittingStart 0 (ε i) 1 :=
      (hi.time_domain (left_mem_Icc.mpr hst)).1
    have hanchor : -(-L) ≤ pointedNashEntropy (P.metric i) (K i) (0-1^2) 0 (P.pole i) := by
      simpa only [neg_neg,one_pow,zero_sub] using hN
    have hm := closedTangent_selfsimilar_scalar_gradient_moments (S := S) hi hS hK hg
      has le_rfl (fun _ ht => ht) (fun _ ht => ht) hη hδ hanchor hcd.le hηband
    have hE₂ : (∫ t in c..d, ∫ x, e i t x^2 ∂ν i t) ≤ D₁ := by
      have heq (t : ℝ) (x : N) : e i t x^2 = (w i t x-P.unitNashAnchor i)^2 := by
        dsimp only [e]
        rw [sq_abs]
        ring
      simp_rw [heq]
      simpa only [D₁,w,f,ν,unitNashAnchor,one_pow,zero_sub,one_mul] using hm.2.2.1
    have hQ₂ : (∫ t in c..d, ∫ x, normGradSqFun (P.metric i t) (f i t) x^2 ∂ν i t) ≤ D₂ := by
      simpa only [D₂,f,ν,zero_sub] using hm.2.2.2
    have hM : α*C₁+4*α^2*
        (∫ t in c..d, ∫ x, kernelSolitonDefectSq (P.metric i) (K i) t 0 (P.pole i) x ∂ν i t)+
        2*β*(∫ t in c..d, ∫ x, normGradSqFun (P.metric i t) (f i t) x^2 ∂ν i t) ≤ M := by
      have h₁ := mul_le_mul_of_nonneg_left hDi (by positivity : 0 ≤ 4*α^2)
      have h₂ := mul_le_mul_of_nonneg_left hQ₂ (by dsimp only [β]; positivity : 0 ≤ 2*β)
      apply le_trans (show _ ≤ α*C₁+4*α^2+2*β*D₂ by nlinarith only [h₁,h₂])
      exact le_max_left _ _
    have hc := closedTangent_scalar_defect_doob_dual_gradient_cost S hS hg hK hqc hcd hd
      le_rfl (fun t ht => htime ht) hflow (P.pole i) (P.unitNashAnchor i) hψi (hamp i)
      htermi (u i) hui hheati hC hgradi
    refine ⟨hc.1,hc.2.1,hc.2.2.2.2.2.trans ?_⟩
    apply mul_le_mul (Real.sqrt_le_sqrt hJ) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hE₂)
      (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC
  have hlim : Tendsto (fun i => Real.sqrt (ε i*(d-c))*Real.sqrt (C*(Real.sqrt D₁*Real.sqrt M)))
      atTop (𝓝 0) := by
    simpa only [zero_mul,Real.sqrt_zero,zero_mul] using
      ((hε.mul_const (d-c)).sqrt).mul_const (Real.sqrt (C*(Real.sqrt D₁*Real.sqrt M)))
  refine ⟨hbounds.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg_of_forall hcd.le
      (fun _ => integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))))
    (hbounds.mono fun _ h => h.2.2)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
