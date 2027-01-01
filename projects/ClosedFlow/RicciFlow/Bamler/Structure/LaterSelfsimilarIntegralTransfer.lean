/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.LaterSelfsimilarMeasureTransfer
import RicciFlow.Analysis.Heat.Evolving.MomentMeasureTransfer
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity

/-! # Space-time integral transfer from a later selfsimilar pole

The orientation needed in Bamler III, Prop_extending_splitting_maps_almost_radial:
the earlier pole's measure is controlled by an exponential weight of the later
selfsimilar pole. No selfsimilarity of the earlier pole is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual earlier-pole space-time integral of every nonnegative continuous
observable is bounded by its actual exponentially weighted later-pole integral.
Both time-integrability assertions are derived, on any ordered closed subband. -/
theorem IsAlmostSelfsimilar.conjugate_integral_at_earlier_pole_le_weighted
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ r Y D β θ w s d : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hβ : 0 < β) (hθ : θ ∈ Ioo (0 : ℝ) 1) (horder : U ≤ T)
    (hsmall : δ ≤ crossPoleTransferThreshold (Module.finrank ℝ E) (Y + 1) D β θ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - U| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (U - β⁻¹ * r ^ 2) U) (q : M)
    (hsd : s ≤ d) (hband : Icc s d ⊆ Icc (U - r ^ 2) (U - θ * r ^ 2))
    (F : ℝ → M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x) :
    let ho := splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le hTb)
    let hδβ := hsmall.trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ.1).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha hsep
      (by simpa only [min_eq_right horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 (horder.trans hTb) q)).toReal
        ≤ D * r →
    let weight := fun t x => Real.exp (crossPoleTransferExponent (Module.finrank ℝ E) *
      kernelPotential S.base.metric K t T p x)
    IntegrableOn (fun t => ∫ x, F t x ∂conjugateKernelMeasure S.base.metric K U q t)
        (Icc s d) ∧
      IntegrableOn (fun t => ∫ x, weight t x * F t x
        ∂conjugateKernelMeasure S.base.metric K T p t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, F t x ∂conjugateKernelMeasure S.base.metric K U q t) ≤
        crossPoleTransferBound (Module.finrank ℝ E) (Y + 1) D β θ *
          ∫ t in s..d, ∫ x, weight t x * F t x
            ∂conjugateKernelMeasure S.base.metric K T p t := by
  dsimp only
  intro hD
  have hmeasure := h.conjugate_measure_at_earlier_pole_le_weighted hS hK hg ha hTb hflow
    hβ hθ horder hsmall hanchor hsep hw q hD
  let n := Module.finrank ℝ E
  let σ := crossPoleTransferCutoff n β θ
  have hσ := crossPoleTransferCutoff_pos_le n hβ hθ.1
  have hσβ : σ ≤ β := by linarith only [hσ.2.1, hβ]
  have hσone : σ ≤ 1 := by linarith only [hσ.2.2.2.1]
  have hinv : β⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ.1 hσβ
  have hsepσ : |T - U| ≤ σ⁻¹ * r ^ 2 :=
    hsep.trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg r))
  have hδσ : δ ≤ σ / 8 := hsmall.trans
    (distanceExpansionThreshold_pos_le n (Y + 1) D hσ.1).2
  have hdU : d < U := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (sub_lt_self U (mul_pos hθ.1 (sq_pos_of_pos h.radius_pos)))
  have hdT : d < T := hdU.trans_le horder
  have hsσ : s ∈ Icc (min T U - σ⁻¹ * r ^ 2) (min T U) := by
    rw [min_eq_right horder]
    have hi : r ^ 2 ≤ σ⁻¹ * r ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((one_le_inv₀ hσ.1).mpr hσone) (sq_nonneg r)
    exact ⟨(sub_le_sub_left hi U).trans (hband (left_mem_Icc.mpr hsd)).1,
      hsd.trans hdU.le⟩
  have has : a ≤ s :=
    (distanceExpansion_initial_time_valid hσ.1 h.epsilon_pos hδσ ha hsepσ hsσ).1
  have hfc := (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
    (show Icc s d ×ˢ (univ : Set M) ⊆ Ico a T ×ˢ univ from
      fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hwc := Real.continuous_exp.comp_continuousOn
    (hfc.const_mul (crossPoleTransferExponent n))
  exact moving_integral_integrable_and_le_of_measure_le hK hg has hsd hdU hdT
    (horder.trans hTb) hTb q p F _ hF hwc hF0 (fun _ _ _ => (Real.exp_pos _).le)
    (crossPoleTransferBound_pos _ _ _ _ _).le (fun t ht => hmeasure t (hband ht))

end RicciFlow.Bamler.Structure
