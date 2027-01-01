/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Uniform potential-gradient energy on an almost-selfsimilar band

The original scalar lower bound and actual pointed Perelman energy control
the potential-gradient contribution to Bamler III `eq_nabq2_bound_C`.
The same kernel is restricted to the original selfsimilarity time domain.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The tau-squared potential gradient energy has a uniform homogeneous
time bound. No entropy, staticity, splitting map or positive dimension is needed. -/
theorem IsAlmostSelfsimilar.potential_gradient_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) :
    let F := fun t => ∫ x, (T - t) ^ 2 *
      normGradSqFun (S.base.metric t) (kernelPotential S.base.metric K t T p) x
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        ((Module.finrank ℝ E : ℝ) / 2 + δ / ε) * r ^ 4 / ε ^ 2 := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t x => normGradSqFun (g t) (kernelPotential g K t T p) x
  let F := fun t => ∫ x, (T - t) ^ 2 * Q t x ∂ν t
  let C := (Module.finrank ℝ E : ℝ) / 2 + δ / ε
  let U := r ^ 2 / ε
  have hδ0 : 0 < δ := h.epsilon_pos
  have hε0 : 0 < ε := hε.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (fun t ht => ⟨(htime ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g
      (u := fun t => kernelPotential g K t T p) hmetric hf).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb p htime
      (fun t x => (T - t) ^ 2 * Q t x)
      (((continuousOn_const.sub continuousOn_fst).pow 2).mul hQc)
  have hK' := hK.restrict hg ha
    (hstart.trans_lt (horder.1.trans horder.2)) hTb
  have hg' := hg.mono ha hTb
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ U * C := by
    have hτ : 0 < T - t := sub_pos.mpr (ht.2.trans_lt horder.2)
    have hτU : T - t ≤ U := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      dsimp only [U]
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hb := kernelPotential_gradient_energy_le S hS hK' hg' (hsub ht).1
      (ht.2.trans_lt horder.2) le_rfl
      hflow h.time_domain p (h.scalar_lower t (hsub ht))
    change (∫ x, Q t x ∂ν t) ≤
      (Module.finrank ℝ E : ℝ) / (2 * (T - t)) - (-δ * r⁻¹ ^ 2) at hb
    have hmul := mul_le_mul_of_nonneg_left hb hτ.le
    have hcancel : (T - t) *
        ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) - (-δ * r⁻¹ ^ 2)) =
        (Module.finrank ℝ E : ℝ) / 2 + (T - t) * (δ * r⁻¹ ^ 2) := by
      field_simp [hτ.ne']
      ring
    rw [hcancel] at hmul
    have hscale : U * (δ * r⁻¹ ^ 2) = δ / ε := by
      dsimp only [U]
      field_simp [h.radius_pos.ne', hε.1.ne']
    have hτQ : (T - t) * (∫ x, Q t x ∂ν t) ≤ C := by
      apply hmul.trans
      apply add_le_add le_rfl
      rw [← hscale]
      exact mul_le_mul_of_nonneg_right hτU (by positivity)
    change (∫ x, (T - t) ^ 2 * Q t x ∂ν t) ≤ _
    rw [integral_const_mul]
    calc
      _ = (T - t) * ((T - t) * ∫ x, Q t x ∂ν t) := by ring
      _ ≤ (T - t) * C := mul_le_mul_of_nonneg_left hτQ hτ.le
      _ ≤ U * C := mul_le_mul_of_nonneg_right hτU hC
  have hlen : d - s ≤ U := by
    dsimp only [s, d, splittingStart, splittingEnd, U]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hb := intervalIntegral.integral_mono_on (μ := volume) horder.1.le
    (hFc.intervalIntegrable_of_Icc horder.1.le) (intervalIntegrable_const (c := U * C)) hp
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  refine ⟨hFc.integrableOn_Icc, hb.trans ?_⟩
  calc
    _ ≤ U * (U * C) := mul_le_mul_of_nonneg_right hlen (mul_nonneg hU hC)
    _ = C * r ^ 4 / ε ^ 2 := by dsimp only [U]; ring

end RicciFlow.Bamler.Structure
