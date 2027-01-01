/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedTensorSoliton

/-! # The squared backward-time tensor error on inner subintervals -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original weighted tensor error controls its squared backward-time
version on every ordered inner subinterval, with factor T-s. Both the
integrability and the error budget come from the original selfsimilarity. -/
theorem IsAlmostSelfsimilar.weighted_tensor_sq_time_error_on_subband
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b s d T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let G := fun t => ∫ x, (T - t) ^ 2 * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn G (Icc s d) ∧ (∫ t in s..d, G t) ≤
      (T - s) * weightedTensorSolitonError (Module.finrank ℝ E) Y ε δ := by
  dsimp only
  let F := fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
    Real.exp (α * kernelPotential S.family.metric K t T p x)
      ∂conjugateKernelMeasure S.family.metric K T p t
  let G := fun t => ∫ x, (T - t) ^ 2 * kernelSolitonDefectSq S.family.metric K t T p x *
    Real.exp (α * kernelPotential S.family.metric K t T p x)
      ∂conjugateKernelMeasure S.family.metric K T p t
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have hsrc := h.weighted_tensor_error_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hα hanchor
  change IntegrableOn F band ∧ (∫ t in band, F t) ≤
    weightedTensorSolitonError (Module.finrank ℝ E) Y ε δ at hsrc
  have hi : IntegrableOn F (Icc s d) := hsrc.1.mono_set hband
  have heq : G = fun t => (T - t) * F t := by
    funext t
    dsimp only [G, F]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hGi : IntegrableOn (fun t => (T - t) * F t) (Icc s d) :=
    IntegrableOn.continuousOn_mul (continuousOn_const.sub continuousOn_id) hi isCompact_Icc
  have hdT := (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have hF0 (t : ℝ) (ht : t ∈ band) : 0 ≤ F t :=
    integral_nonneg (fun x => mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (ht.2.trans hdT.le))
        (kernelSolitonDefectSq_nonneg _ _ _ _ _ _)) (Real.exp_pos _).le)
  have hτs : 0 ≤ T - s :=
    sub_nonneg.mpr ((hband (left_mem_Icc.mpr hsd)).2.trans hdT.le)
  have hsub : (∫ t in Icc s d, F t) ≤ ∫ t in band, F t := by
    apply setIntegral_mono_set hsrc.1
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hF0 t ht
    · exact Eventually.of_forall hband
  change IntegrableOn G (Icc s d) ∧ (∫ t in s..d, G t) ≤ _
  rw [heq]
  refine ⟨hGi, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ t in Icc s d, (T - s) * F t := by
      apply integral_mono_ae hGi (hi.const_mul (T - s))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 T) (hF0 t (hband ht))
    _ = (T - s) * ∫ t in Icc s d, F t := integral_const_mul _ _
    _ ≤ (T - s) * ∫ t in band, F t := mul_le_mul_of_nonneg_left hsub hτs
    _ ≤ _ := mul_le_mul_of_nonneg_left hsrc.2 hτs

end RicciFlow.Bamler.Structure
