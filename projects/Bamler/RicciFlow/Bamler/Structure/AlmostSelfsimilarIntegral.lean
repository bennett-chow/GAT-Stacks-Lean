/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-!
# The selfsimilar tensor error is the source's finite real integral

Joint continuity of the actual tensor defect and the conjugate measure gives
spatial and temporal integrability on the closed selfsimilarity band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual integrated tensor error agrees with the finite real integral
on the closed band. No additional integrability hypothesis is imposed. -/
theorem selfsimilarTensorError_eq_ofReal_integral
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ J.carrier)
    (hε : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) :
    selfsimilarTensorError S.family.metric K T ε r p = ENNReal.ofReal
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x
          ∂conjugateKernelMeasure S.family.metric K T p t) := by
  let B := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let F := fun t x ↦ (T - t) * kernelSolitonDefectSq S.family.metric K t T p x
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε hε₁ hr
  have hB : B ⊆ Icc a T := fun t ht ↦ ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hF : ContinuousOn (Function.uncurry F) (B ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg has hsd hdT hTb hcarrier p)
  have hFi (t : ℝ) (ht : t ∈ B) :
      Integrable (F t) (conjugateKernelMeasure S.family.metric K T p t) := by
    let := hK.isProbabilityMeasure_conjugate (hB ht).1 (hB ht).2 hTb p
    have hc : Continuous (F t) := continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hF)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans hdT)) hTb p hB F hF
  have hi := hmean.integrableOn_Icc (μ := volume)
  have hnn (t : ℝ) (ht : t ∈ B) (x : M) : 0 ≤ F t x :=
    mul_nonneg (sub_nonneg.mpr (hB ht).2) (kernelSolitonDefectSq_nonneg _ _ _ _ _ _)
  have hmean_nn : 0 ≤ᵐ[volume.restrict B]
      (fun t ↦ ∫ x, F t x ∂conjugateKernelMeasure S.family.metric K T p t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact integral_nonneg (hnn t ht)
  change (∫⁻ t in B, ∫⁻ x, ENNReal.ofReal (F t x)
    ∂conjugateKernelMeasure S.family.metric K T p t) = _
  calc
    _ = ∫⁻ t in B, ENNReal.ofReal
        (∫ x, F t x ∂conjugateKernelMeasure S.family.metric K T p t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (ofReal_integral_eq_lintegral_ofReal (hFi t ht)
        (Filter.Eventually.of_forall (hnn t ht))).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hi hmean_nn).symm

end RicciFlow.Bamler.Structure
