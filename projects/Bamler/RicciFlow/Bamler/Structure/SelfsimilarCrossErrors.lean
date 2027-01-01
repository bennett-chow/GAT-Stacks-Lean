/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.CrossSolitonErrorTransfer
import RicciFlow.Bamler.Entropy.CrossPotentialEvolution
import RicciFlow.Bamler.Structure.WeightedScalarTraceError

/-! # Transferring the weighted almost-soliton errors to a second pole -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform weighted measure comparison transfers every scalar error
w-W-cB from the selfsimilar U-pole to the T-pole on a compact subinterval.
The source weighted estimate and both integrability facts are derived.
The cases c=0 and c=2 supply the heat and scalar-curvature errors. -/
theorem IsAlmostSelfsimilar.cross_scalar_error_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b u v T U δ ε α Y C : ℝ} {q : M}
    (h : IsAlmostSelfsimilar S K U δ 1 q) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart U δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hflow : Ioo a U ⊆ J.regular) (hcarrier : Icc a U ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (huv : u ≤ v) (hvT : v < T)
    (hband : Icc u v ⊆ Icc (splittingStart U ε 1) (splittingEnd U ε 1))
    (hC : 0 ≤ C) (p : M)
    (hν : ∀ t ∈ Icc u v, conjugateKernelMeasure S.base.metric K T p t ≤
      ENNReal.ofReal C • (conjugateKernelMeasure S.base.metric K U q t).withDensity
        (fun x => ENNReal.ofReal (Real.exp (α * kernelPotential S.base.metric K t U q x))))
    (c : ℝ) :
    let G := fun t =>
      let f := kernelPotential S.base.metric K t U q
      ∫ x, |perelmanDifferentialBracket (S.base.metric t) (U - t) f x -
        pointedNashEntropy S.base.metric K (U - 1) U q -
          c * kernelSolitonTrace S.base.metric K t U q x|
            ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn G (Icc u v) ∧ (∫ t in u..v, G t) ≤
      C * (ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ +
        |c| * weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ) := by
  let W := pointedNashEntropy S.base.metric K (U - 1) U q
  let e := fun t x => |perelmanDifferentialBracket (S.base.metric t) (U - t)
    (kernelPotential S.base.metric K t U q) x - W - c * kernelSolitonTrace S.base.metric K t U q x|
  let F := fun t => ∫ x, e t x * Real.exp (α * kernelPotential S.base.metric K t U q x)
    ∂conjugateKernelMeasure S.base.metric K U q t
  let G := fun t => ∫ x, e t x ∂conjugateKernelMeasure S.base.metric K T p t
  let band := Icc (splittingStart U ε 1) (splittingEnd U ε 1)
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart U ε 1 := by
    have ha' : a ≤ U - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
    have hh := ha'.trans_lt (sub_lt_sub_left ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) U)
    simpa only [splittingStart, one_pow, mul_one] using hh
  have hdU := (splitting_time_order (T := U) hε.1 hε.2 (by norm_num : (0 : ℝ) < 1)).2
  have ht (t : ℝ) (hh : t ∈ Icc u v) : t ∈ Ioo a (min T U) :=
    ⟨hs.trans_le (hband hh).1, lt_min (hh.2.trans_lt hvT) ((hband hh).2.trans_lt hdU)⟩
  have hGc : ContinuousOn G (Icc u v) := by
    have hc := (integral_exp_cross_potential_scalar_soliton_error_continuousOn S hS hK hg
      hTb hUb (Ioo_subset_Icc_self.trans hcarrier) p q W c 0).mono (fun t hh => ht t hh)
    simpa only [zero_mul, Real.exp_zero, mul_one] using hc
  have hGi := hGc.integrableOn_Icc (μ := volume)
  have hsrc := h.weighted_scalar_trace_error_integrable_and_le hS hK hg ha hUb hflow hcarrier
    hε hsmall hα (by simpa only [one_pow, SolutionOn.family_metric] using hanchor) c
  simp only [one_pow, inv_one, one_mul, SolutionOn.family_metric] at hsrc
  change IntegrableOn F band ∧ (∫ t in band, F t) ≤
    ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ +
      |c| * weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ at hsrc
  have hFi : IntegrableOn F (Icc u v) := hsrc.1.mono_set hband
  have hpoint (t : ℝ) (hh : t ∈ Icc u v) : G t ≤ C * F t :=
    (scalar_soliton_error_integrable_and_integral_le_of_measure_le hK
      (ht t hh).1.le ((ht t hh).2.trans_le (min_le_right _ _)) hUb q W c α hC (hν t hh)).2
  have hmono : (∫ t in Icc u v, G t) ≤ C * ∫ t in band, F t := by
    calc
      _ ≤ ∫ t in Icc u v, C * F t := by
        apply integral_mono_ae hGi (hFi.const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpoint t ht
      _ = C * ∫ t in Icc u v, F t := integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply setIntegral_mono_set hsrc.1
        · exact Eventually.of_forall (fun t => integral_nonneg fun x =>
            mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        · exact Eventually.of_forall hband
  refine ⟨hGi, ?_⟩
  rw [intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
  exact hmono.trans (mul_le_mul_of_nonneg_left hsrc.2 hC)

end RicciFlow.Bamler.Structure
