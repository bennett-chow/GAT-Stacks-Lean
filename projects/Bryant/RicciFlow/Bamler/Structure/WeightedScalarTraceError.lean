/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedHeatSoliton
import RicciFlow.Bamler.Structure.WeightedTraceSoliton

/-! # Weighted scalar soliton errors assembled from bracket and trace -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every scalar combination `w-W-cB` has a controlled normalized weighted
time integral, with the original Nash anchor and arbitrary real trace
coefficient. Actual integrability is part of the conclusion. -/
theorem IsAlmostSelfsimilar.weighted_scalar_trace_error_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) (c : ℝ) :
    let F := fun t =>
      let f := kernelPotential S.family.metric K t T p
      ∫ x, |perelmanDifferentialBracket (S.family.metric t) (T - t) f x -
        pointedNashEntropy S.family.metric K (T - r ^ 2) T p -
        c * kernelSolitonTrace S.family.metric K t T p x| * Real.exp (α * f x)
          ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ +
          |c| * weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let f := fun t => kernelPotential S.family.metric K t T p
  let A := fun t x => perelmanDifferentialBracket (S.family.metric t) (T - t) (f t) x - W
  let B := fun t x => kernelSolitonTrace S.family.metric K t T p x
  let e := fun t x => Real.exp (α * f t x)
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let F := fun t => ∫ x, |A t x - c * B t x| * e t x ∂ν t
  let P := fun t => ∫ x, |A t x| * e t x ∂ν t
  let Q := fun t => ∫ x, |B t x| * e t x ∂ν t
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) (sq_pos_of_pos h.radius_pos)) T)
  have hdT := (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime (t : ℝ) (ht : t ∈ band) : t ∈ Ioo a T :=
    ⟨hs.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hFc : ContinuousOn F band := by
    have hh := (integral_exp_kernelPotential_scalar_soliton_error_continuousOn S hS hK hg hTb
      (Ioo_subset_Icc_self.trans hcarrier) p W c α).mono (fun t ht => htime t ht)
    simpa only [F, A, B, f, e, ν, SolutionOn.family_metric] using hh
  have hFi : IntegrableOn F band := hFc.integrableOn_Icc
  obtain ⟨hPi, hP⟩ := h.weighted_scalar_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor
  obtain ⟨hQi, hQ⟩ := h.weighted_trace_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor
  change IntegrableOn P band at hPi
  change IntegrableOn Q band at hQi
  have hpoint (t : ℝ) (ht : t ∈ band) : F t ≤ P t + |c| * Q t := by
    have hf := kernelPotential_contMDiff hK (htime t ht).1.le (htime t ht).2 hTb p
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime t ht).1.le (htime t ht).2.le hTb p
    have hAc : Continuous (A t) :=
      (perelmanDifferentialBracket_contMDiff (S.family.metric t) (T - t) hf).continuous.sub
        continuous_const
    have hBc : Continuous (B t) :=
      (continuous_const.mul ((metricScalar_smooth (S.family.metric t)).continuous.add
        (contMDiff_laplacian_leviCivita (S.family.metric t) hf).continuous)).sub continuous_const
    have he : Continuous (e t) := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
    have hi {v : M → ℝ} (hc : Continuous v) : Integrable v (ν t) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPint := hi (hAc.abs.mul he)
    have hQint := hi (hBc.abs.mul he)
    calc
      F t ≤ ∫ x, |A t x| * e t x + |c| * (|B t x| * e t x) ∂ν t := by
        apply integral_mono (hi ((hAc.sub (continuous_const.mul hBc)).abs.mul he))
          (hPint.add (hQint.const_mul |c|))
        intro x
        have htri : |A t x - c * B t x| ≤ |A t x| + |c| * |B t x| := by
          simpa only [abs_mul] using abs_sub (A t x) (c * B t x)
        have hh := mul_le_mul_of_nonneg_right htri (Real.exp_pos (α * f t x)).le
        change |A t x - c * B t x| * e t x ≤ |A t x| * e t x + |c| * (|B t x| * e t x)
        dsimp only [e] at hh ⊢
        nlinarith only [hh]
      _ = P t + |c| * Q t := by
        erw [integral_add hPint (hQint.const_mul |c|), integral_const_mul]
        rfl
  have hbound : (∫ t in band, F t) ≤ (∫ t in band, P t) + |c| * (∫ t in band, Q t) := by
    calc
      _ ≤ ∫ t in band, P t + |c| * Q t := by
        apply integral_mono_ae hFi (hPi.add (hQi.const_mul |c|))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpoint t ht
      _ = _ := by rw [integral_add hPi (hQi.const_mul |c|), integral_const_mul]
  refine ⟨hFi, ?_⟩
  calc
    _ ≤ r⁻¹ ^ 2 * ((∫ t in band, P t) + |c| * (∫ t in band, Q t)) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg r⁻¹)
    _ = r⁻¹ ^ 2 * (∫ t in band, P t) + |c| * (r⁻¹ ^ 2 * (∫ t in band, Q t)) := by ring
    _ ≤ _ := add_le_add hP (mul_le_mul_of_nonneg_left hQ (abs_nonneg c))

end RicciFlow.Bamler.Structure
