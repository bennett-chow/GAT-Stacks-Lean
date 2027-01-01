/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedPotentialMoments
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedCenteredBracketIntegral

/-! # The weighted centered bracket square from original geometric hypotheses -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- Dimensionless second-moment constant for the centered actual bracket. -/
def weightedBracketSecondMomentBound (n : ℕ) (Y ε : ℝ) : ℝ :=
  5 * ε⁻¹ * (2 * (5 * (n : ℝ) + 1) * selfsimilarWeightedEnergyBound n Y ε +
    weightedPotentialMomentBound n Y 2 + (n : ℝ) ^ 2 / 4 * Real.exp ((n : ℝ) + 1))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The bracket square is integrable with a radius-square bound, derived
from improved energy and the centered potential moment. -/
theorem IsAlmostSelfsimilar.weighted_bracket_sq_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x,
      (perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x - W) ^ 2 *
        Real.exp (2 * α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        r ^ 2 * weightedBracketSecondMomentBound (Module.finrank ℝ E) Y ε := by
  let n : ℝ := Module.finrank ℝ E
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let band := Icc s d
  let L := ε⁻¹ * r ^ 2
  let C := 10 * (5 * n + 1) * L
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let f := fun t => kernelPotential S.family.metric K t T p
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let q := fun t => normGradSqFun (S.family.metric t) (f t)
  let w := fun t x => Real.exp (2 * α * f t x)
  let G := fun t => ∫ x,
    ((T - t) * normSq0S (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x) +
    (T - t) * normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (f t) x) +
    q t x + (T - t) * q t x ^ 2 +
      (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) * w t x ∂ν t
  let Z := fun t => ∫ x, (f t x - n / 2 - W) ^ 2 * w t x ∂ν t
  let A := fun t => ∫ x, w t x ∂ν t
  let F := fun t => ∫ x,
    (perelmanDifferentialBracket (S.family.metric t) (T - t) (f t) x - W) ^ 2 * w t x ∂ν t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := mul_nonneg (inv_nonneg.mpr hε.1.le) (sq_nonneg r)
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hs : a ≤ s := ha.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T)
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have htime : band ⊆ Icc a T := fun t ht => ⟨hs.trans ht.1, ht.2.trans hdT.le⟩
  have hL (t : ℝ) (ht : t ∈ band) : T - t ≤ L := by
    have hh := ht.1
    dsimp only [s, splittingStart] at hh
    dsimp only [L]
    linarith only [hh]
  obtain ⟨hGi, hGb⟩ := h.weighted_energy_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor
  change IntegrableOn G band at hGi
  change (∫ t in band, G t) ≤ selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε at hGb
  have hcut : 1 / (5120 * (n + 2)) ≤ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 5120 * (n + 2))).mpr
    nlinarith only [hn]
  have hα2 : 2 * α ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨by linarith only [hα.1], by linarith only [hα.2.trans hcut]⟩
  obtain ⟨hZi0, hZb0⟩ := h.weighted_potential_moment_time_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hα2 hanchor hsd.le (Subset.rfl) 2
  have hZi : IntegrableOn Z band := by simpa only [sq_abs, sub_add_eq_sub_sub] using hZi0
  have hZb : (∫ t in band, Z t) ≤ (d - s) * weightedPotentialMomentBound
      (Module.finrank ℝ E) Y 2 := by
    simpa only [sq_abs, sub_add_eq_sub_sub, intervalIntegral.integral_of_le hsd.le,
      ← integral_Icc_eq_integral_Ioc] using hZb0
  have hfc : ContinuousOn (fun z : ℝ × M => f z.1 z.2) (band ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun z hz => ⟨⟨hs.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hwc : ContinuousOn (fun z : ℝ × M => w z.1 z.2) (band ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hfc.const_mul (2 * α))
  have hAc : ContinuousOn A band := hK.continuousOn_conjugate_moving_integral hg
    (hs.trans_lt (hsd.trans hdT)) hTb p htime w hwc
  have hAi := hAc.integrableOn_Icc (μ := volume)
  have hAb : (∫ t in band, A t) ≤ (d - s) * Real.exp (n + 1) := by
    have hh := integral_mono_ae hAi (integrable_const (Real.exp (n + 1))) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact h.integral_exp_potential_le hS hK hg ha hTb hflow hδε
        ⟨hα2.1, hα2.2.trans (by norm_num)⟩ ht)
    simpa only [band, setIntegral_const,
      Real.volume_real_Icc_of_le (show s ≤ d from hsd.le), smul_eq_mul] using hh
  have hFc : ContinuousOn F band := hK.continuousOn_conjugate_moving_integral hg
    (hs.trans_lt (hsd.trans hdT)) hTb p htime
    (fun t x => (perelmanDifferentialBracket (S.family.metric t) (T - t) (f t) x - W) ^ 2 *
      w t x)
    ((((kernelPotential_bracket_contMDiffOn_closed_band hK hg hs hdT hTb p).continuousOn.sub
      continuousOn_const).pow 2).mul hwc)
  have hp (t : ℝ) (ht : t ∈ band) : F t ≤ C * G t + 5 * Z t + (5 * n ^ 2 / 4) * A t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact integral_centered_bracket_sq_le_weighted_energy (S.family.metric t)
      (kernelPotential_contMDiff hK (htime ht).1 (ht.2.trans_lt hdT) hTb p)
      (sub_nonneg.mpr (htime ht).2) (hL t ht) α W (ν t)
  have hFi := hFc.integrableOn_Icc (μ := volume)
  have hCG : IntegrableOn (fun t => C * G t) band := hGi.const_mul C
  have h5Z : IntegrableOn (fun t => 5 * Z t) band := hZi.const_mul 5
  have h5A : IntegrableOn (fun t => (5 * n ^ 2 / 4) * A t) band := hAi.const_mul _
  have hm := integral_mono_ae hFi ((hCG.add h5Z).add h5A)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hp t ht)
  dsimp only [Pi.add_apply] at hm
  have hsum : IntegrableOn (fun t => C * G t + 5 * Z t) band := hCG.add h5Z
  rw [integral_add hsum h5A, integral_add hCG h5Z,
    integral_const_mul, integral_const_mul, integral_const_mul] at hm
  have hlen : d - s ≤ L := (sub_le_sub_right hdT.le s).trans (hL s (left_mem_Icc.mpr hsd.le))
  have hZC := weightedPotentialMomentBound_nonneg (Module.finrank ℝ E) Y 2
  have hZle := hZb.trans (mul_le_mul_of_nonneg_right hlen hZC)
  have hGle := mul_le_mul_of_nonneg_left hGb hC0
  have hAle := hAb.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)
  have hconst := mul_le_mul_of_nonneg_left hAle (by positivity : 0 ≤ 5 * n ^ 2 / 4)
  refine ⟨hFi, ?_⟩
  change (∫ t in band, F t) ≤ _
  dsimp only [C, L, n] at hm
  dsimp only [C, L, weightedBracketSecondMomentBound, n] at hGle ⊢
  dsimp only [L, n] at hZle hconst
  nlinarith only [hm, hGle, hZle, hconst]

/-- The same bracket-square budget holds on every closed subinterval of
the target band, including coincident endpoints. -/
theorem IsAlmostSelfsimilar.weighted_bracket_sq_integrable_and_le_on
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d α Y : ℝ} {p : M}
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
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x,
      (perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x - W) ^ 2 *
        Real.exp (2 * α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤
        r ^ 2 * weightedBracketSecondMomentBound (Module.finrank ℝ E) Y ε := by
  obtain ⟨hi, hb⟩ := h.weighted_bracket_sq_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hα hanchor
  refine ⟨hi.mono_set hband, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  apply le_trans _ hb
  exact setIntegral_mono_set hi
    (Eventually.of_forall (fun t => integral_nonneg
      (fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)))
    (Eventually.of_forall hband)

end RicciFlow.Bamler.Structure
