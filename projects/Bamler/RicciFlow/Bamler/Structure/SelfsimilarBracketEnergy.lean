/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarPotentialMoments
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.CenteredBracketIntegral

/-! # The centered bracket second moment from original geometric hypotheses -/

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
def selfsimilarBracketSecondMomentBound (n : ℕ) (Y ε : ℝ) : ℝ :=
  5 * ε⁻¹ * ((5 * (n : ℝ) + 1) * selfsimilarWeightedEnergyBound n Y ε +
    selfsimilarPotentialMomentBound n Y 2 + (n : ℝ) ^ 2 / 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The bracket square is integrable with a radius-square bound, derived
from improved energy and the centered potential moment. -/
theorem IsAlmostSelfsimilar.bracket_sq_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x,
      (perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x - W) ^ 2
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        r ^ 2 * selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y ε := by
  let n : ℝ := Module.finrank ℝ E
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let band := Icc s d
  let L := ε⁻¹ * r ^ 2
  let C := 5 * (5 * n + 1) * L
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let f := fun t => kernelPotential S.family.metric K t T p
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let q := fun t => normGradSqFun (S.family.metric t) (f t)
  let G := fun t => ∫ x,
    (T - t) * normSq0S (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x) +
    (T - t) * normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (f t) x) +
    q t x + (T - t) * q t x ^ 2 + 1 / (T - t) + 1 / (T - t) ∂ν t
  let Z := fun t => ∫ x, (f t x - n / 2 - W) ^ 2 ∂ν t
  let F := fun t => ∫ x,
    (perelmanDifferentialBracket (S.family.metric t) (T - t) (f t) x - W) ^ 2 ∂ν t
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
  have hα : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / (5120 * (n + 2))) := ⟨le_rfl, by positivity⟩
  obtain ⟨hGi0, hGb0⟩ := h.weighted_energy_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor
  have hGi : IntegrableOn G band := by
    simpa only [G, q, f, ν, mul_zero, zero_mul, Real.exp_zero, mul_one] using hGi0
  have hGb : (∫ t in band, G t) ≤ selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε := by
    simpa only [G, q, f, ν, mul_zero, zero_mul, Real.exp_zero, mul_one] using hGb0
  obtain ⟨hZi0, hZb0⟩ := h.potential_moment_time_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hanchor hsd.le (Subset.rfl) 2
  have hZi : IntegrableOn Z band := by simpa only [sq_abs, sub_add_eq_sub_sub] using hZi0
  have hZb : (∫ t in band, Z t) ≤ (d - s) * selfsimilarPotentialMomentBound
      (Module.finrank ℝ E) Y 2 := by
    simpa only [sq_abs, sub_add_eq_sub_sub, intervalIntegral.integral_of_le hsd.le,
      ← integral_Icc_eq_integral_Ioc] using hZb0
  have hFc : ContinuousOn F band := hK.continuousOn_conjugate_moving_integral hg
    (hs.trans_lt (hsd.trans hdT)) hTb p htime
    (fun t x => (perelmanDifferentialBracket (S.family.metric t) (T - t) (f t) x - W) ^ 2)
    (((kernelPotential_bracket_contMDiffOn_closed_band hK hg hs hdT hTb p).continuousOn.sub
      continuousOn_const).pow 2)
  have hp (t : ℝ) (ht : t ∈ band) : F t ≤ C * G t + 5 * Z t + 5 * n ^ 2 / 4 := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hh := integral_centered_bracket_sq_le_scaled_energy (S.family.metric t)
      (kernelPotential_contMDiff hK (htime ht).1 (ht.2.trans_lt hdT) hTb p)
      (sub_nonneg.mpr (htime ht).2) (hL t ht) W (ν t)
    simpa only [probReal_univ, mul_one] using hh
  have hFi := hFc.integrableOn_Icc (μ := volume)
  have hCG : IntegrableOn (fun t => C * G t) band := hGi.const_mul C
  have h5Z : IntegrableOn (fun t => 5 * Z t) band := hZi.const_mul 5
  have hm := integral_mono_ae hFi ((hCG.add h5Z).add (integrable_const (5 * n ^ 2 / 4)))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hp t ht)
  dsimp only [Pi.add_apply] at hm
  have hsum : IntegrableOn (fun t => C * G t + 5 * Z t) band := hCG.add h5Z
  rw [integral_add hsum (integrable_const _), integral_add hCG h5Z,
    integral_const_mul, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le hsd.le, smul_eq_mul] at hm
  have hlen : d - s ≤ L := (sub_le_sub_right hdT.le s).trans (hL s (left_mem_Icc.mpr hsd.le))
  have hZC := selfsimilarPotentialMomentBound_nonneg (Module.finrank ℝ E) Y 2
  have hZle := hZb.trans (mul_le_mul_of_nonneg_right hlen hZC)
  have hGle := mul_le_mul_of_nonneg_left hGb hC0
  have hconst := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 5 * n ^ 2 / 4)
  refine ⟨hFi, ?_⟩
  change (∫ t in band, F t) ≤ _
  dsimp only [C, L, n] at hm
  dsimp only [C, L, selfsimilarBracketSecondMomentBound, n] at hGle ⊢
  dsimp only [L, n] at hZle hconst
  nlinarith only [hm, hGle, hZle, hconst]

/-- The same bracket-square budget holds on every closed subinterval of
the target band, including coincident endpoints. -/
theorem IsAlmostSelfsimilar.bracket_sq_integrable_and_le_on
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x,
      (perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x - W) ^ 2
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤
        r ^ 2 * selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y ε := by
  obtain ⟨hi, hb⟩ := h.bracket_sq_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hanchor
  refine ⟨hi.mono_set hband, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  apply le_trans _ hb
  exact setIntegral_mono_set hi
    (Eventually.of_forall (fun t => integral_nonneg (fun x => sq_nonneg _)))
    (Eventually.of_forall hband)

end RicciFlow.Bamler.Structure
