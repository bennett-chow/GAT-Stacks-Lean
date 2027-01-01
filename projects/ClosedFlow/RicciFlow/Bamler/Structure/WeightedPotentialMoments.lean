/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarPotentialMoments
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Uniform exponentially weighted centered potential moments -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A flow-independent bound from the doubled polynomial moment and
exponential mass, valid for every weight in [0,1/4]. -/
def weightedPotentialMomentBound (n : ℕ) (Y : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (selfsimilarPotentialMomentBound n Y (2 * m)) *
    Real.sqrt (Real.exp ((n : ℝ) + 1))

theorem weightedPotentialMomentBound_nonneg (n : ℕ) (Y : ℝ) (m : ℕ) :
    0 ≤ weightedPotentialMomentBound n Y m :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Cauchy--Schwarz combines the actual doubled centered moment and
exponential mass. Both integrability and the uniform bound are produced
from the original selfsimilarity and Nash anchor. -/
theorem IsAlmostSelfsimilar.weighted_potential_moment_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r t Y α : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (m : ℕ) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let f := fun x => kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + W)
    let ν := conjugateKernelMeasure S.family.metric K T p t
    let w := fun x => Real.exp (α * kernelPotential S.family.metric K t T p x)
    Integrable (fun x => |f x| ^ m * w x) ν ∧
      (∫ x, |f x| ^ m * w x ∂ν) ≤ weightedPotentialMomentBound (Module.finrank ℝ E) Y m := by
  dsimp only
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let c := (Module.finrank ℝ E : ℝ) / 2 + W
  let f := kernelPotential S.family.metric K t T p
  let ν := conjugateKernelMeasure S.family.metric K T p t
  let P := fun x => |f x - c| ^ m
  let w := fun x => Real.exp (α * f x)
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hat := ha.trans (hstart.trans ht.1)
  have htT := ht.2.trans_lt (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hfc : Continuous f := (kernelPotential_contMDiff hK hat htT hTb p).continuous
  have hPc : Continuous P := (hfc.sub continuous_const).abs.pow m
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul hfc)
  have hPi : Integrable (fun x => (P x) ^ 2) ν :=
    (hPc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwi : Integrable (fun x => (w x) ^ 2) ν :=
    (hwc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPbound : (∫ x, (P x) ^ 2 ∂ν) ≤
      selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y (2 * m) := by
    simpa only [P, ← pow_mul, Nat.mul_comm m 2] using
      (h.potential_moment_integrable_and_le hS hK hg ha hTb hflow hcarrier
        hε hsmall hanchor ht (2 * m)).2
  have hwbound : (∫ x, (w x) ^ 2 ∂ν) ≤ Real.exp ((Module.finrank ℝ E : ℝ) + 1) := by
    have heq (x : M) : (w x) ^ 2 = Real.exp ((2 * α) * f x) := by
      dsimp only [w]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simp_rw [heq]
    exact h.integral_exp_potential_le hS hK hg ha hTb hflow hδε
      ⟨by linarith only [hα.1], by linarith only [hα.2]⟩ ht
  have hcs := integral_sqrt_mul_sqrt_le hPi hwi
    (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  have hP0 (x : M) : 0 ≤ P x := pow_nonneg (abs_nonneg _) _
  have hw0 (x : M) : 0 ≤ w x := (Real.exp_pos _).le
  simp only [Real.sqrt_sq (hP0 _), Real.sqrt_sq (hw0 _)] at hcs
  refine ⟨(hPc.mul hwc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), hcs.trans ?_⟩
  exact mul_le_mul (Real.sqrt_le_sqrt hPbound) (Real.sqrt_le_sqrt hwbound)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The weighted centered potential moments are time-integrable on every closed
subinterval of the target band, with the actual interval length as factor.
The endpoints may coincide. -/
theorem IsAlmostSelfsimilar.weighted_potential_moment_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y α : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) (m : ℕ) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x, |kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + W)| ^ m *
        Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ (d - s) *
        weightedPotentialMomentBound (Module.finrank ℝ E) Y m := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let c := (Module.finrank ℝ E : ℝ) / 2 + W
  let F := fun t => ∫ x, |kernelPotential S.family.metric K t T p x - c| ^ m *
    Real.exp (α * kernelPotential S.family.metric K t T p x)
    ∂conjugateKernelMeasure S.family.metric K T p t
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have has := ha.trans (hstart.trans (hband (left_mem_Icc.mpr hsd)).1)
  have hdT := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hfc : ContinuousOn
      (fun z : ℝ × M => kernelPotential S.family.metric K z.1 T p z.2)
      (Icc s d ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime (fun t x => |kernelPotential S.family.metric K t T p x - c| ^ m *
        Real.exp (α * kernelPotential S.family.metric K t T p x))
      (((hfc.sub continuousOn_const).abs.pow m).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hfc)))
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hb (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ weightedPotentialMomentBound (Module.finrank ℝ E) Y m :=
    (h.weighted_potential_moment_integrable_and_le hS hK hg ha hTb hflow hcarrier hε hsmall hα
      hanchor (hband ht) m).2
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  have hh := intervalIntegral.integral_mono_on hsd hFi
    (intervalIntegrable_const (c := weightedPotentialMomentBound (Module.finrank ℝ E) Y m)) hb
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh

end RicciFlow.Bamler.Structure
