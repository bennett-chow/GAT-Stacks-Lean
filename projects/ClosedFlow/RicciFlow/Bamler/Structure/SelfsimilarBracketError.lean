/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity

/-! # The original bracket error integrated over a smaller time band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original scalar-error condition gives an integrable time error on
every target subinterval. No Nash lower bound or Ricci equation is used. -/
theorem IsAlmostSelfsimilar.abs_bracket_integrable_and_le_on
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδε : δ ≤ ε) (hε₁ : ε < 1) (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x,
      |perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x - W|
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ (ε⁻¹ * r ^ 2) * δ := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let F := fun t => ∫ x,
    |perelmanDifferentialBracket (S.family.metric t) (T - t)
      (kernelPotential S.family.metric K t T p) x - W|
      ∂conjugateKernelMeasure S.family.metric K T p t
  have hε : 0 < ε := h.epsilon_pos.trans_le hδε
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hs := hband (left_mem_Icc.mpr hsd)
  have hd := hband (right_mem_Icc.mpr hsd)
  have has := (ha.trans hstart).trans hs.1
  have hdT := hd.2.trans_lt (splitting_time_order (T := T) hε hε₁ h.radius_pos).2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hc : ContinuousOn F (Icc s d) := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime
    (fun t x => |perelmanDifferentialBracket (S.family.metric t) (T - t)
      (kernelPotential S.family.metric K t T p) x - W|)
    ((kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn.sub
      continuousOn_const).abs
  have hi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hc)
  have hb := intervalIntegral.integral_mono_on hsd hi (intervalIntegrable_const (c := δ))
    (fun t ht => h.integral_abs_bracket_sub_le hK ha hTb
      ((Icc_subset_Icc hstart hend) (hband ht)))
  rw [intervalIntegral.integral_const] at hb
  simp only [smul_eq_mul] at hb
  have hlen : d - s ≤ ε⁻¹ * r ^ 2 := by
    have hh := hs.1
    dsimp only [splittingStart] at hh
    linarith only [hh, hdT]
  exact ⟨hc.integrableOn_Icc, hb.trans
    (mul_le_mul_of_nonneg_right hlen h.epsilon_pos.le)⟩

end RicciFlow.Bamler.Structure
