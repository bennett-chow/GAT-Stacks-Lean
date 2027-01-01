/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilarIntegral
import RicciFlow.Bamler.Entropy.Signs

/-! # Actual real error bounds and entropy lower bounds from selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar L1 error is at most the original selfsimilarity
parameter at each time in its band. -/
theorem IsAlmostSelfsimilar.integral_abs_bracket_sub_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ r : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    {t : ℝ} (ht : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r)) :
    (∫ x, |perelmanDifferentialBracket (S.family.metric t) (T - t)
      (kernelPotential S.family.metric K t T p) x -
      pointedNashEntropy S.family.metric K (T - r ^ 2) T p|
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ := by
  have htT := ht.2.trans_lt
    (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  have hh := h.scalar_error t ht
  rw [selfsimilarScalarError_eq_ofReal_integral hK (ha.trans ht.1) htT hTb r p] at hh
  exact (ENNReal.ofReal_le_ofReal_iff h.epsilon_pos.le).mp hh

/-- On any smaller band the actual tensor energy remains bounded by the
original parameter, rather than the larger parameter of the smaller band. -/
theorem IsAlmostSelfsimilar.integral_tensor_defect_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδε : δ ≤ ε) (hε₁ : ε < 1) :
    (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ := by
  have hε := h.epsilon_pos.trans_le hδε
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hband := Icc_subset_Icc hstart hend
  have hdom : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ J.carrier :=
    (Icc_subset_Icc hstart
      (splitting_time_order (T := T) hε hε₁ h.radius_pos).2.le).trans h.time_domain
  have hh : selfsimilarTensorError S.family.metric K T ε r p ≤ ENNReal.ofReal δ :=
    (lintegral_mono_set hband).trans h.tensor_error
  rw [selfsimilarTensorError_eq_ofReal_integral S hS hK hg (ha.trans hstart) hTb
    hdom hε hε₁ h.radius_pos p] at hh
  exact (ENNReal.ofReal_le_ofReal_iff h.epsilon_pos.le).mp hh

variable [NeZero (Module.finrank ℝ E)]

/-- At every time in the selfsimilarity band, the original Nash anchor and
scalar defect imply the Nash lower bound `-(Y+δ)`. Connectedness is not
needed. The intermediate W bound is derived from its actual bracket mean. -/
theorem IsAlmostSelfsimilar.pointedNashEntropy_ge
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    {t : ℝ} (ht : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r)) :
    -(Y + δ) ≤ pointedNashEntropy S.family.metric K t T p := by
  have hat := ha.trans ht.1
  have htT := ht.2.trans_lt
    (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  have hdef := h.integral_abs_bracket_sub_le hK ha hTb ht
  have hw := (abs_pointedWEntropy_sub_le_integral_defect hK hat htT hTb p
    (pointedNashEntropy S.family.metric K (T - r ^ 2) T p)).trans hdef
  have hτ : T - t ∈ Ioc 0 (T - a) := ⟨sub_pos.mpr htT, sub_le_sub_left hat T⟩
  have hWN := pointedWEntropy_le_nashEntropy S hS hK hg hTb hflow hcarrier hτ p
  rw [sub_sub_cancel] at hWN
  linarith only [(abs_le.mp hw).1, hanchor, hWN]

end RicciFlow.Bamler.Structure
