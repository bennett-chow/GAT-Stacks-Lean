/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Entropy.CenteredPotentialMean
import RicciFlow.Bamler.Entropy.Signs

/-! # Signed potential mean from the original selfsimilar Nash anchor -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original Nash lower bound forces its parameter to be nonnegative.
No sign restriction on the caller's parameter is needed. -/
theorem IsAlmostSelfsimilar.nash_lower_parameter_nonneg
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) : 0 ≤ Y := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
  have hscale : r ^ 2 ∈ Ioc (0 : ℝ) (T - a) := by
    refine ⟨hr2, ?_⟩
    have hh := mul_le_mul_of_nonneg_right hinv hr2.le
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  have hn := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier hscale p
  linarith only [hanchor, hn]

/-- The signed mean of the potential centered at the original Nash anchor
is small throughout the inner band. This is Bamler III `eq_int_NN_bound`.
It does not assume a sign for Y or connectedness of the manifold. -/
theorem IsAlmostSelfsimilar.centered_potential_mean_abs_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r t Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    |∫ x, kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
      ∂conjugateKernelMeasure S.family.metric K T p t| ≤ 2 * δ * (1 + Y / ε) := by
  have hY := h.nash_lower_parameter_nonneg hS hK hg ha hTb hflow hcarrier hanchor
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hat := ha.trans (hstart.trans ht.1)
  have htT := ht.2.trans_lt (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have hτ : T - t ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2) := by
    dsimp only [splittingStart, splittingEnd] at ht
    constructor <;> linarith only [ht.1, ht.2]
  have hr : r ^ 2 ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2) := by
    constructor
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hε.2.le (sq_nonneg r)
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((one_le_inv₀ hε.1).mpr hε.2.le) (sq_nonneg r)
  rw [integral_centered_kernelPotential_eq_nash_sub hK hat htT hTb]
  simpa only [sub_sub_cancel] using
    h.pointedNashEntropy_oscillation_le hS hK hg ha hTb hflow hcarrier hδε hY hanchor hτ hr

end RicciFlow.Bamler.Structure
