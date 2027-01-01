/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilarIntegral
import RicciFlow.Bamler.Structure.EntropyStability
import RicciFlow.Bamler.Entropy.PointedPhysicalDissipation

/-!
# The tensor condition follows from a small Nash drop

The source's integrated soliton error is exactly half the corresponding
pointed W drop. The checked Nash-to-W estimate therefore proves the tensor
condition in the forward direction of almost selfsimilarity.
-/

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

/-- The actual selfsimilar tensor error is precisely half the pointed W
drop across its backward-scale band. -/
theorem selfsimilarTensorError_eq_half_W_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) :
    selfsimilarTensorError S.family.metric K T ε r p = ENNReal.ofReal
      ((densityWEntropy (S.family.metric (T - ε * r ^ 2)) (ε * r ^ 2)
          (fun y ↦ K p T y (T - ε * r ^ 2)) -
        densityWEntropy (S.family.metric (T - ε⁻¹ * r ^ 2)) (ε⁻¹ * r ^ 2)
          (fun y ↦ K p T y (T - ε⁻¹ * r ^ 2))) / 2) := by
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε hε₁ hr
  have hB : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ J.carrier :=
    (Icc_subset_Icc has hdT.le).trans hcarrier
  rw [selfsimilarTensorError_eq_ofReal_integral S hS hK hg has hTb hB hε hε₁ hr p]
  have hi := integral_pointedSolitonDefect_eq_W_sub S hS hK hg hTb hflow hcarrier
    has hsd.le hdT p
  dsimp only [splittingStart, splittingEnd] at hi ⊢
  simp only [sub_sub_cancel] at hi
  congr 1
  linarith only [hi]

variable [NeZero (Module.finrank ℝ E)]

/-- A Nash drop at most `δ` on the outer band gives tensor error at most
`2δ` on the inner selfsimilarity band. This proves the first forward
condition when `2δ ≤ ε`, without an entropy or scalar lower-bound input. -/
theorem selfsimilarTensorError_le_of_nash_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T δ ε r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε₁ : ε < 1) (hδε : 2 * δ ≤ ε) (hr : 0 < r)
    (hL : δ⁻¹ * r ^ 2 ≤ T - a) (p : M)
    (hdrop : pointedNashEntropy S.family.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.family.metric K (T - δ⁻¹ * r ^ 2) T p) :
    selfsimilarTensorError S.family.metric K T ε r p ≤ ENNReal.ofReal (2 * δ) := by
  have hε : 0 < ε := (mul_pos (by norm_num : (0 : ℝ) < 2) hδ).trans_le hδε
  have hδ₁ : δ ≤ 1 := by linarith only [hδ, hδε, hε₁]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsmall : ε * r ^ 2 ≤ ε⁻¹ * r ^ 2 :=
    mul_le_mul_of_nonneg_right (hε₁.le.trans ((one_le_inv₀ hε).mpr hε₁.le)) hr2.le
  have hLε : ε⁻¹ * r ^ 2 ≤ T - a :=
    (mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ (show δ ≤ ε by linarith only [hδ, hδε])) hr2.le).trans hL
  have has : a ≤ splittingStart T ε r := by
    dsimp [splittingStart]
    linarith only [hLε]
  have h1 := abs_pointedWEntropy_sub_nash_le_two_mul_of_small_nash_drop S hS hK hg hTb
    hflow hcarrier hδ hδ₁ hδε hr hL ⟨le_rfl, hsmall⟩ p hdrop
  have h2 := abs_pointedWEntropy_sub_nash_le_two_mul_of_small_nash_drop S hS hK hg hTb
    hflow hcarrier hδ hδ₁ hδε hr hL ⟨hsmall, le_rfl⟩ p hdrop
  rw [selfsimilarTensorError_eq_half_W_drop S hS hK hg has hTb hflow hcarrier hε hε₁ hr p]
  apply ENNReal.ofReal_le_ofReal
  have hu := (abs_le.mp h1).2
  have hl := (abs_le.mp h2).1
  linarith only [hu, hl]

end RicciFlow.Bamler.Structure
