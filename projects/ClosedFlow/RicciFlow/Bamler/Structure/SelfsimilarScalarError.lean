/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonL1
import RicciFlow.Bamler.Structure.EntropyStability
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # A small Nash drop controls the scalar selfsimilarity error -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar error on the whole inner selfsimilarity band is controlled
by the scalar soliton modulus once the Nash drop resolves a smaller scale. -/
theorem selfsimilarScalarError_le_of_nash_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T δ ε κ r Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : 0 < ε) (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4))
    (hδκ : 2 * δ ≤ κ) (hδεκ : 2 * δ ≤ κ * ε) (hr : 0 < r)
    (hL : δ⁻¹ * r ^ 2 ≤ T - a) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hdrop : pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p)
    {t : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    selfsimilarScalarError S.base.metric K T r p t ≤
      ENNReal.ofReal (scalarSolitonL1Error (Module.finrank ℝ E) (Y + 1) κ) := by
  let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
  let τ₀ := T - t
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hκ₁ : κ ≤ 1 := hκ.2.trans (by norm_num)
  have hδ₁ : δ ≤ 1 := by linarith only [hδκ, hκ₁]
  have hκε : κ * ε ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_right hκ₁ hε.le]
  have hδε : δ ≤ ε := by linarith only [hδ, hδεκ, hκε]
  have hτ : τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2) := by
    dsimp only [splittingStart, splittingEnd] at ht
    constructor <;> dsimp only [τ₀] <;> linarith only [ht.1, ht.2]
  have hτ₀ : 0 < τ₀ := (mul_pos hε hr2).trans_le hτ.1
  have hτbound : τ₀ ≤ T - a := hτ.2.trans
    ((mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) hr2.le).trans hL)
  have hat : a ≤ t := by dsimp only [τ₀] at hτbound; linarith only [hτbound]
  have htT : t < T := by dsimp only [τ₀] at hτ₀; linarith only [hτ₀]
  have hnear (v : ℝ) (hv : v ∈ Icc (κ * τ₀) τ₀) :
      |densityWEntropy (S.base.metric (T - v)) v (fun x => K p T x (T - v)) - W| ≤ κ := by
    have hvband : v ∈ Icc ((κ * ε) * r ^ 2) ((κ * ε)⁻¹ * r ^ 2) := by
      constructor
      · have hl := mul_le_mul_of_nonneg_left hτ.1 hκ.1.le
        nlinarith only [hl, hv.1]
      · exact hv.2.trans (hτ.2.trans
          (mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hκ.1 hε) hκε) hr2.le))
    have hh := abs_pointedWEntropy_sub_nash_le_two_mul_of_small_nash_drop
      S hS hK hg hTb hflow hcarrier hδ hδ₁ hδεκ hr hL hvband p hdrop
    have hb : |densityWEntropy (S.base.metric (T - v)) v
        (fun x => K p T x (T - v)) - W| ≤ 2 * δ := by
      simpa only [SolutionOn.family_metric] using hh
    exact hb.trans hδκ
  have hW : W ≤ 0 := by
    have hρ : r ^ 2 ≤ T - a :=
      (show r ^ 2 ≤ δ⁻¹ * r ^ 2 from by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right ((one_le_inv₀ hδ).mpr hδ₁) hr2.le).trans hL
    simpa only [SolutionOn.family_metric] using
      pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier ⟨hr2, hρ⟩ p
  have hN : -(Y + 1) ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p := by
    have he := hnear τ₀ ⟨by nlinarith only [mul_le_mul_of_nonneg_right hκ₁ hτ₀.le], le_rfl⟩
    have hWN := pointedWEntropy_le_nashEntropy S hS hK hg hTb hflow hcarrier
      ⟨hτ₀, hτbound⟩ p
    simp only [SolutionOn.family_metric] at hWN
    change -Y ≤ W at hanchor
    have hl := (abs_le.mp he).1
    linarith only [hWN, hl, hanchor, hκ₁]
  have hb := integral_abs_scalar_defect_le_of_W_near_constant
    S hS hflow hcarrier hg hK (by dsimp only [τ₀]; simpa only [sub_sub_cancel] using hat)
    hτ₀ hTb p hκ ⟨by change -(Y + 1) ≤ W; linarith only [hanchor], hW⟩ hN hnear
  dsimp only [τ₀] at hb
  simp only [sub_sub_cancel] at hb
  rw [selfsimilarScalarError_eq_ofReal_integral hK hat htT hTb r p]
  exact ENNReal.ofReal_le_ofReal hb

end RicciFlow.Bamler.Structure
