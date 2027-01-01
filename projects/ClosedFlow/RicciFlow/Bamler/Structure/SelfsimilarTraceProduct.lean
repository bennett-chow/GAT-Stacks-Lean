/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarTraceEnergy
import RicciFlow.Analysis.Heat.Evolving.HomogeneousMoments
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # The test-square weighted soliton trace error

This proves the error in Bamler III `eq_intint_bounds_3` directly from
the original tensor defect and weighted eighth test-function moment.
The explicit fourth radius power avoids a rescaled flow construction.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized trace times the test square has an integrable,
scale-correct vanishing bound. A Nash lower bound is unnecessary here. -/
theorem IsAlmostSelfsimilar.sq_mul_abs_trace_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d A : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδε : δ ≤ ε) (hε₁ : ε < 1) (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u : ℝ → M → ℝ) (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let F := fun t => ∫ x, u t x ^ 2 * |kernelSolitonTrace S.family.metric K t T p x|
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ r ^ 4 *
        (Real.sqrt (ε⁻¹ + (ε⁻¹) ^ 5 * A) *
          Real.sqrt ((Module.finrank ℝ E : ℝ) * ε⁻¹ * δ)) := by
  have hε : 0 < ε := h.epsilon_pos.trans_le hδε
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := hband (left_mem_Icc.mpr hsd)
  have hd := hband (right_mem_Icc.mpr hsd)
  have has := (ha.trans hstart).trans hs.1
  have hdT := hd.2.trans_lt (splitting_time_order (T := T) hε hε₁ h.radius_pos).2
  have hL : T - s ≤ ε⁻¹ * r ^ 2 := by
    have hh := hs.1
    dsimp only [splittingStart] at hh
    linarith only [hh]
  have hU := integral_abs_pow_le_of_homogeneous_weighted_moment hK hg has hsd hdT hTb
    p u hu 4 8 5 (by decide) (by decide) hL h.radius_pos
    (by simpa only [(by decide : Even (8 : ℕ)).pow_abs] using hA)
  simp only [(by decide : Even (4 : ℕ)).pow_abs] at hU
  obtain ⟨_, hB⟩ := h.trace_sq_integrable_and_le_on hS hK hg ha hTb hδε hε₁ hsd hband
  have hu₂ : ContinuousOn (Function.uncurry (fun (t : ℝ) (x : M) => u t x ^ 2))
      (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hu z hz).pow 2
  obtain ⟨hi, hb⟩ := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb
    p (fun t x => u t x ^ 2) (fun t x => kernelSolitonTrace S.family.metric K t T p x)
    hu₂
    (kernelSolitonTrace_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn
  simp only [abs_mul, abs_sq, ← pow_mul] at hi hb
  refine ⟨hi, hb.trans ?_⟩
  have hh := mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply hh.trans_eq
  rw [show (Module.finrank ℝ E : ℝ) * (ε⁻¹ * r ^ 2) * δ =
    r ^ 2 * ((Module.finrank ℝ E : ℝ) * ε⁻¹ * δ) by ring]
  rw [Real.sqrt_mul (pow_nonneg h.radius_pos.le 6), Real.sqrt_mul (sq_nonneg r)]
  rw [show r ^ (4 + 2) = (r ^ 3) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg h.radius_pos.le 3), Real.sqrt_sq h.radius_pos.le]
  ring

end RicciFlow.Bamler.Structure
