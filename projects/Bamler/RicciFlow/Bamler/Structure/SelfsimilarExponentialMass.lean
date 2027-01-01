/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Structure.ExponentialPotential

/-! # Uniform exponential mass on a selfsimilarity target band -/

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

/-- The scalar lower bound in almost-selfsimilarity gives a uniform
exponential mass on every smaller band. No entropy lower bound or
connectedness assumption is needed. -/
theorem IsAlmostSelfsimilar.integral_exp_potential_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hδε : δ ≤ ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2))
    {t : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    (∫ x, Real.exp (α * kernelPotential S.family.metric K t T p x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        Real.exp ((Module.finrank ℝ E : ℝ) + 1) := by
  have hε : 0 < ε := h.epsilon_pos.trans_le hδε
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have htδ := (Icc_subset_Icc hstart hend) ht
  have htT := htδ.2.trans_lt
    (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  have hτ : T - t ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at ht
    linarith only [ht.1]
  have hprod : (T - t) * (δ * r⁻¹ ^ 2) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hτ
      (mul_nonneg h.epsilon_pos.le (sq_nonneg r⁻¹))
    have heq : ε⁻¹ * r ^ 2 * (δ * r⁻¹ ^ 2) = δ / ε := by
      field_simp [h.radius_pos.ne']
    rw [heq] at hh
    exact hh.trans ((div_le_one hε).mpr hδε)
  have hR : ∀ x, -δ * r⁻¹ ^ 2 ≤ metricScalarAt (S.base.metric t) x := by
    simpa only [SolutionOn.family_metric] using h.scalar_lower t htδ
  have hm := integral_exp_kernelPotential_le S hS hflow hg hK (ha.trans htδ.1) htT hTb p hα hR
  have hcoef : (Module.finrank ℝ E : ℝ) - (T - t) * (-δ * r⁻¹ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) + 1 := by nlinarith only [hprod]
  have hb := (mul_le_mul_of_nonneg_right hcoef hα.1).trans
    (mul_le_of_le_one_right (by positivity) (hα.2.trans (by norm_num)))
  exact hm.trans (Real.exp_le_exp.mpr hb)

end RicciFlow.Bamler.Structure
