/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakMaurerCartan

/-! # Translation of the actual weak Maurer–Cartan equation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [μ.IsAddRightInvariant]

/-- Translating domain coordinates preserves the weak MC equation, with the
actual translated testing domain and the same translation-invariant measure. -/
theorem HasWeakMaurerCartanEquationOn.translate
    {omega : P → P →L[ℝ] E} {U : Set P}
    (h : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ) (a : P) :
    HasWeakMaurerCartanEquationOn (I := I) (G := G)
      (fun x => omega (x + a)) ((fun x => x + a) ⁻¹' U) μ := by
  intro u v φ hφ hc hs
  let ψ : P → ℝ := fun y => φ (y - a)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subRight a)
  have hψs : tsupport ψ ⊆ U := by
    intro y hy
    have hy' := hs ((tsupport_comp_subset_preimage φ (continuous_id.sub continuous_const)) hy)
    simpa only [mem_preimage, Pi.sub_apply, id_eq, sub_add_cancel] using hy'
  have hdψ (y : P) : fderiv ℝ ψ y = fderiv ℝ φ (y - a) := by
    simpa only [ContinuousLinearMap.comp_id] using!
      ((hφ.differentiable (by simp) (y - a)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const a)).fderiv
  have hh := h u v ψ hψ hψc hψs
  rw [← integral_add_right_eq_self (fun y =>
    (fderiv ℝ ψ y u) • omega y v - (fderiv ℝ ψ y v) • omega y u) a,
    ← integral_add_right_eq_self (fun y =>
      ψ y • tangentBracket (I := I) (G := G) (omega y u) (omega y v)) a] at hh
  simpa only [hdψ, ψ, add_sub_cancel_right] using hh

end LieGroup
