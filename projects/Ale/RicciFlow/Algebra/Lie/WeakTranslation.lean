/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakCoefficientTransport

/-! # Translation of the weak equation in the original Lie algebra -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddRightInvariant]

/-- Translating source coordinates preserves the same original-coefficient
weak Maurer--Cartan equation and the actual translated test domain. -/
theorem HasWeakMaurerCartanEquationOn.translate
    {omega : P → P →L[ℝ] L} {U : Set P}
    (h : HasWeakMaurerCartanEquationOn omega U μ) (a : P) :
    HasWeakMaurerCartanEquationOn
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
    ← integral_add_right_eq_self (fun y => ψ y • ⁅omega y u, omega y v⁆) a] at hh
  simpa only [hdψ, ψ, add_sub_cancel_right] using hh

end LieAlgebra
