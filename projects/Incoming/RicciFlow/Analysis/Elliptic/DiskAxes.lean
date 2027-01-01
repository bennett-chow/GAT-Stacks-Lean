/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CommutingPlanes
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FinCases

/-! # Passing between disk Laplacians and real axes -/

open Filter InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two unnormalized second differences in the differential limit.
Only the germs of the two real restrictions at zero are relevant. -/
noncomputable def axisSum (u v : E) (f : E → ℝ) : ℝ :=
  deriv (deriv (fun t : ℝ => f (t • u))) 0 + deriv (deriv (fun t : ℝ => f (t • v))) 0

/-- Equality along the two real axes suffices for equality of the sum. -/
theorem axisSum_congr {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {u v : E} {u' v' : E'} {f : E → ℝ} {g : E' → ℝ}
    (hu : (fun t : ℝ => f (t • u)) =ᶠ[𝓝 0] (fun t : ℝ => g (t • u')))
    (hv : (fun t : ℝ => f (t • v)) =ᶠ[𝓝 0] (fun t : ℝ => g (t • v'))) :
    axisSum u v f = axisSum u' v' g := by
  unfold axisSum
  rw [hu.deriv.deriv_eq, hv.deriv.deriv_eq]

/-- In the smooth case this is the constant-coefficient plane operator. -/
theorem axisSum_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (u v : E) :
    axisSum u v f = planeLaplacian u v f 0 :=
  (planeLaplacian_zero hf u v).symm

/-- Express the second derivative of a restriction by the Hessian
without any global smoothness assumption. -/
theorem deriv_deriv_axis {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : E) :
    deriv (deriv (fun t : ℝ => f (t • v))) 0 = iteratedFDeriv ℝ 2 f 0 ![v, v] := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hz : L 0 = 0 := map_zero L
  obtain ⟨U, ho, h0, hu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hu
  have hU : L 0 ∈ U := hz.symm ▸ h0
  have pre := ho.preimage L.continuous
  have comp := L.iteratedFDerivWithin_comp_right hu ho.uniqueDiffOn pre.uniqueDiffOn
    hU (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ pre (show (0 : ℝ) ∈ L ⁻¹' U from hU),
    iteratedFDerivWithin_of_isOpen _ ho hU, hz] at comp
  have e : (fun _ : Fin 2 => L 1) = ![v, v] := by
    funext i
    fin_cases i <;> simp [L]
  have hi : deriv (deriv (fun t : ℝ => f (t • v))) 0 = iteratedDeriv 2 (f ∘ L) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    rfl
  rw [hi, iteratedDeriv_eq_iteratedFDeriv, comp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, e]

/-- A complex Laplacian at the center only sees the two real restrictions. -/
theorem axisSum_complex {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    axisSum 1 Complex.I f = Δ f 0 := by
  rw [axisSum, deriv_deriv_axis hf, deriv_deriv_axis hf,
    laplacian_eq_iteratedFDeriv_complexPlane]

end Real
