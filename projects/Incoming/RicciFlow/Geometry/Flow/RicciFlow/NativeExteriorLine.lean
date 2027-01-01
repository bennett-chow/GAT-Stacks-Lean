/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExponentialTrace

/-! # Exterior derivative on a complex line -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Differentiate the one-form identity only where it holds on a
neighborhood. Both derivatives are real. -/
def nativeExteriorLineContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → ℝ) (α : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p : E),
    ContDiffAt ℝ 2 u p → DifferentiableAt ℝ α p →
    (∀ v : E, ∀ᶠ z in 𝓝 p, α z ![v] = -(fderiv ℝ u z (Complex.I • v)) / 2) →
    ∀ v : E, _root_.extDeriv α p ![v, Complex.I • v] =
      (fderiv ℝ (fderiv ℝ u) p v v +
        fderiv ℝ (fderiv ℝ u) p (Complex.I • v) (Complex.I • v)) / 2

/-- Evaluate the two alternating derivatives with the sign in
dᶜu(v) = −du(iv)/2. -/
theorem native_exterior_line : nativeExteriorLineContract := by
  intro E _ _ u α p hu hα he v
  have hh := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (w a : E) : fderiv ℝ (fun z => α z ![w]) p a =
      -(fderiv ℝ (fderiv ℝ u) p a (Complex.I • w)) / 2 := by
    have he' : (fun z => α z ![w]) =ᶠ[𝓝 p]
        (fun z => (-(2 : ℝ)⁻¹) • fderiv ℝ u z (Complex.I • w)) := by
      filter_upwards [he w] with z hz
      rw [hz, smul_eq_mul]
      ring
    let L := ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)
    have hm : HasFDerivAt (fun z => fderiv ℝ u z (Complex.I • w))
        (L.comp (fderiv ℝ (fderiv ℝ u) p)) p :=
      L.hasFDerivAt.comp p hh.hasFDerivAt
    rw [he'.fderiv_eq, fderiv_fun_const_smul hm.differentiableAt, hm.fderiv]
    simp [L, div_eq_mul_inv, mul_comm]
  have h₀ : Fin.removeNth (0 : Fin 2) ![v, Complex.I • v] = ![Complex.I • v] := by
    funext i
    fin_cases i
    rfl
  have h₁ : Fin.removeNth (1 : Fin 2) ![v, Complex.I • v] = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [extDeriv_apply hα, Fin.sum_univ_two, h₀, h₁, hd, hd]
  simp [smul_smul, Complex.I_mul_I]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
