import IndexTheory.Index.PrequantLocal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linter

/-!
# Prequantization (S8, part 1): circle-valued transitions

If a real function `D` agrees modulo `ℤ`, near `y₀`, with a smooth function `g` up to a
constant, then `y ↦ exp(2πi D(y))` is smooth at `y₀` and its logarithmic derivative at `y₀` is
`2πi dg(y₀)` (`circleExp_local`).
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.PrequantizationProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The complex exponential `t ↦ exp(2πi (t + K))` and its derivative. -/
theorem hasDerivAt_expTwoPiI (K t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((2 * Real.pi * (s + K) : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((2 * Real.pi * (t + K) : ℝ) : ℂ) * Complex.I) *
        ((2 * Real.pi : ℝ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * (s + K)) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id t).add_const K).const_mul (2 * Real.pi)
  exact (h1.ofReal_comp.mul_const Complex.I).cexp

theorem contDiff_expTwoPiI (K : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => Complex.exp (((2 * Real.pi * (s + K) : ℝ) : ℂ) * Complex.I)) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const))).mul contDiff_const)

/-- **Local smoothness and logarithmic derivative of `exp(2πi D)`.** -/
theorem circleExp_local (D g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {B : Set M} (hB : IsOpen B)
    {y₀ : M} (hy₀ : y₀ ∈ B) (hD : ∀ y ∈ B, D y - g y - (D y₀ - g y₀) ∈ intReal) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (Circle.exp (2 * Real.pi * D y) : ℂ)) y₀ ∧
      ∀ X : TangentSpace I y₀, (Circle.exp (2 * Real.pi * D y₀) : ℂ)⁻¹ *
          mvfderiv I (fun y => (Circle.exp (2 * Real.pi * D y) : ℂ)) y₀ X =
        (2 * Real.pi * Complex.I) * ((mvfderiv I g y₀ X : ℝ) : ℂ) := by
  set K := D y₀ - g y₀ with hK
  let h : ℝ → ℂ := fun s => Complex.exp (((2 * Real.pi * (s + K) : ℝ) : ℂ) * Complex.I)
  have heq : ∀ y ∈ B, (Circle.exp (2 * Real.pi * D y) : ℂ) = h (g y) := by
    intro y hy
    obtain ⟨n, hn⟩ := hD y hy
    have hn' : (n : ℝ) = D y - g y - K := hn
    have hc : Circle.exp (2 * Real.pi * D y) = Circle.exp (2 * Real.pi * (g y + K)) :=
      Circle.exp_eq_exp.2 ⟨n, by rw [hn']; ring⟩
    rw [hc, Circle.coe_exp]
  have hev : (fun y => (Circle.exp (2 * Real.pi * D y) : ℂ)) =ᶠ[𝓝 y₀] h ∘ g :=
    Filter.eventually_of_mem (hB.mem_nhds hy₀) heq
  have hh : ContDiff ℝ ∞ h := contDiff_expTwoPiI K
  refine ⟨((hh.contMDiff.comp hg).contMDiffAt).congr_of_eventuallyEq hev, fun X => ?_⟩
  rw [mvfderiv_congr_of_eventuallyEq hev,
    mvfderiv_comp_apply y₀ (hh.contMDiff.mdifferentiable (by simp) _)
      (hg.mdifferentiable (by simp) _),
    mvfderiv_eq_fderiv, heq y₀ hy₀, (hasDerivAt_expTwoPiI K (g y₀)).hasFDerivAt.fderiv]
  have hne : h (g y₀) ≠ 0 := Complex.exp_ne_zero _
  change (h (g y₀))⁻¹ * ((mvfderiv I g y₀ X : ℝ) • (h (g y₀) * ((2 * Real.pi : ℝ) * Complex.I))) =
    _
  rw [Complex.real_smul]
  field_simp
  push_cast
  ring

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
