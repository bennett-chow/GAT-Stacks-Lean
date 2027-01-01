/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorFlowMapProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorKernelScalingProof

/-! # Theorem 15.69: the kernel along a pair of flow lines, `k' = -(n/2) k / σ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (15.71) (TeX l.5589), used in the proof of
Theorem 15.69 at l.5722–5724. This file proves (P-1) `Thm1569DilationKernelDerivStatement'`
(`Thm1569SurvivorFlowMapProof.lean`) as `thm1569DilationKernelDeriv'`, and with it the child
`Thm1569DilationPotentialStatement'` (`hPot`) unconditionally (`thm1569DilationPotential'`).

## Proof

By composition with `thm1569_kernel_flowLine_hasDerivAt` (`Thm1569SurvivorKernelScalingProof.lean`:
chart chain rule for `K` along the two flow lines of `∂_𝔱 - ∇f`, joint smoothness
`contMDiffOn_regularPartHeatKernel_chartProd`, and the binder `Thm1569KernelIdentity` with
`τ₁ = -σ`, `τ₀ = -(1+a)σ`), which gives a derivative `k'` with `-σ k' = (n/2) k`. Since
`t - a(-t) = (1+a)t` and `σ < 0`, `k' = -(n/2) k / σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **`k' = -(n/2) k / σ` along a pair of flow lines** ((15.71), TeX l.5589). For flow lines `γ`
(at `σ ∈ J`) and `β` (at `(1+a)σ ∈ J'`) of `∂_𝔱 - ∇f`, `J ⊆ Iio 0`, `a > 0`, the function
`k(t) = K(γ t; β((1+a)t))` has derivative `-(n/2) k(σ)/σ` at `σ`. -/
theorem thm1569_dilationKernel_hasDerivAt {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (hK : Thm1569KernelIdentity R.flow n x₀) {J J' : Set ℝ} {γ β : ℝ → R.flow.SpaceTime}
    (hγ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J)
    (hβ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J')
    (hJ : J ⊆ Iio 0) {a σ : ℝ} (ha : 0 < a) (hσ : σ ∈ J) (hσ' : (1 + a) * σ ∈ J') :
    HasDerivAt (fun t => R.flow.regularPartHeatKernel (γ t) (β ((1 + a) * t)))
      (-((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ σ) (β ((1 + a) * σ)) / σ) σ := by
  have hσ0 : σ < 0 := hJ hσ
  have hℓ : ∀ t : ℝ, t - a * -t = (1 + a) * t := fun t => by ring
  obtain ⟨k', hk', hrel⟩ := thm1569_kernel_flowLine_hasDerivAt hT hx₀ hK hγ hβ hJ ha hσ
    (by rw [hℓ]; exact hσ')
  simp only [hℓ] at hk' hrel
  refine hk'.congr_deriv ?_
  rw [eq_div_iff hσ0.ne]
  linear_combination (-1 : ℝ) * hrel

/-! ## The nodes -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(P-1) `Thm1569DilationKernelDerivStatement'`, proved**: the pair's times are `(-∞, 0]`
(`hZ.2.1`), and `thm1569_dilationKernel_hasDerivAt` applies with the setting's binder
`Thm1569KernelIdentity`. -/
theorem thm1569DilationKernelDeriv' {n Δ : ℕ} :
    Thm1569DilationKernelDerivStatement'.{u} E n Δ := by
  intro _ _ _ _ _ _ _ _ _ _ hZ _ x₀ hx₀ _ _ _ _ hker _ _ _ hJ0 hγ _ ha _ _ _ _ hβ _ hσ hσ'
  exact thm1569_dilationKernel_hasDerivAt hZ.2.1 hx₀ hker hγ hβ hJ0 ha hσ hσ'

variable (E) in
/-- **Child 2 `Thm1569DilationPotentialStatement'` (Theorem 15.69, `hPot`), proved**:
`thm1569DilationPotential'_of_kernelDeriv` over (P-1) `thm1569DilationKernelDeriv'`. -/
theorem thm1569DilationPotential' {n Δ : ℕ} : Thm1569DilationPotentialStatement'.{u} E n Δ :=
  thm1569DilationPotential'_of_kernelDeriv E (thm1569DilationKernelDeriv' E)

end RicciFlow.Bamler.Structure
