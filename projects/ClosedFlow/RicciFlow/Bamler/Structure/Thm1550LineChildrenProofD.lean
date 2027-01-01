/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLineConstancyChildren

/-! # Theorem 15.50 (v): the kernel-derivative line child, over the chain rule along a line

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 ("By (eq_K_infty_spatial_symm) we have `∂_s f_s = ∇y∞_l · ∇f_s`"). This
file proves `Thm1550LineKernelDerivStatement` (`Thm1550EntropyLineConstancyChildren.lean`) over
one named child, `Thm1550LineKernelChainRuleStatement`: along the line,
`∂_s K(x_s; y) = ∇_{x₁}K(x_s; y) · ∇y∞_l(x_s)`, read in a regular chart at time `t` around
`x_s` whose slice lies in `ℛ_{(a,0)}`. The identity (iv) (`Thm1550KernelIdentity`) turns the
right side into `-∇_{x₀}K(x_s; y) · ∇y∞_l(y)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the chain rule along a `y∞_l`-line).** With the hypotheses of
`Thm1550LineKernelDerivStatement`, for `s ∈ (α, β)` there is a regular chart `c₁` containing
time `t`, whose time-`t` slice lies in `ℛ_{(a,0)}`, and `p₁` with `c₁(p₁, t) = x_s = (t, γ s)`,
such that for every `y = c₀(p₀, s₀)` in a regular chart at an earlier time `s₀ < t` with slice
in `ℛ_{(a,0)}`: `∂_s K(x_s; y) = ∇_{x₁}K(x_s; y) · ∇y∞_l(x_s)` (gradients in `c₁` at time `t`).

*Why true.* (1) Restrict a regular chart around the regular point `x_s` (`t ∈ (a, 0)`) to a
small neighbourhood (`RegularChart.restrictOpen`), so its time-`t` slice lies in `ℛ_{(a,0)}`
and is a local isometry onto its image (`RegularChart.localIsometry`). There `∇y∞_l` is unit
(`Thm1550Gram`) and parallel (`Thm1550Hessian`), so locally `g_t = dy² + g_N` with
`y = y∞_l`; then `|s' - s| = |y(γ s') - y(γ s)| ≤ d_t(γ s', γ s) ≤ |s' - s|` forces the
`N`-component of `γ` to be constant near `s`, i.e. `γ` is the integral curve of `∇y∞_l` there,
smooth with velocity `∇y∞_l`. (2) `K(·; y)` is smooth in the later variable on `ℛ` (the heat
equation, Bamler II Theorem 9.12(f)), so the chain rule gives the derivative
`dK(∇y∞_l) = ⟨∇_{x₁}K, ∇y∞_l⟩`. -/
def Thm1550LineKernelChainRuleStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        ∀ s ∈ Ioo α β, ∃ (c₁ : R.flow.RegularChart) (h₁ : (t : ℝ) ∈ c₁.times),
          (∀ p, c₁.toSpaceTime (p, ⟨t, h₁⟩) ∈ thm1550Reg R.flow a) ∧
          ∃ p₁ : c₁.Carrier, c₁.toSpaceTime (p₁, ⟨t, h₁⟩) = ⟨t, γ s⟩ ∧
          ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times), s₀ < (t : ℝ) →
            (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) → ∀ p₀ : c₀.Carrier,
            HasDerivAt (fun s' => R.flow.regularPartHeatKernel ⟨t, γ s'⟩
                (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩)))
              ((c₁.metric t).inner p₁
                (gradientFun (c₁.metric t) (fun q => R.flow.regularPartHeatKernel
                  (c₁.toSpaceTime (q, ⟨t, h₁⟩)) (c₀.toSpaceTime (p₀, ⟨s₀, h₀⟩))) p₁)
                (gradientFun (c₁.metric t) (fun q => yinf l (c₁.toSpaceTime (q, ⟨t, h₁⟩)))
                  p₁)) s

/-- **`Thm1550LineKernelDerivStatement` over the chain rule along the line**, by the kernel
identity (iv). -/
theorem thm1550LineKernelDeriv_of_chainRule {k : ℕ}
    (hCR : Thm1550LineKernelChainRuleStatement.{u} E k) :
    Thm1550LineKernelDerivStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 l α β hαβ γ hreg hLip hlin c₀ s₀ h₀ hs₀ hsl₀ p₀ s hs
  obtain ⟨c₁, h₁, hsl₁, p₁, hp₁, hd⟩ := hCR Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D
    ξ hξ yinf hconv hgram hhess htime htie hker t hat ht0 l α β hαβ γ hreg hLip hlin s hs
  have hid := hker c₁ c₀ t s₀ h₁ h₀ hs₀ hsl₁ hsl₀ l p₁ p₀
  rw [hp₁] at hid
  exact (hd c₀ s₀ h₀ hs₀ hsl₀ p₀).congr_deriv (eq_neg_of_add_eq_zero_left hid)

end RicciFlow.Bamler.Structure
