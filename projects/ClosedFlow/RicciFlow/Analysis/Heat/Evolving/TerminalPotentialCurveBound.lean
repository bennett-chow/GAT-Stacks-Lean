/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalLower
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve

/-!
# Perelman's Harnack inequality integrated along a space-time curve

For the actual Ricci kernel `K(p, T; ·, T - τ)` with potential `f`, the pointwise
Perelman sign `v ≤ 0` and the backward potential equation give, along any smooth
curve `γ`, `d/dτ (√τ f(τ, γ τ)) ≤ (√τ / 2) (R + |γ'|²)` with the metric at
`T - τ`. Integrating against a uniform bound `R + |γ'|² ≤ A` gives the curve
comparison used for local Gaussian lower bounds (Perelman's reduced-length bound).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open DifferentialGeometry.Analysis.Calculus
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The scalar algebra of the curve comparison: Perelman's sign, the backward
potential equation and Cauchy--Schwarz give a nonpositive derivative. -/
theorem curve_bound_algebra {σ r P L G R X V A n c : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hrr : r * r = σ) (hrc : r * A / 2 ≤ c)
    (hbr : σ * (2 * L - G + R) + P - n ≤ 0) (hcs : 0 ≤ G - 2 * X + V)
    (hb : R + V ≤ A) :
    1 / (2 * r) * P + r * (L - G + R - n / (2 * σ) + X) - c * 1 ≤ 0 := by
  have hn : 2 * σ * (n / (2 * σ)) = n := by field_simp
  have hkey : P + 2 * σ * (L - G + R - n / (2 * σ) + X) ≤ σ * A := by
    nlinarith only [hbr, mul_nonneg hσ.le hcs, mul_le_mul_of_nonneg_left hb hσ.le, hn]
  have he : 1 / (2 * r) * P + r * (L - G + R - n / (2 * σ) + X) =
      (P + 2 * σ * (L - G + R - n / (2 * σ) + X)) / (2 * r) := by
    rw [← hrr]
    field_simp
  have hd : (P + 2 * σ * (L - G + R - n / (2 * σ) + X)) / (2 * r) ≤ r * A / 2 := by
    rw [div_le_iff₀ (by positivity), ← hrr]
    rw [← hrr] at hkey
    nlinarith only [hkey]
  rw [he]
  linarith only [hd, hrc]

/-- Perelman's curve comparison: if `R + |γ'|² ≤ A` (metric at `T - σ`) along a
smooth curve for `σ ∈ [τ₀, τ₁]`, then `√τ₁ f(τ₁, γ τ₁) ≤ √τ₀ f(τ₀, γ τ₀) +
(A/2) √τ₁ (τ₁ - τ₀)` for the actual terminal potential `f`. -/
theorem terminalPotential_curve_bound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hE : WeightedTerminalEntropyLaw S.base.metric K a b)
    (hT : T ∈ Ioc a b) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ01 : τ₀ ≤ τ₁) (hτ₁ : τ₁ < T - a)
    (p : M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ σ ∈ Icc τ₀ τ₁, S.scalar (T - σ) (γ σ) +
      (S.base.metric (T - σ)).inner (γ σ) (mfderiv 𝓘(ℝ, ℝ) I γ σ 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ σ 1) ≤ A) :
    Real.sqrt τ₁ * terminalPotential (Module.finrank ℝ E) K p T τ₁ (γ τ₁) ≤
      Real.sqrt τ₀ * terminalPotential (Module.finrank ℝ E) K p T τ₀ (γ τ₀) +
        A / 2 * Real.sqrt τ₁ * (τ₁ - τ₀) := by
  let n := Module.finrank ℝ E
  let F : ℝ → M → ℝ := fun σ y => terminalPotential n K p T σ y
  let D' := RealTimeInterval.openInterval 0 (T - a) τ₀ ⟨hτ₀, by linarith⟩
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2)
      (D'.regular ×ˢ univ) :=
    (terminalPotential_contMDiffOn hK hT.2 p n).mono
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hcomp : ContDiffOn ℝ ∞ (fun σ => F σ (γ σ)) (Ioo 0 (T - a)) := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hF.comp ((contMDiff_id.prodMk hγ).contMDiffOn) (fun σ hσ => ⟨hσ, mem_univ _⟩)
  have hsub : Icc τ₀ τ₁ ⊆ Ioo 0 (T - a) := fun σ hσ =>
    ⟨hτ₀.trans_le hσ.1, hσ.2.trans_lt hτ₁⟩
  let c := A / 2 * Real.sqrt τ₁
  let φ : ℝ → ℝ := fun σ => Real.sqrt σ * F σ (γ σ) - c * σ
  have hφd (σ : ℝ) (hσ : σ ∈ Ioo 0 (T - a)) :
      HasDerivAt φ (1 / (2 * Real.sqrt σ) * F σ (γ σ) +
        Real.sqrt σ * deriv (fun r => F r (γ r)) σ - c * 1) σ := by
    have hc : HasDerivAt (fun r => F r (γ r)) (deriv (fun r => F r (γ r)) σ) σ :=
      ((hcomp.contDiffAt (isOpen_Ioo.mem_nhds hσ)).differentiableAt (by simp)).hasDerivAt
    have hs := Real.hasDerivAt_sqrt hσ.1.ne'
    exact (hs.mul hc).sub ((hasDerivAt_id σ).const_mul c)
  have hanti : AntitoneOn φ (Icc τ₀ τ₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc τ₀ τ₁)
    · intro σ hσ
      exact (hφd σ (hsub hσ)).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Icc] at hσ
      exact (hφd σ (hsub (Ioo_subset_Icc_self hσ))).differentiableAt.differentiableWithinAt
    intro σ hσ
    rw [interior_Icc] at hσ
    have hσ' : σ ∈ Ioo 0 (T - a) := hsub (Ioo_subset_Icc_self hσ)
    rw [(hφd σ hσ').deriv]
    let g := S.base.metric (T - σ)
    let x := γ σ
    let v := mfderiv 𝓘(ℝ, ℝ) I γ σ 1
    have hpath := deriv_along_curve_eq_on (D := D') g hF hγ hσ'
    have hone : realTangentOne σ = (1 : TangentSpace 𝓘(ℝ, ℝ) σ) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) σ).injective
      rw [fromTangentSpace_realTangentOne]
      rfl
    rw [hone] at hpath
    have htime := (terminalPotential_hasDerivAt S hS hreg hK hT.2 hσ' p x).deriv
    have hv := terminalV_nonpos S hS hreg hg hK hE hT ⟨hσ'.1, hσ'.2.le⟩ p x
    rw [terminalV_eq_slicePerelmanV] at hv
    unfold slicePerelmanV at hv
    have hu := terminalDensity_pos hK hT.2 ⟨hσ'.1, hσ'.2.le⟩ p x
    have hbr := nonpos_of_mul_nonpos_left hv hu
    have hcs := metric_inner_self_nonneg g x (gradientFun g (F σ) x - v)
    simp only [map_sub, sub_apply] at hcs
    rw [g.symm x v (gradientFun g (F σ) x)] at hcs
    have hcs' : 0 ≤ g.inner x (gradientFun g (F σ) x) (gradientFun g (F σ) x) -
        2 * g.inner x (gradientFun g (F σ) x) v + g.inner x v v := by linarith only [hcs]
    have hr0 : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ'.1
    have hrr : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ'.1.le
    have hrc : Real.sqrt σ * A / 2 ≤ c := by
      have := Real.sqrt_le_sqrt hσ.2.le
      dsimp only [c]
      nlinarith only [this, hA]
    have hb := hbound σ (Ioo_subset_Icc_self hσ)
    rw [hpath, htime]
    exact curve_bound_algebra hσ'.1 hr0 hrr hrc hbr hcs' hb
  have hh := hanti ⟨le_rfl, hτ01⟩ ⟨hτ01, le_rfl⟩ hτ01
  dsimp only [φ, c, F, n] at hh
  nlinarith only [hh]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
