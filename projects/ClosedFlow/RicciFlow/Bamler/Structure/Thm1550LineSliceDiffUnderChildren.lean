/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenBoundChildren

/-! # Theorem 15.50 (v): two generic children of differentiation under the slice integral

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. `Thm1550LineSliceDiffUnderStatement` (`Thm1550LineSliceGreenBoundChildren.lean`) is
proved in `Thm1550LineSliceDiffUnderProof.lean` over the two generic children frozen here.

* `RegularSliceVolumeDensityStatement`: the Riemannian volume `dg_s` of the regular slice
  `ℛ_s`, as one measure on `𝒳_s`, finite on compact subsets of `ℛ_s`, with
  `ν_{z;s}⌊ℛ_s = K(z; ·) dg_s` for every `z` at a later time.
* `Thm1550LineKernelDerivLocalBoundStatement`: the line derivative `∂_s K(x_s; y)` is bounded
  for `s` near an interior parameter and `y` in a compact subset of `ℛ_u`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (b-i-1): the volume of the regular slice as a reference measure.** For a metric
flow over a left-open interval with compatible regular charts and a time `s`, there is a measure
`μ` on `𝒳_s` (the Riemannian volume `dg_s` of `ℛ_s`) that is finite on compact subsets of
`ℛ_s` and satisfies `ν_{z;s}⌊ℛ_s = K(z; ·) μ` for every `z ∈ 𝒳_t`, `t > s`.

*Why true.* `𝒳_s` is separable, so `ℛ_s` is covered by countably many slices `φ_s(M')` of
regular charts with `s ∈ openTimes φ` (`IsRegularPoint`). The chart volumes `dg'_s` agree on
overlaps (`Compatible`: transitions are slice isometries near `s`) and glue to `μ`, extended by
`0` off `ℛ_s`. In each chart `φ_s^* ν_{z;s} = K(z; φ_s ·) dg'_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), and `K(z; ·) = 0` off `ℛ_s`. A compact
`Kset ⊆ ℛ_s` is covered by finitely many chart pieces of compact closure, so `μ Kset < ∞`.

*Refute check.* Smooth compact flow: `μ = dg_s`, `ν_{z;s} = K dg_s`. Junk: off `ℛ_s` both sides
vanish (`K = 0` there); the measurable structure of `𝒳_s` is Borel. -/
def RegularSliceVolumeDensityStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ s : I, ∃ μ : Measure (F.Slice s),
      (∀ Kset : Set F.SpaceTime, IsCompact Kset → Kset ⊆ F.regularPart →
        (∀ x ∈ Kset, x.time = s) → μ {y | (⟨s, y⟩ : F.SpaceTime) ∈ Kset} < ⊤) ∧
      ∀ (t : I) (hst : (s : ℝ) < t) (z : F.Slice t),
        (F.kernel s t hst.le z).restrict (regularSlice F s) =
          μ.withDensity fun y => ENNReal.ofReal (F.regularPartHeatKernel ⟨t, z⟩ ⟨s, y⟩)

/-- **Child (b-i-2): local bound of the line derivative of the kernel.** Along a `y∞_l`-line
`s ↦ x_s = (t, γ s)` in `ℛ_t` with the line derivative `Elc1550KernelLineDeriv`, for
`a < u < t < min(0, T)` and a compact `Kset ⊆ ℛ_u`, the derivatives `∂_s K(x_{s'}; y)` are
bounded for `s'` near an interior parameter `s` and `y ∈ Kset`.

*Why true.* At `y = c₀(p, u)` (a regular chart through `y` with `u ∈ openTimes c₀`; its slice
lies in `ℛ_{(a,0)}`), `∂_s K(x_{s'}; y) = -⟨∇K(x_{s'}; ·), ∇y∞_l⟩_{g_u}(p)`, and `|∇y∞_l| = 1`
(`Thm1550Gram`), so `|∂_s K| ≤ |∇_y K(x_{s'}; y)|`. `K` is jointly smooth on chart products
(`contMDiffOn_regularPartHeatKernel_chartProd`, journal Theorem 9.12(f); `t < T ∈ I`), so
`|∇_y K(x; y)|` is continuous in `(x, y) ∈ ℛ_t × ℛ_u`; `γ` is continuous, and
`γ([s - ε, s + ε]) × Kset` is compact.

*Refute check.* Flat `ℝ`, `y∞ = x`, `K(x_s; y) = G(y - s)`: `|∂_s K| ≤ sup |G'|`. If `Kset = ∅`
the claim is empty. Off `(α, β)` nothing is asserted (only `s'` near `s ∈ (α, β)`). -/
def Thm1550LineKernelDerivLocalBoundStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (a : ℝ) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ), Thm1550Gram F a yinf →
    ∀ (t : I) (l : Fin k) (α β : ℝ) (γ : ℝ → F.Slice t), (∃ T ∈ I, (t : ℝ) < T) →
      (t : ℝ) < 0 → (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) →
      ContinuousOn γ (Icc α β) → Elc1550KernelLineDeriv F a yinf t l α β γ →
      ∀ (u : ℝ) (hu : u ∈ I), a < u → u < t →
      ∀ Kset : Set F.SpaceTime, IsCompact Kset → Kset ⊆ F.regularPart →
        (∀ x ∈ Kset, (x.time : ℝ) = u) → ∀ s ∈ Ioo α β, ∃ C : ℝ, ∀ᶠ s' in 𝓝 s,
          ∀ y : F.Slice ⟨u, hu⟩, (⟨⟨u, hu⟩, y⟩ : F.SpaceTime) ∈ Kset →
            |deriv (fun s'' => F.regularPartHeatKernel ⟨t, γ s''⟩ ⟨⟨u, hu⟩, y⟩) s'| ≤ C

end RicciFlow.Bamler.Structure
