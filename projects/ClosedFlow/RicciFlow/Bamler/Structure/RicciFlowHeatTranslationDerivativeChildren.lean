/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectChildren

/-! # The integrated translation derivative: three generic children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.60, TeX lines
5487–5496. The frozen child `HeatTranslationDerivativeStatement`
(`RicciFlowHeatTranslationDefectChildren.lean`) is the fundamental theorem of calculus for
`Q(σ) = ∫ e P_{σ, σ + τ} f dg_{σ + τ}` (`rfhtdPair`). It is closed in
`RicciFlowHeatTranslationDerivativeProof.lean` over the three generic heat-kernel children
frozen here (no Ricci flow anywhere):

* `HeatTranslationPairHasDerivStatement`: at interior `σ` (`a < σ`, `σ + τ < T`),
  `Q' (σ) = ∫ e W_σ(σ + τ) dg + ∫ e V u_σ(σ + τ) dg` (`rfhtdLaplacianPair + rfhtdVolumePair`).
* `HeatTranslationPairStartContinuityStatement`: `Q` is right-continuous at the initial
  time `σ = a`.
* `HeatTranslationPairDerivContinuityStatement`: `σ ↦ Q'(σ)` (the formula above) is continuous
  on every `[s, s'] ⊆ [a, T - τ)`, including the initial time.
-/

set_option autoImplicit false
open Set
open DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (generic heat kernel): the derivative of `Q` at interior times.** For an evolving
heat kernel `K` on `[a, T]` of a locally smooth family `g`, continuous `e`, smooth `f`, `τ > 0`
and `a < σ`, `σ + τ < T`: `Q'(σ) = ∫ e W_σ(σ + τ) dg_{σ + τ} + ∫ e V u_σ(σ + τ) dg_{σ + τ}`.

*Why true / route.* Put `t₀ = σ + τ ∈ (a, T)` and write `dg_t = ρ_t dg_{t₀}` with the smooth
density `ρ` (`riemannianVolumeDensity`, `∂_t ρ_t |_{t₀} = V`). Pointwise in `x`,
`A(σ', x) = P_{σ', σ' + τ} f(x)` has `σ'`-derivative `W_{σ'}(σ' + τ)(x)` by the two-variable
chain rule: the start slot `∂_q P_{q, t} f = -P_{q, t}(Δ_q f)` (`kernelEvolution_moving_hasDerivAt`
with a constant family), continuous in `(q, t)` near the diagonal, and the end slot
`∂_t P_{q, t} f = Δ_t P_{q, t} f` (`solvesContinuousData`). `A` is uniformly Lipschitz in `σ'`
near `σ` (both partials bounded on a compact set), so `hasDerivAt_integral_of_dominated_loc_of_lip`
differentiates `∫ e ρ_{σ' + τ} A(σ') dg_{t₀}` (`e` is only continuous, but bounded).

*Refute note.* Vacuity: none (`e = 0`). Junk: `σ + τ ≠ σ`, so every `kernelEvolution` is the
kernel integral; `a < σ` keeps the start slot interior; `volumeRateWithin` is the genuine
`½ tr ∂_t g` at the interior time `σ + τ`. Check: `f ≡ 1` gives `Q(σ) = ∫ e dg_{σ + τ}` and
`Q' = ∫ e V dg`, while `W = 0`. Verdict: true. -/
def HeatTranslationPairHasDerivStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a T : ℝ),
    MetricFamilyLocallySmoothOn g a T → IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (τ σ : ℝ), Continuous e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    0 < τ → a < σ → σ + τ < T →
    HasDerivAt (rfhtdPair g K e f τ)
      (rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ) σ

variable (E) in
/-- **Child (generic heat kernel): right-continuity of `Q` at the initial time.** For `τ > 0`
and `a + τ < T`, `σ ↦ ∫ e P_{σ, σ + τ} f dg_{σ + τ}` is continuous within `[a, ∞)` at `a`.

*Why true / route.* `P_{σ, σ + τ} f(x) = ∫ K(x, σ + τ; y, σ) f(y) dg_σ(y)`; the kernel is
continuous on the closed-start domain (`KernelSmoothOn.continuousOn`, `σ = a` allowed), and
`dg_σ = ρ_σ dg_a` with `ρ` continuous on `[a, T] × M` (local smooth extension of `g` at `a`).
Dominated convergence on the compact `M` (all integrands bounded) gives continuity of
`(σ, x) ↦ P_{σ, σ + τ} f(x)` within `[a, a + δ] × M`, and then of the outer integral.

*Refute note.* Vacuity: none. Junk: only values `σ ≥ a` are used; `σ + τ ≤ a + τ + δ < T` is
interior. Check: `f ≡ 1`, `Q(σ) = ∫ e dg_{σ + τ}`, continuous. Verdict: true. -/
def HeatTranslationPairStartContinuityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a T : ℝ),
    MetricFamilyLocallySmoothOn g a T → IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (τ : ℝ), Continuous e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    0 < τ → a + τ < T →
    ContinuousWithinAt (rfhtdPair g K e f τ) (Ici a) a

variable (E) in
/-- **Child (generic heat kernel): continuity of the derivative formula.** For `τ > 0`,
`a ≤ s`, `s' + τ < T`, the map
`σ ↦ ∫ e W_σ(σ + τ) dg_{σ + τ} + ∫ e V u_σ(σ + τ) dg_{σ + τ}` is continuous on `[s, s']`.

*Why true / route.* On the compact diagonal band `{(σ, σ + τ) : σ ∈ [s, s']}` of the kernel
domain, `K` and its `x`-derivatives up to order two are jointly continuous (`KernelSmoothOn`,
closed start allowed), so `Δ_{σ + τ} P_{σ, σ + τ} f(x) = ∫ Δ_x K f dg_σ` and
`P_{σ, σ + τ}(Δ_σ f)(x)` are jointly continuous in `(σ, x)`, as are `V` at interior times and
the densities `ρ_{σ + τ}`; dominated convergence on the compact `M` finishes.

*Refute note.* Vacuity: none (`s > s'` makes the set empty, harmless). Junk: none; the initial
time `σ = a` uses `Δ_a f`, a genuine smooth function. Check: `f ≡ 1` gives `σ ↦ ∫ e V dg_{σ + τ}`,
continuous. Verdict: true. -/
def HeatTranslationPairDerivContinuityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a T : ℝ),
    MetricFamilyLocallySmoothOn g a T → IsEvolvingHeatKernel g a T K →
    ∀ (e f : M → ℝ) (τ : ℝ), Continuous e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → 0 < τ →
    ∀ s s' : ℝ, a ≤ s → s' + τ < T →
    ContinuousOn
      (fun σ => rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ) (Icc s s')

end RicciFlow.Bamler.Structure
