/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.TimeDependentFlowSmooth
import RicciFlow.Analysis.ODE.FlowSmoothDependenceFD

/-! # Jointly smooth local flows on finite-dimensional manifolds, unconditionally

On a manifold modelled on a finite-dimensional space `E`, the two local-flow theorems of
`TimeDependentFlowSmooth.lean` hold without the smooth-dependence child: their cores
`exists_smooth_localFlow_of_flowAt` and `exists_smooth_timeDependent_localFlow_of_flowAt` use
smooth dependence only in `E` and in `ℝ × E`, where `flowSmoothDependenceFD` supplies it.

* `exists_smooth_localFlow_fd`: the conclusion of `exists_smooth_localFlow`, without `hflow`.
* `exists_smooth_timeDependent_localFlow_fd`: the conclusion of
  `exists_smooth_timeDependent_localFlow`, without `hflow`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

universe uE

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Jointly smooth local flow of a smooth vector field (finite dimension).** A vector field
`X` that is `C^∞` on an open `U ∋ p` of a manifold modelled on a finite-dimensional space has
an open `W ∋ p`, `ε > 0` and `Φ : M → ℝ → M` with `Φ(q, 0) = q`, `t ↦ Φ(q, t)` an integral
curve of `X` inside `U` for `|t| < ε`, and `Φ` jointly `C^∞` on `W × (-ε, ε)`. -/
theorem exists_smooth_localFlow_fd
    {X : (x : M) → TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hX : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U)
    {p : M} (hp : p ∈ U) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ε > (0 : ℝ), ∃ Φ : M → ℝ → M,
      (∀ q ∈ W, Φ q 0 = q) ∧
      (∀ q ∈ W, ∀ t ∈ Ioo (-ε) ε, Φ q t ∈ U ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ q) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ q t)))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 z.2) (W ×ˢ Ioo (-ε) ε) :=
  exists_smooth_localFlow_of_flowAt
    (fun f U hU hf x₀ hx₀ => RicciFlow.Analysis.ODE.flowSmoothDependenceFD E f U hU hf x₀ hx₀)
    hU hX hp

/-- **Jointly smooth local flow of a time-dependent field (finite dimension).** Let
`(s, x) ↦ V s x` be jointly `C^∞` on an open `O ⊆ ℝ × M`, `M` modelled on a finite-dimensional
space, and `z₀ ∈ O`. There are an open `W ∋ z₀`, `ε > 0` and `Φ` such that for every initial
datum `z = (σ, q) ∈ W` the curve `t ↦ Φ z t` starts at `q`, solves
`∂ₜ Φ z t = V (σ + t) (Φ z t)` with `(σ + t, Φ z t) ∈ O` for `|t| < ε`, and `(z, t) ↦ Φ z t`
is jointly `C^∞` on `W × (-ε, ε)`. -/
theorem exists_smooth_timeDependent_localFlow_fd
    {V : ℝ → (x : M) → TangentSpace I x} {O : Set (ℝ × M)} (hO : IsOpen O)
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) O)
    {z₀ : ℝ × M} (hz₀ : z₀ ∈ O) :
    ∃ W : Set (ℝ × M), IsOpen W ∧ z₀ ∈ W ∧ ∃ ε > (0 : ℝ), ∃ Φ : ℝ × M → ℝ → M,
      (∀ z ∈ W, Φ z 0 = z.2) ∧
      (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ O ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ z) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (z.1 + t) (Φ z t)))) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun w : (ℝ × M) × ℝ => Φ w.1 w.2) (W ×ˢ Ioo (-ε) ε) :=
  exists_smooth_timeDependent_localFlow_of_flowAt
    (fun f U hU hf x₀ hx₀ =>
      RicciFlow.Analysis.ODE.flowSmoothDependenceFD (ℝ × E) f U hU hf x₀ hx₀)
    hO hV hz₀

end RicciFlow.Analysis.Manifold
