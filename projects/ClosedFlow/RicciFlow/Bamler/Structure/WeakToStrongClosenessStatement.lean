/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Weak-to-strong splitting with closeness: the statements

Bamler III, arXiv:2009.03243v2, `Prop_weak_splitting_map_to_splitting_map`
(Proposition 12.1), including the closeness display `eq_yi_prime_yi_closeness`.
The flow API is that of `exists_strongSplittingMap_of_weak_ricciFlow`: an actual
Ricci flow `S` on a closed manifold, an evolving heat kernel `K` on `[a, b]`, the
conjugate heat kernel based at `(p, T)`, and weak splitting on the band
`[T - δ⁻¹ r², T - δ r²] ⊆ [a, b]`. The threshold `δbar = δ̄(ε)` is chosen after `ε`
and before the dimension, the manifold and the flow.

The source's closeness display contains `sup_t r⁻² ∫ (y'ᵢ + aᵢ - yᵢ)² dν_t`. That
term is false as stated (see `Prop121SourceClosenessStatement`).
`Prop121ClosenessStatement` replaces it by the spacetime term
`r⁻⁴ ∫∫ (y'ᵢ + aᵢ - yᵢ)² dν_t dt`, which is what the construction yields.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe uE uH uM

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

/-- Bamler III, `Prop_weak_splitting_map_to_splitting_map`, with spacetime `L²`
closeness.

For every `ε > 0` there is `δbar > 0` such that, for a Ricci flow on a closed
manifold, every weak `(k, δ, r)`-splitting map `y` at `(p, T)` with `0 < δ ≤ δbar`
admits a strong `(k, ε, r)`-splitting map `y'` at `(p, T)` and numbers `aᵢ` with,
for every `i`,
`r⁻⁴ ∫∫ (y'ᵢ + aᵢ - yᵢ)² dν_t dt + r⁻² ∫∫ |∇y'ᵢ - ∇yᵢ|² dν_t dt ≤ ε`,
both integrals over `t ∈ [T - ε⁻¹ r², T - ε r²]`. The gradient term is the squared
norm of the gradient of `y'ᵢ - yᵢ`; both maps are smooth there, so it equals
`|∇y'ᵢ - ∇yᵢ|²`. -/
def Prop121ClosenessStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δbar : ℝ, 0 < δbar ∧
  ∀ (E : Type uE) (H : Type uH) (M : Type uM) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (a b T δ r : ℝ) (k : ℕ) (p : M) (y : Fin k → ℝ → M → ℝ),
  IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b → Ioo a b ⊆ J.regular →
  a ≤ splittingStart T δ r → T ≤ b → 0 < δ → 0 < r → δ ≤ δbar →
  IsWeakSplittingMap S.base.metric K T δ r p y →
  ∃ y' : Fin k → ℝ → M → ℝ, IsStrongSplittingMap S.base.metric K T ε r p y' ∧
    ∃ c : Fin k → ℝ, ∀ i,
      ENNReal.ofReal (r⁻¹ ^ 4) *
          (∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r), ∫⁻ x,
            ENNReal.ofReal ((y' i t x + c i - y i t x) ^ 2)
            ∂conjugateKernelMeasure S.base.metric K T p t) +
        ENNReal.ofReal (r⁻¹ ^ 2) *
          (∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r), ∫⁻ x,
            ENNReal.ofReal
              (normGradSqFun (S.base.metric t) (fun w => y' i t w - y i t w) x)
            ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        ENNReal.ofReal ε

/-- Bamler III, `Prop_weak_splitting_map_to_splitting_map`, literally: the closeness
term is `sup_t r⁻² ∫ (y'ᵢ + aᵢ - yᵢ)² dν_t + r⁻² ∫∫ |∇y'ᵢ - ∇yᵢ|² dν_t dt`.

This is false for `k ≥ 1`. A weak splitting map only controls spacetime integrals.
Add to a weak `(k, δ/2, r)`-splitting map `y₀` a time spike `h(t) f(x)` in the
first coordinate: `f ∈ [0, 1]` is a bump of conjugate mass `m`, and `h` is a
smooth bump in time of height `A = δ / (4 m)` and width `w`, centered at a time
`t₀` inside the closeness window. As `w → 0` the added heat error tends to about
`2 A m = δ / 2`, and the added Gram error tends to `0`. Any strong `y'` has
`∫ y'₁² dν_{t₀}` bounded by a constant depending on `ε` and `r` only, by conjugate
Poincare and monotonicity of `∫ |∇y'₁|² dν_t` on a Ricci flow. The sup bound at
one time outside the spike bounds `|a₁|`. At `t₀` it then forces
`A ‖f‖_{L²(ν_{t₀})} ≈ δ / (4 √m)` to stay bounded, which fails as `m → 0`.
This argument is informal and is not formalized. Nothing uses this statement. -/
def Prop121SourceClosenessStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δbar : ℝ, 0 < δbar ∧
  ∀ (E : Type uE) (H : Type uH) (M : Type uM) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (a b T δ r : ℝ) (k : ℕ) (p : M) (y : Fin k → ℝ → M → ℝ),
  IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b → Ioo a b ⊆ J.regular →
  a ≤ splittingStart T δ r → T ≤ b → 0 < δ → 0 < r → δ ≤ δbar →
  IsWeakSplittingMap S.base.metric K T δ r p y →
  ∃ y' : Fin k → ℝ → M → ℝ, IsStrongSplittingMap S.base.metric K T ε r p y' ∧
    ∃ c : Fin k → ℝ, ∀ i, ∀ t₀ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
      ENNReal.ofReal (r⁻¹ ^ 2) *
          (∫⁻ x, ENNReal.ofReal ((y' i t₀ x + c i - y i t₀ x) ^ 2)
            ∂conjugateKernelMeasure S.base.metric K T p t₀) +
        ENNReal.ofReal (r⁻¹ ^ 2) *
          (∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r), ∫⁻ x,
            ENNReal.ofReal
              (normGradSqFun (S.base.metric t) (fun w => y' i t w - y i t w) x)
            ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        ENNReal.ofReal ε

end RicciFlow.Bamler.Structure
