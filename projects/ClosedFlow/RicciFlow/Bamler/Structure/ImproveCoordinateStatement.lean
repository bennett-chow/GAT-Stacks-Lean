/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Improving an approximate coordinate: the statements

Bamler III, arXiv:2009.03243v2, `Lem_improve_coordinate` (Lemma 12.8) and the
claim inside its proof (Claim 12.14). The flow API is that of `Lem124Statement`:
an actual Ricci flow `S` on a closed manifold, an evolving heat kernel `K` on
`[a, b]`, and the conjugate heat kernel based at `(x, b)`. The source's time
interval `[-T, 0]` is `[b - T, b]`. Each `Ψ(δ | T, θ, Z)` is encoded by quantifier
order: the threshold `δbar` is chosen after `T`, `θ`, `Z` and the additive error
`ε`, and before the flow.

The source's closeness estimate `eq_Lem_improve_coordinate_2` contains the term
`sup_t ∫ (y' - y)² dν_t`. That term is false as stated (see
`Lem128SourceStatement`); `Lem128Statement` replaces it by the spacetime
integral `∫∫ (y' - y)² dν_t dt`, which is what the source's proof yields.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe uE uH uM

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

section Error

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The left side of `eq_Lem_improve_coordinate_1`,
`∫_s^d ∫_M (|□ y| + ||∇y|² - 1|) dν_t dt`, in nonnegative-integral form. The time
derivative is taken within the closed band `[s, d]`, so endpoint values are the
one-sided derivatives. The measure `ν_t` is the conjugate heat kernel at `(x, b)`. -/
def improveCoordinateError (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (b : ℝ) (x : M) (s d : ℝ) (y : ℝ → M → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc s d, ∫⁻ z, ENNReal.ofReal
      (|derivWithin (fun q => y q z) (Icc s d) t - sliceLaplacian g t (y t) z| +
        |normGradSqFun (g t) (y t) z - 1|)
    ∂conjugateKernelMeasure g K b x t

/-- The spacetime closeness `∫_s^d ∫_M ((y' - y)² + |∇y' - ∇y|²) dν_t dt`, in
nonnegative-integral form. -/
def improveCoordinateCloseness (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (b : ℝ) (x : M) (s d : ℝ) (y' y : ℝ → M → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc s d, ∫⁻ z, ENNReal.ofReal
      ((y' t z - y t z) ^ 2 + normGradSqFun (g t) (fun w => y' t w - y t w) z)
    ∂conjugateKernelMeasure g K b x t

end Error

/-- Bamler III, `Lem_improve_coordinate`, with the spacetime `L²` closeness.

For a Ricci flow on a closed manifold over `[b - T, b]`, `T ≥ 2`, `θ ∈ (0, 1/2)`,
and `y` smooth on `M × [b - T, b - θ]` with
`∫∫ (|□y| + ||∇y|² - 1|) dν ≤ δ`, for `Z ≥ 1` there is `y'` smooth on
`M × [b - T + 1, b - θ]` with `□ y' = 0` there, with
`∫∫ ((y' - y)² + |∇(y' - y)|²) dν ≤ C(T) e^{-Z²/(32 T)} + ε` once `δ ≤ δbar`,
spacetime oscillation at most `2 Z`, and `|∇y'| ≤ C Z`. The constant `C` depends
only on the dimension, and `C(T)` only on the dimension and `T`. -/
def Lem128Statement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ CT : ℝ, 0 ≤ CT ∧
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ Z : ℝ, 1 ≤ Z → ∀ ε : ℝ, 0 < ε →
  ∃ δbar : ℝ, 0 < δbar ∧
  ∀ (E : Type uE) (H : Type uH) (M : Type uM) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M],
  Module.finrank ℝ E = n →
  ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (a b δ : ℝ) (x : M) (y : ℝ → M → ℝ),
  IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b → Ioo a b ⊆ J.regular →
  a ≤ b - T →
  ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry y) (Icc (b - T) (b - θ) ×ˢ univ) →
  improveCoordinateError S.base.metric K b x (b - T) (b - θ) y ≤ ENNReal.ofReal δ →
  δ ≤ δbar →
  ∃ y' : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry y')
      (Icc (b - T + 1) (b - θ) ×ˢ univ) ∧
    (∀ t ∈ Icc (b - T + 1) (b - θ), ∀ z,
      HasDerivWithinAt (fun q => y' q z) (sliceLaplacian S.base.metric t (y' t) z)
        (Icc (b - T + 1) (b - θ)) t) ∧
    improveCoordinateCloseness S.base.metric K b x (b - T + 1) (b - θ) y' y ≤
      ENNReal.ofReal (CT * Real.exp (-Z ^ 2 / (32 * T)) + ε) ∧
    (∀ t ∈ Icc (b - T + 1) (b - θ), ∀ t' ∈ Icc (b - T + 1) (b - θ), ∀ z z',
      |y' t z - y' t' z'| ≤ 2 * Z) ∧
    (∀ t ∈ Icc (b - T + 1) (b - θ), ∀ z,
      Real.sqrt (normGradSqFun (S.base.metric t) (y' t) z) ≤ C * Z)

/-- Bamler III, `Lem_improve_coordinate`, literally: the closeness term is
`sup_t ∫ (y' - y)² dν_t + ∫∫ |∇y' - ∇y|² dν_t dt`.

This is false. On a static flat torus take `y = ℓ + h(t) f(x)` with `ℓ` almost
linear, `f` a bump of conjugate-heat mass `m` and `h` a time spike of height
`a` and width `w`. The error `∫∫ (|□y| + ||∇y|² - 1|)` is about `2 a m` plus
terms vanishing with `w`. With `a m = δ / 4` fixed, any `y'` of oscillation at
most `2 Z` has `∫ (y' - y)² dν_{t₀} ≳ min(m, c₀) a²` at the spike time, which is
unbounded as `m → 0`. It is recorded for comparison only; nothing uses it. -/
def Lem128SourceStatement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ CT : ℝ, 0 ≤ CT ∧
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ Z : ℝ, 1 ≤ Z → ∀ ε : ℝ, 0 < ε →
  ∃ δbar : ℝ, 0 < δbar ∧
  ∀ (E : Type uE) (H : Type uH) (M : Type uM) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M],
  Module.finrank ℝ E = n →
  ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (a b δ : ℝ) (x : M) (y : ℝ → M → ℝ),
  IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b → Ioo a b ⊆ J.regular →
  a ≤ b - T →
  ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry y) (Icc (b - T) (b - θ) ×ˢ univ) →
  improveCoordinateError S.base.metric K b x (b - T) (b - θ) y ≤ ENNReal.ofReal δ →
  δ ≤ δbar →
  ∃ y' : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry y')
      (Icc (b - T + 1) (b - θ) ×ˢ univ) ∧
    (∀ t ∈ Icc (b - T + 1) (b - θ), ∀ z,
      HasDerivWithinAt (fun q => y' q z) (sliceLaplacian S.base.metric t (y' t) z)
        (Icc (b - T + 1) (b - θ)) t) ∧
    (∀ t₀ ∈ Icc (b - T + 1) (b - θ),
      (∫⁻ z, ENNReal.ofReal ((y' t₀ z - y t₀ z) ^ 2)
          ∂conjugateKernelMeasure S.base.metric K b x t₀) +
        (∫⁻ t in Icc (b - T + 1) (b - θ), ∫⁻ z, ENNReal.ofReal
          (normGradSqFun (S.base.metric t) (fun w => y' t w - y t w) z)
          ∂conjugateKernelMeasure S.base.metric K b x t) ≤
      ENNReal.ofReal (CT * Real.exp (-Z ^ 2 / (32 * T)) + ε)) ∧
    (∀ t ∈ Icc (b - T + 1) (b - θ), ∀ t' ∈ Icc (b - T + 1) (b - θ), ∀ z z',
      |y' t z - y' t' z'| ≤ 2 * Z) ∧
    (∀ t ∈ Icc (b - T + 1) (b - θ), ∀ z,
      Real.sqrt (normGradSqFun (S.base.metric t) (y' t) z) ≤ C * Z)

/-- Bamler III, the claim in the proof of `Lem_improve_coordinate` (Claim 12.14),
in the consequence form used by the proof.

Let `u` be normalized by `∫ u dν_{b-1} = 0`, and let `φ` be a smooth truncation
at scale `Z` with `φ = id` on `[-Z/2, Z/2]`, `0 ≤ φ' ≤ 1`, `|φ''| ≤ C₂ / Z` and
`φ'' = 0` on `(-Z/2, Z/2)`. With `ỹ = φ ∘ u`:
- (a) `∫∫ |□ ỹ| ≤ (C₂ / Z) C(T) e^{-Z²/(16 T)} + Ψ`. This is the source's
  `|□ ỹ| ≤ |□ u| + C₂ Z⁻¹ |∇u|² χ_{|u| ≥ Z/2}` integrated against
  `eq_naby_eH16`;
- (b) `∫∫ ((u - ỹ)² + |∇(u - ỹ)|²) ≤ C(T) e^{-Z²/(16 T)} + Ψ`, the source's
  `eq_ynabynaby_eH16`. -/
def Claim1214Statement : Prop :=
  ∀ n : ℕ, ∀ T : ℝ, 2 ≤ T → ∀ C₂ : ℝ, 0 ≤ C₂ → ∃ CT : ℝ, 0 ≤ CT ∧
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ Z : ℝ, 1 ≤ Z → ∀ ε : ℝ, 0 < ε →
  ∃ δbar : ℝ, 0 < δbar ∧
  ∀ (E : Type uE) (H : Type uH) (M : Type uM) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M],
  Module.finrank ℝ E = n →
  ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (a b δ : ℝ) (x : M) (u : ℝ → M → ℝ) (φ : ℝ → ℝ),
  IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b → Ioo a b ⊆ J.regular →
  a ≤ b - T →
  ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc (b - T) (b - θ) ×ˢ univ) →
  improveCoordinateError S.base.metric K b x (b - T) (b - θ) u ≤ ENNReal.ofReal δ →
  δ ≤ δbar →
  (∫ z, u (b - 1) z ∂conjugateKernelMeasure S.base.metric K b x (b - 1)) = 0 →
  ContDiff ℝ ∞ φ → (∀ r, |r| ≤ Z / 2 → φ r = r) → (∀ r, deriv φ r ∈ Icc (0 : ℝ) 1) →
  (∀ r, |deriv (deriv φ) r| ≤ C₂ / Z) → (∀ r, |r| < Z / 2 → deriv (deriv φ) r = 0) →
  (∫ t in (b - T)..(b - θ), ∫ z,
      |derivWithin (fun q => φ (u q z)) (Icc (b - T) (b - θ)) t -
        sliceLaplacian S.base.metric t (fun w => φ (u t w)) z|
      ∂conjugateKernelMeasure S.base.metric K b x t) ≤
    C₂ / Z * (CT * Real.exp (-Z ^ 2 / (16 * T))) + ε ∧
  (∫ t in (b - T)..(b - θ), ∫ z,
      (u t z - φ (u t z)) ^ 2 +
        normGradSqFun (S.base.metric t) (fun w => u t w - φ (u t w)) z
      ∂conjugateKernelMeasure S.base.metric K b x t) ≤
    CT * Real.exp (-Z ^ 2 / (16 * T)) + ε

end RicciFlow.Bamler.Structure
