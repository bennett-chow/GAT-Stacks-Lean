/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorStatement
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Analysis.Integral.PlanarTranslationArea

/-! # Children of the attained-area theorem from kernel mass

Bamler III (arXiv:2009.03243v2), Proposition 17.3; good-fiber note,
paragraphs "Set `S = G₁₁ + G₂₂`, `w = det G / (1 + S)²`" through the area
bound. At a time `t` put `G` for the spatial Gram matrix of `(y₀, y₁)`,
`w = det G / (1 + S)²`, and `μ_t = y_#(w ν_t)`.

Definitions and statement-only children:

* `ClosedRowGramGoodTimesStatement`: Markov for the spacetime Gram error;
  on late rows most times have a measurable exceptional Gram set of small
  conjugate mass.
* `ClosedRowDerivativeLoadGoodTimesStatement`: Markov for the Hessian energy
  and the potential-gradient moment; on late rows most times have
  `∫ (1 + Σ |∇² y_a| + |∇ f|) dν_t` bounded by a row-independent constant.
* `ClosedRowWeightedPushforwardDerivativeStatement`: integration by parts
  against the fields `X_j = (1 + S)⁻² Σ_a (adj G)_{ja} ∇ y_a`; the first
  distributional derivatives of `μ_t` on unit tests are bounded by a universal
  multiple of the same load.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Integral
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M :=
  borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

section Definitions
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The conjugate kernel measure of row `X` at time `t`, based at the pole at time `0`. -/
def closedRowConjugate (X : ClosedUnitRicciSource.{u} E) (t : ℝ) : Measure X.data.M :=
  conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t

/-- The spatial gradient Gram entry `⟨∇ y_a, ∇ y_b⟩` at time `t`. -/
def closedRowGram (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (a b : Fin 2) (x : X.data.M) : ℝ :=
  (X.data.S.base.metric t).inner x (gradientFun (X.data.S.base.metric t) (y a t) x)
    (gradientFun (X.data.S.base.metric t) (y b t) x)

/-- The Gram weight `det G / (1 + G₀₀ + G₁₁)²`. -/
def closedRowGramWeight (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  (closedRowGram X y t 0 0 x * closedRowGram X y t 1 1 x -
      closedRowGram X y t 0 1 x * closedRowGram X y t 1 0 x) /
    (1 + closedRowGram X y t 0 0 x + closedRowGram X y t 1 1 x) ^ 2

/-- The Gram-weighted pushforward `μ_t = y_#(w ν_t)` on the parameter plane. -/
def closedRowWeightedPushforward (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) : Measure (ℝ × ℝ) :=
  ((closedRowConjugate X t).withDensity
    fun x => ENNReal.ofReal (closedRowGramWeight X y t x)).map fun x => (y 0 t x, y 1 t x)

/-- The pointwise derivative load `1 + Σ_a |∇² y_a| + |∇ f|` at time `t`,
with `f` the kernel potential of the pole. -/
def closedRowDerivativeLoad (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) : ℝ≥0∞ :=
  1 + ∑ a : Fin 2, ENNReal.ofReal (Real.sqrt (normSq0S (X.data.S.base.metric t) x 2
      (hessTensorAt (X.data.S.base.metric t) (y a t) x))) +
    ENNReal.ofReal (Real.sqrt (normGradSqFun (X.data.S.base.metric t)
      (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x))

end Definitions

/-- Markov for the spacetime Gram error: on late rows, outside a set of times
of measure at most `η`, the Gram matrix is within `1/4` of the identity in every
entry off a measurable set of conjugate mass at most `η`. -/
def ClosedRowGramGoodTimesStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  (∀ i, (X i).time = 0) → (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) →
  (∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1) →
  (∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular) →
  (∀ i, -A ≤ (X i).entropy) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    0 (δ i) 1 (X i).data.basepoint (y i)) →
  (∀ i, (X i).almostStatic (δ i)) →
  ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∃ G ⊆ Ioo (-2 : ℝ) (-1),
    volume (Ioo (-2 : ℝ) (-1) \ G) ≤ ENNReal.ofReal η ∧
    ∀ t ∈ G, ∃ N : Set (X i).data.M, MeasurableSet N ∧
      closedRowConjugate (X i) t N ≤ ENNReal.ofReal η ∧
      ∀ x ∉ N, ∀ a b : Fin 2,
        |closedRowGram (X i) (y i) t a b x - (if a = b then 1 else 0)| ≤ 1 / 4

/-- Markov for the Hessian energy and the potential-gradient moment: on late
rows, outside a set of times of measure at most `1/8`, the derivative load has
conjugate integral at most a row-independent constant. -/
def ClosedRowDerivativeLoadGoodTimesStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 → ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  (∀ i, (X i).time = 0) → (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) →
  (∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1) →
  (∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular) →
  (∀ i, -A ≤ (X i).entropy) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    0 (δ i) 1 (X i).data.basepoint (y i)) →
  (∀ i, (X i).almostStatic (δ i)) →
  ∃ C : ℝ≥0, ∀ᶠ i in atTop, ∃ G ⊆ Ioo (-2 : ℝ) (-1),
    volume (Ioo (-2 : ℝ) (-1) \ G) ≤ ENNReal.ofReal (1 / 8) ∧
    ∀ t ∈ G, ∫⁻ x, closedRowDerivativeLoad (X i) (y i) t x ∂closedRowConjugate (X i) t ≤ C

/-- Integration by parts against `X_j = (1 + S)⁻² Σ_a (adj G)_{ja} ∇ y_a`,
which satisfies `dy_b(X_j) = w δ_{jb}`, `|X_j| ≤ 2` and `|div X_j| ≤ C Σ_a |∇² y_a|`:
on one row with `δ ≤ 1/4`, at every time of `[-2,-1]`, the coordinate derivatives
of `μ_t` on unit tests are bounded by a universal multiple of the conjugate
integral of the derivative load. -/
def ClosedRowWeightedPushforwardDerivativeStatement : Prop :=
  ∃ C : ℝ≥0, ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
  X.time = 0 → 0 < δ → δ ≤ 1 / 4 → X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ ψ : ℝ × ℝ → ℝ, IsPlanarUnitTest ψ →
  ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)),
    ENNReal.ofReal |∫ z, fderiv ℝ ψ z v ∂closedRowWeightedPushforward X y t| ≤
      C * ∫⁻ x, closedRowDerivativeLoad X y t x ∂closedRowConjugate X t

end RicciFlow.Bamler.Structure
