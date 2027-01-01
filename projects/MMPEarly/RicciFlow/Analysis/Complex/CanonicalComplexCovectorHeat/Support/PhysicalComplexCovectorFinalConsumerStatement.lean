/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.PhysicalComplexCovectorFinalOriginal

/-! UNELABORATED SOURCE2 model obligations. All physical dictionaries and maps are
produced here; no desired quotient, graph or energy law is a consumer premise. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
universe uE uM
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

section SharedContext
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The same real atlas, scoped to this transparent context helper. -/
local instance consumerRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
/-- Share elaboration of the entire original conjunction prefix. The final Prop argument
is the literal consumer tail; unfolding preserves its original right-associated body. -/
def withGraphLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) (rest : Prop) : Prop :=
  FiberContract g ∧ RealizationLaws g hg A R Q F ∧
    CanonicalMinimalHodgeJOriginal.PhysicalData B ∧
    CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H ∧ GraphLaws g F B C H K P ∧ rest

/-- Literal existential graph witnesses with a dependent continuation. This shares
only binder elaboration; it supplies no mathematical premise or desired law. -/
def withGraphWitnesses (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (W : ∀ (B : CoreMaps g)
      (_C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
        CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
      (_H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
      (gI : InnerProductSpace ℂ (complexGraphDomain B)),
      letI := gI
      ∀ (_K : graphDomain B ≃L[ℝ] complexGraphDomain B)
        (_P : complexGraphDomain B →L[ℂ] PhysicalL2 g), Prop) : Prop :=
  ∃ (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B),
  ∃ gI : InnerProductSpace ℂ (complexGraphDomain B),
  letI := gI
  ∃ (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g), W B C H gI K P
/-- Literal quotient witnesses with a dependent continuation. Only repeated instance
elaboration is shared; all produced dictionaries and maps remain existential outputs. -/
def withRealizationWitnesses (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (W : ∀ (_hg : CanonicalCovectorJOriginal.IsKahler g)
      (qN : NormedAddCommGroup (PhysicalL2 g)),
      letI := qN
      ∀ (qI : InnerProductSpace ℂ (PhysicalL2 g)),
      letI := qI
      ∀ (_A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
        (_R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
        (_Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
        (_F : PhysicalMap g), Prop) : Prop :=
  ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g), W hg qN qI A R Q F
/-- Share graph witnesses with their original conjunction as a continuation function. -/
def withGraphModel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)
    (W : ∀ (B : CoreMaps g)
      (_C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
        CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
      (gI : InnerProductSpace ℂ (complexGraphDomain B)),
      letI := gI
      ∀ (_K : graphDomain B ≃L[ℝ] complexGraphDomain B)
        (_P : complexGraphDomain B →L[ℂ] PhysicalL2 g) (_L : Prop → Prop), Prop) : Prop :=
  withGraphWitnesses g fun B C H gI =>
    letI := gI
    fun K P => W B C gI K P (withGraphLaws g hg A R Q F B C H K P)
end SharedContext

/-- Literal FlatCompactConsumer tail, shared to preserve default elaboration limits. -/
def FlatCompactConsumerTail (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ))
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)))
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (F : PhysicalMap g)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (b : ComplexCore (E := ℂ) (M := ℂ)) (q : RawL2 g) : Prop :=
  (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM) ∧
    closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    deltaOne g α.val 0 = -1 ∧ 0 < coreEnergy g α.val α.val ∧
    b.val = (α, -(C α)) ∧ (∀ x, q.section x = complexCoreSection b x) ∧
    K (coreInclusion B α) = complexCoreInclusion B b ∧
    P (K (coreInclusion B α)) = F (oneL2 B α) ∧
    F (oneL2 B α) = rawClass g q ∧
    q.section (1 / 4 : ℂ) (1 : ℂ) = (1 / 4 : ℂ) ∧
    q.section (1 / 4 : ℂ) Complex.I = Complex.I / 4 ∧
    (∀ z, (complexPair g z (q.section z) (q.section z)).re =
      2 * covectorPair g z (asCovector α.val z) (asCovector α.val z)) ∧
    ‖rawClass g q‖ ^ 2 = 2 * ‖oneL2 B α‖ ^ 2 ∧ 0 < ‖rawClass g q‖ ^ 2 ∧
    (complexGraphEnergy B (K (coreInclusion B α)) (K (coreInclusion B α))).re =
      2 * coreEnergy g α.val α.val ∧
    0 < (complexGraphEnergy B (K (coreInclusion B α)) (K (coreInclusion B α))).re

/-- Literal CurvedProductConsumer tail, shared to preserve default elaboration limits. -/
def CurvedProductConsumerTail (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ × ℂ)) (ℂ × ℂ))
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := (ℂ × ℂ)) (M := (ℂ × ℂ)) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := (ℂ × ℂ)) (M := (ℂ × ℂ)))
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (F : PhysicalMap g)
    (a : (ℂ × ℂ) →L[ℝ] ℝ)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ × ℂ) (M := ℂ × ℂ))
    (b : ComplexCore (E := ℂ × ℂ) (M := ℂ × ℂ)) (q : RawL2 g) : Prop :=
  (∀ z : ℂ × ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z =
      (1 + z.1.re) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) ∧
    closure {z : ℂ × ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 ∧
    CanonicalCovectorJOriginal.pair g (0 : ℂ × ℂ) a a = 5 / 4 ∧
    CanonicalCovectorJOriginal.ricciPair g (0 : ℂ × ℂ) a a = 1 / 4 ∧
    ¬ (∃ c : ℝ, ∀ v : ℂ × ℂ, ricciSharp g (0 : ℂ × ℂ) v = c • v) ∧
    deltaOne g α.val 0 = -(1 / 4 : ℝ) ∧ 0 < coreEnergy g α.val α.val ∧
    b.val = (α, -(C α)) ∧ (∀ x, q.section x = complexCoreSection b x) ∧
    K (coreInclusion B α) = complexCoreInclusion B b ∧
    P (K (coreInclusion B α)) = F (oneL2 B α) ∧ F (oneL2 B α) = rawClass g q ∧
    (complexPair g 0 (q.section 0) (q.section 0)).re = 5 / 2 ∧
    (complexGraphEnergy B (K (coreInclusion B α)) (K (coreInclusion B α))).re =
      2 * coreEnergy g α.val α.val ∧
    0 < (complexGraphEnergy B (K (coreInclusion B α)) (K (coreInclusion B α))).re

/-- Literal DCCompactScalarConsumer tail, shared to preserve default elaboration limits. -/
def DCCompactScalarConsumerTail (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ))
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)))
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
    (α β : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) (q q' : RawL2 g) : Prop :=
  tsupport f ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → f z = ‖z‖ ^ 2 / 2) ∧
    α.val = DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f) ∧
    β.val = ComplexManifold.canonicalDC f ∧ C α = (-2 : ℝ) • β ∧
    (∀ x, q.section x = liftReal x (asCovector α.val x)) ∧
    (∀ x, q'.section x = liftReal x (asCovector β.val x)) ∧
    (∀ x, q'.section x = (-(Complex.I / 2)) • q.section x) ∧
    P (K (coreInclusion B α)) = rawClass g q ∧
    P (K (coreInclusion B β)) = rawClass g q' ∧
    rawClass g q' = (-(Complex.I / 2)) • rawClass g q ∧
    K (coreInclusion B β) = (-(Complex.I / 2)) • K (coreInclusion B α) ∧
    q'.section (1 / 4 : ℂ) Complex.I = (1 / 8 : ℂ) ∧
    q'.section (1 / 4 : ℂ) (1 : ℂ) = -(Complex.I / 8) ∧
    0 < coreEnergy g α.val α.val ∧
    0 < (complexGraphEnergy B (K (coreInclusion B α)) (K (coreInclusion B α))).re ∧
    complexGraphEnergy B (K (coreInclusion B β)) (K (coreInclusion B β)) =
      (1 / 4 : ℂ) * complexGraphEnergy B (K (coreInclusion B α)) (K (coreInclusion B α))

/-- The compact nonconstant plane model has literal complex values and strictly
positive physical mass and Hodge energy in the SAME produced quotient and graph. -/
def FlatCompactConsumerAt (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ)) : Prop :=
  ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g),
  ∃ (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B),
  ∃ gI : InnerProductSpace ℂ (complexGraphDomain B),
  letI := gI
  ∃ (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g),
  ∃ (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (b : ComplexCore (E := ℂ) (M := ℂ)) (q : RawL2 g),
    withGraphLaws g hg A R Q F B C H K P <|
      FlatCompactConsumerTail g B C K P F α b q

/-- Specialize the entire literal model family to its actual physical metric. -/
def FlatCompactConsumer : Prop :=
  FlatCompactConsumerAt (euclideanMetric (E := ℂ))

/-- Literal curved core witnesses; the conjunction callback stays inside their scope. -/
def CurvedProductConsumerCoreData (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ × ℂ) (M := ℂ × ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ × ℂ) (M := ℂ × ℂ))
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) (F : PhysicalMap g)
    (L : Prop → Prop) : Prop :=
  let a : (ℂ × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  ∃ (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ × ℂ) (M := ℂ × ℂ))
    (b : ComplexCore (E := ℂ × ℂ) (M := ℂ × ℂ)) (q : RawL2 g),
    L (CurvedProductConsumerTail g B C K P F a α b q)

/-- The entire curved graph continuation at the SAME metric and realization. -/
def CurvedProductConsumerData (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g) : Prop :=
  withGraphModel g hg A R Q F fun B C gI =>
    letI := gI
    fun K P L => CurvedProductConsumerCoreData g B C K P F L

/-- Round times flat retains unequal Ricci eigenvalues and positive delta energy;
the actual complex point mass at zero is 5/2, not a normalized real mass. -/
def CurvedProductConsumerAt (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) : Prop :=
  withRealizationWitnesses g fun hg qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun A R Q F => CurvedProductConsumerData g hg A R Q F

/-- Specialize the entire literal model family to its actual physical metric. -/
def CurvedProductConsumer : Prop :=
  CurvedProductConsumerAt (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ)))

/-- A discontinuous indicator covector has finite positive physical mass.
This exercises actual nonsmooth nonzero representatives, not only a null-set spike. -/
def NonsmoothFiniteMassConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g),
  ∃ q : RawL2 g,
    FiberContract g ∧ RealizationLaws g hg A R Q F ∧
    (∀ z : ℂ, q.section z =
      if ‖z‖ ≤ (1 : ℝ) then liftReal z Complex.reCLM else 0) ∧
    ¬ Continuous (fun z : ℂ => q.section z (1 : ℂ)) ∧
    (∀ z : ℂ, (complexPair g z (q.section z) (q.section z)).re =
      if ‖z‖ ≤ (1 : ℝ) then 2 else 0) ∧
    0 < (∫ z, (complexPair g z (q.section z) (q.section z)).re
      ∂CanonicalCovectorJOriginal.volume g) ∧
    ‖rawClass g q‖ ^ 2 = (∫ z, (complexPair g z (q.section z) (q.section z)).re
      ∂CanonicalCovectorJOriginal.volume g) ∧
    0 < ‖rawClass g q‖ ^ 2 ∧ rawClass g q ≠ 0 ∧
    ∃ u : CovectorL2 g, F u = rawClass g q ∧ u ≠ 0

/-- Actual compact df and dC f retain -i/2 after the SAME complex realization.
The noncompact function |z|²/2 is used only on the interior of a compact scalar. -/
def DCCompactScalarConsumerAt (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ)) : Prop :=
  ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g),
  ∃ (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B),
  ∃ gI : InnerProductSpace ℂ (complexGraphDomain B),
  letI := gI
  ∃ (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g),
  ∃ (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
    (α β : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) (q q' : RawL2 g),
    withGraphLaws g hg A R Q F B C H K P <|
      DCCompactScalarConsumerTail g B C K P f α β q q'

/-- Specialize the entire literal model family to its actual physical metric. -/
def DCCompactScalarConsumer : Prop :=
  DCCompactScalarConsumerAt (euclideanMetric (E := ℂ))

/-- Inhabited complex rank zero produces the actual zero quotient and graph. -/
def ZeroDimensionConsumer : Prop :=
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  Nonempty E ∧ ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
    NativeContract g hg ∧ Subsingleton (PhysicalL2 g) ∧
    ∀ B : CoreMaps g, CanonicalMinimalHodgeJOriginal.PhysicalData B →
      ∀ w : complexGraphDomain B, w = 0

/-- Empty uses the original positive-dimensional model and original topology. -/
def EmptyConsumer : Prop :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  IsEmpty Empty ∧ ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty)
    (hg : CanonicalCovectorJOriginal.IsKahler g),
    NativeContract g hg ∧ Subsingleton (PhysicalL2 g) ∧
    ∀ B : CoreMaps g, CanonicalMinimalHodgeJOriginal.PhysicalData B →
      ∀ w : complexGraphDomain B, w = 0

/-- Every genuine and degenerate model is part of the proof obligation. -/
def ConsumerContract : Prop :=
  FlatCompactConsumer ∧ CurvedProductConsumer ∧ NonsmoothFiniteMassConsumer ∧
    DCCompactScalarConsumer ∧ ZeroDimensionConsumer ∧ EmptyConsumer

/-- Entire original geometry, quotient, graph and six-model family. -/
def FullContract : Prop := GeometricFamily.{uE,uM} ∧ ConsumerContract
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
