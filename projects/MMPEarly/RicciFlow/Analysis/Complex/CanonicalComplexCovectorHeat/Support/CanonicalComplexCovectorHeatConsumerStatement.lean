/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatOriginalStatement

/-! UNELABORATED whole consumer family, on the same physical quotient and heat witnesses.
The pending quotient consumer theorem and accepted Air existence provider are explicitly
labelled dependencies of FullContract; no consumer is claimed compiled or proved here. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
universe uE uM
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- A genuine nonzero orbit changes at every sufficiently small strictly positive time. -/
def NonstationaryNearZero {X : Type*} [Zero X] (S : ℝ → X → X) (x : X) : Prop :=
  x ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → S t x ≠ 0 ∧ S t x ≠ x

section HeatTails
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The original complex atlas supplies the same real smooth structure in these tails. -/
local instance realTailManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
  (F : PhysicalMap g) (B : CoreMaps g)
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  [InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g)

/-- Transparent literal inner heat clause; the surrounding geometric witnesses are unchanged. -/
def nonstationaryHeatTail (q : RawL2 g) : Prop :=
  withHeatWitnesses g hg F B H K P fun Ac Sc _Uc =>
    NonstationaryNearZero (fun t x => Sc t x) (rawClass g q) ∧
    ∃ h, (rawClass g q, h) ∈ Ac.graph ∧ h ≠ 0

/-- Exact identity with the original full inner predicate. -/
theorem nonstationaryHeatTail_body (q : RawL2 g) :
    nonstationaryHeatTail g hg F B H K P q =
  (withHeatWitnesses g hg F B H K P fun Ac Sc _Uc =>
    NonstationaryNearZero (fun t x => Sc t x) (rawClass g q) ∧
    ∃ h, (rawClass g q, h) ∈ Ac.graph ∧ h ≠ 0) := rfl

/-- Transparent literal inner heat clause; the surrounding geometric witnesses are unchanged. -/
def smoothingHeatTail (q : RawL2 g) : Prop :=
  withHeatWitnesses g hg F B H K P fun _Ac Sc Uc =>
    (∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 ≤ t → t < ε → Sc t (rawClass g q) ≠ 0) ∧
    (∀ t, 0 < t → P (Uc t (rawClass g q)) = Sc t (rawClass g q)) ∧
    ContinuousOn (fun t : ℝ => Uc t (rawClass g q)) (Ioi 0)

/-- Exact identity with the original full inner predicate. -/
theorem smoothingHeatTail_body (q : RawL2 g) :
    smoothingHeatTail g hg F B H K P q =
  (withHeatWitnesses g hg F B H K P fun _Ac Sc Uc =>
    (∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 ≤ t → t < ε → Sc t (rawClass g q) ≠ 0) ∧
    (∀ t, 0 < t → P (Uc t (rawClass g q)) = Sc t (rawClass g q)) ∧
    ContinuousOn (fun t : ℝ => Uc t (rawClass g q)) (Ioi 0)) := rfl

/-- Transparent literal inner heat clause; the surrounding geometric witnesses are unchanged. -/
def dcHeatTail (q q' : RawL2 g) : Prop :=
  withHeatWitnesses g hg F B H K P fun _Ac Sc Uc =>
    NonstationaryNearZero (fun t x => Sc t x) (rawClass g q) ∧
    (∀ t, 0 ≤ t → Sc t (rawClass g q') =
      (-(Complex.I / 2)) • Sc t (rawClass g q)) ∧
    (∀ t, 0 < t → Uc t (rawClass g q') =
      (-(Complex.I / 2)) • Uc t (rawClass g q)) ∧
    ∀ t, 0 < t →
      complexGraphEnergy B (Uc t (rawClass g q')) (Uc t (rawClass g q')) =
        (1 / 4 : ℂ) * complexGraphEnergy B
          (Uc t (rawClass g q)) (Uc t (rawClass g q))

/-- Exact identity with the original full inner predicate. -/
theorem dcHeatTail_body (q q' : RawL2 g) :
    dcHeatTail g hg F B H K P q q' =
  (withHeatWitnesses g hg F B H K P fun _Ac Sc Uc =>
    NonstationaryNearZero (fun t x => Sc t x) (rawClass g q) ∧
    (∀ t, 0 ≤ t → Sc t (rawClass g q') =
      (-(Complex.I / 2)) • Sc t (rawClass g q)) ∧
    (∀ t, 0 < t → Uc t (rawClass g q') =
      (-(Complex.I / 2)) • Uc t (rawClass g q)) ∧
    ∀ t, 0 < t →
      complexGraphEnergy B (Uc t (rawClass g q')) (Uc t (rawClass g q')) =
        (1 / 4 : ℂ) * complexGraphEnergy B
          (Uc t (rawClass g q)) (Uc t (rawClass g q))) := rfl

/-- Transparent literal inner heat clause; the surrounding geometric witnesses are unchanged. -/
def zeroHeatTail : Prop :=
  withHeatWitnesses g hg F B H K P fun Ac Sc Uc =>
    (∀ x : QL2 g, x = 0) ∧ (∀ u : complexGraphDomain B, u = 0) ∧
    (∀ x h, (x, h) ∈ Ac.graph ↔ x = 0 ∧ h = 0) ∧
    (∀ t x, Sc t x = 0) ∧ ∀ t x, Uc t x = 0

/-- Exact identity with the original full inner predicate. -/
theorem zeroHeatTail_body :
    zeroHeatTail g hg F B H K P =
  (withHeatWitnesses g hg F B H K P fun Ac Sc Uc =>
    (∀ x : QL2 g, x = 0) ∧ (∀ u : complexGraphDomain B, u = 0) ∧
    (∀ x h, (x, h) ∈ Ac.graph ↔ x = 0 ∧ h = 0) ∧
    (∀ t x, Sc t x = 0) ∧ ∀ t x, Uc t x = 0) := rfl

end HeatTails

/-- FlatCompactHeatConsumer retains its actual metric, witnesses and laws. -/
def FlatCompactHeatConsumerCore (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  ∃ (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (b : ComplexCore (E := ℂ) (M := ℂ)) (q : RawL2 g),
    FlatCompactConsumerTail g B C K P F α b q ∧
    nonstationaryHeatTail g hg F B H K P q

/-- Complete literal graph continuation at the same produced dictionaries. -/
def FlatCompactHeatConsumerData (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Ar : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (Rr : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g) : Prop :=
  withGraphWitnesses g fun B C H gI =>
    letI := gI
    fun K P => withGraphLaws g hg Ar Rr Q F B C H K P <|
      FlatCompactHeatConsumerCore g hg F B C H K P

/-- Complete original realization continuation at the same metric. -/
def FlatCompactHeatConsumerFor
    (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ)) : Prop :=
  withRealizationWitnesses g fun hg qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun Ar Rr Q F => FlatCompactHeatConsumerData g hg Ar Rr Q F

/-- The original concrete metric, applied to the unchanged full model predicate. -/
def FlatCompactHeatConsumer : Prop :=
  FlatCompactHeatConsumerFor (euclideanMetric (E := ℂ))

/-- CurvedProductHeatConsumer retains its actual metric, witnesses and laws. -/
def CurvedProductHeatConsumerCore (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ × ℂ)) (ℂ × ℂ))
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := (ℂ × ℂ)) (M := (ℂ × ℂ)) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := (ℂ × ℂ)) (M := (ℂ × ℂ)))
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) (heat : RawL2 g → Prop) : Prop :=
  let a : (ℂ × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  ∃ (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ × ℂ) (M := ℂ × ℂ))
    (b : ComplexCore (E := ℂ × ℂ) (M := ℂ × ℂ)) (q : RawL2 g),
    CurvedProductConsumerTail g B C K P F a α b q ∧
    heat q

/-- Complete literal graph continuation at the same produced dictionaries. -/
def CurvedProductHeatConsumerData (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ × ℂ)) (ℂ × ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Ar : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (Rr : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g) : Prop :=
  withGraphWitnesses g fun B C H gI =>
    letI := gI
    fun K P => withGraphLaws g hg Ar Rr Q F B C H K P <|
      CurvedProductHeatConsumerCore g F B C K P (nonstationaryHeatTail g hg F B H K P)

/-- Complete original realization continuation at the same metric. -/
def CurvedProductHeatConsumerFor
    (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ × ℂ)) (ℂ × ℂ)) : Prop :=
  withRealizationWitnesses g fun hg qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun Ar Rr Q F => CurvedProductHeatConsumerData g hg Ar Rr Q F

/-- The original concrete metric, applied to the unchanged full model predicate. -/
def CurvedProductHeatConsumer : Prop :=
  CurvedProductHeatConsumerFor (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ)))

/-- NonsmoothHeatConsumer retains its actual metric, witnesses and laws. -/
def NonsmoothHeatConsumerFor
    (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ)) : Prop :=
  withRealizationWitnesses g fun hg qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun Ar Rr Q F =>
    withGraphWitnesses g fun B C H gI =>
      letI := gI
      fun K P =>
      withGraphLaws g hg Ar Rr Q F B C H K P <|
        ∃ q : RawL2 g,
          (∀ z : ℂ, q.section z =
            if ‖z‖ ≤ (1 : ℝ) then liftReal z Complex.reCLM else 0) ∧
          ¬ Continuous (fun z : ℂ => q.section z (1 : ℂ)) ∧
          (∀ z : ℂ, (complexPair g z (q.section z) (q.section z)).re =
            if ‖z‖ ≤ (1 : ℝ) then 2 else 0) ∧
          0 < ‖rawClass g q‖ ^ 2 ∧
          smoothingHeatTail g hg F B H K P q

/-- The original concrete metric, applied to the unchanged full model predicate. -/
def NonsmoothHeatConsumer : Prop :=
  NonsmoothHeatConsumerFor (euclideanMetric (E := ℂ))

/- The next clause concerns ONE-FORM heat on df and dC f. It does not assert
  d(exp(t Δ_scalar) f) = exp(-t A_oneform)(df) on arbitrary incomplete manifolds. -/
/-- DCOneFormHeatConsumer retains its actual metric, witnesses and laws. -/
def DCOneFormHeatConsumerCore (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := (ℂ)) (M := (ℂ)))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  ∃ (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
    (α β : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (q q' : RawL2 g),
    DCCompactScalarConsumerTail g B C K P f α β q q' ∧
    dcHeatTail g hg F B H K P q q'

/-- Complete literal graph continuation at the same produced dictionaries. -/
def DCOneFormHeatConsumerData (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Ar : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (Rr : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g) : Prop :=
  withGraphWitnesses g fun B C H gI =>
    letI := gI
    fun K P => withGraphLaws g hg Ar Rr Q F B C H K P <|
      DCOneFormHeatConsumerCore g hg F B C H K P

/-- Complete original realization continuation at the same metric. -/
def DCOneFormHeatConsumerFor
    (g : SmoothRiemannianMetric 𝓘(ℝ, (ℂ)) (ℂ)) : Prop :=
  withRealizationWitnesses g fun hg qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun Ar Rr Q F => DCOneFormHeatConsumerData g hg Ar Rr Q F

/-- The original concrete metric, applied to the unchanged full model predicate. -/
def DCOneFormHeatConsumer : Prop :=
  DCOneFormHeatConsumerFor (euclideanMetric (E := ℂ))

/-- ZeroDimensionHeatConsumer retains its actual metric, witnesses and laws. -/
def ZeroDimensionHeatConsumerFor
   
    (g : SmoothRiemannianMetric 𝓘(ℝ, (EuclideanSpace ℂ (Fin 0)))
      (EuclideanSpace ℂ (Fin 0))) : Prop :=
  Nonempty (EuclideanSpace ℂ (Fin 0)) ∧
  withRealizationWitnesses g fun hg qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun Ar Rr Q F =>
    withGraphWitnesses g fun B C H gI =>
      letI := gI
      fun K P =>
      withGraphLaws g hg Ar Rr Q F B C H K P <|
        zeroHeatTail g hg F B H K P

/-- The original concrete metric, applied to the unchanged full model predicate. -/
def ZeroDimensionHeatConsumer : Prop :=
  ZeroDimensionHeatConsumerFor (euclideanMetric (E := EuclideanSpace ℂ (Fin 0)))

/-- Empty retains a positive-dimensional original model and its actual empty atlas. -/
def EmptyHeatConsumer : Prop :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  IsEmpty Empty ∧ ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty,
    withRealizationWitnesses g fun hg qN =>
      letI := qN
      fun qI =>
      letI := qI
      fun Ar Rr Q F =>
      withGraphWitnesses g fun B C H gI =>
        letI := gI
        fun K P =>
        withGraphLaws g hg Ar Rr Q F B C H K P <|
          zeroHeatTail g hg F B H K P

/-- All six models belong to the proposed family. -/
def ConsumerContract : Prop :=
  FlatCompactHeatConsumer ∧ CurvedProductHeatConsumer ∧ NonsmoothHeatConsumer ∧
    DCOneFormHeatConsumer ∧ ZeroDimensionHeatConsumer ∧ EmptyHeatConsumer

/-- Air's accepted fixed-metric realization on the original geometries. This explicit
antecedent awaits a consistent immutable compiled provider join, not a new mathematics proof. -/
def AirFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, Minimal.Realization.NativeFromGraph g

/-- The exact pending physical quotient/model family is labelled, not smuggled in as
an unnamed heat/isometry hypothesis. General geometric transport is unconditional in it;
existence and six models consume its eventual full accepted proof. -/
def FullContract : Prop :=
  GeometricFamily.{uE,uM} ∧
    (PhysicalComplexCovectorOriginal.FullContract.{0,0} → AirFamily.{0,0} → ConsumerContract)
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
