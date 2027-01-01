/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.PhysicalComplexCovector
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJOriginalProof

/-! Exact original remaining predicates over the single public raw quotient and graph. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace BigOperators

namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
attribute [local instance] realManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace


variable [SigmaCompactSpace M]
attribute [local instance] canonicalMeasurableSpace canonicalBorelSpace
omit [FiniteDimensional ℂ E] [SigmaCompactSpace M] in
/-- The public compact core uses exactly the original native compact-form carrier. -/
theorem originalCore_alias_identity :
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) =
      compactForms (I := 𝓘(ℝ, E)) (M := M) 1 := rfl

/-- The public energy expands to the complete original real-energy expression. -/
theorem originalEnergy_alias_identity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : CoreMaps g) (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) :
    realGraphEnergy B H = CanonicalMinimalHodgeJOriginal.complexEnergy B H := rfl

/-- Every graph law ties the produced complex structure and projection P to the SAME F.
The graph keeps its inherited real topology/norm, and its complex action is prescribed
componentwise. In particular its mass projection is not a new arbitrary realization. -/
def ApprovedGraphLawsBody (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  CompleteSpace (complexGraphDomain B) ∧
  (∀ u v, ⟪u, v⟫_ℂ = complexGraphPair B u v) ∧
  (∀ (z : ℂ) (u : complexGraphDomain B),
    (z • u).val = WithLp.toLp 2
      (z.re • u.val.fst - z.im • u.val.snd, z.im • u.val.fst + z.re • u.val.snd)) ∧
  (∀ (t : ℝ) (u : complexGraphDomain B), (t : ℂ) • u = t • u) ∧
  (∀ u, (K u).val = WithLp.toLp 2 (u.val, -(H u).val)) ∧
  (∀ u, ‖K u‖ ^ 2 = 2 * ‖u‖ ^ 2) ∧
  (∀ u, K (H u) = Complex.I • K u) ∧
  (∀ u v, complexGraphEnergy B (K u) (K v) =
    2 * CanonicalMinimalHodgeJOriginal.complexEnergy B H u v) ∧
  (∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val)) ∧
  (∀ w : complexGraphDomain B, ∃ a : ℕ → ComplexCore (E := E) (M := M),
    Tendsto (fun n => complexCoreGraph B (a n)) atTop (𝓝 w.val)) ∧
  (∀ w, P w = F w.val.fst.fst) ∧
  (∀ u, P (K u) = F (realize B u)) ∧
  Function.Injective P ∧ DenseRange P ∧ ‖P‖ ≤ 1 ∧
  (∀ w, ‖w‖ ^ 2 = ‖P w‖ ^ 2 + (complexGraphEnergy B w w).re) ∧
  (∀ u v, star (complexGraphEnergy B v u) = complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B (z • u) v = star z * complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B u (z • v) = z * complexGraphEnergy B u v) ∧
  (∀ a : ComplexCore (E := E) (M := M), ∃ q : RawL2 g,
    (∀ x, q.section x = complexCoreSection a x) ∧
    P (complexCoreInclusion B a) = rawClass g q ∧
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val) ∧
  (∀ a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b) ∧
  ∀ (u : complexGraphDomain B) (a : ℕ → ComplexCore (E := E) (M := M)),
    Tendsto (fun n => complexCoreInclusion B (a n)) atTop (𝓝 u) →
      Tendsto (fun n => P (complexCoreInclusion B (a n))) atTop (𝓝 (P u))

/-- Whole-function correspondence with the literal approved graph-law body, retaining all
original dictionaries, actual maps, domains, normalization and physical core clauses. -/
theorem graphLaws_original_body_identity : @GraphLaws = @ApprovedGraphLawsBody := rfl

/-- Produce the complex graph structure and SAME-F mass map for every actual minimal-J
realization. The conditional antecedent concerns only the existing real supplier. -/
def MinimalGraphContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) : Prop :=
  ∀ (B : CoreMaps g) (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B),
    CanonicalMinimalHodgeJOriginal.PhysicalData B →
    CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H →
    ∃ gI : InnerProductSpace ℂ (complexGraphDomain B),
    letI := gI
    ∃ (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
      (P : complexGraphDomain B →L[ℂ] PhysicalL2 g), GraphLaws g F B C H K P

/-- Complete laws of ONE produced quotient and physical realization. The final clause
produces actual real Hodge data; thus the graph theorem is not left vacuous
or merely conditional. -/
def RealizationLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g) : Prop :=
  RawQuotientLaws g A R Q ∧ L2Laws g hg Q F ∧ MinimalGraphContract g hg F ∧
  ∃ (B : CoreMaps g) (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B),
    CanonicalMinimalHodgeJOriginal.PhysicalData B ∧
    CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H

/-- The quotient, complex Hilbert dictionaries and SAME realization map are all outputs. -/
def NativeContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
  FiberContract g ∧
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g), RealizationLaws g hg A R Q F

/-- Complete original geometric contexts, with no new completeness or curvature-bound premise. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g),
      NativeContract g hg
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal

end

noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] graphContractRealManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- All graph input facts are extracted from the accepted real physical producer. -/
theorem graphInputs (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H) :
    GraphInputs g hg B C H := by
  rcases hData with ⟨hB, _, hClosed, _⟩
  rcases hClosed with ⟨hComplete, hDense, hRealInj, hRealDense, _, _, _, _, _,
    hTotal, hCoreEnergy, _⟩
  rcases hAction with ⟨hCore, hDom, _, _, _⟩
  rcases hDom with ⟨hHcore, hMass, hH, _, hEnergy, _, _, _, _, _,
    hConj, hSelf, _, _⟩
  exact assemble_graph_inputs%[hComplete, hDense, hRealInj, hRealDense, hTotal, hCoreEnergy, hB,
    hCore.1, hHcore, hMass, hH, hEnergy, hConj, hSelf]

/-- The complete actual complex minimal graph and all its physical laws are produced. -/
theorem minimalGraphContract (hF : L2Laws g hg Q F) : MinimalGraphContract g hg F := by
  intro B C H hData hAction
  let D := graphInputs g hg B C H hData hAction
  refine ⟨graphInputInner g hg B C H D, ?_⟩
  exact graphContract_from_inputs g hg F B C H D (massInputs g hg Q F hF)

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
end
noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance fullRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- One actual quotient, one Hilbert realization and its literal minimal joint graph satisfy
all approved original clauses; the real physical graph witnesses are also produced. -/
theorem nativeContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : NativeContract g hg := by
  obtain ⟨qN, qI, F, hF⟩ := l2Contract g hg
  let := qN
  let := qI
  refine ⟨fiberContract g hg.1, qN, qI, rawLift g hg.1, rawRealPart g hg.1,
    physicalQuotientEquiv g hg.1, F, rawQuotientLaws g hg.1, hF, ?_, ?_⟩
  · exact minimalGraphContract g hg (physicalQuotientEquiv g hg.1) F hF
  · exact (CanonicalMinimalHodgeJProof.nativeContract g hg).2

/-- The complete original geometry family, including rank zero and Empty. -/
theorem geometricFamily : GeometricFamily.{uE,uM} := by
  intro E _ _ _ M _ _ _ _ _
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  intro g hg
  exact nativeContract g hg

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end
