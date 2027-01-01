/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.PhysicalComplexCovectorFinalNative
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJOriginalProof

/-! UNELABORATED source contract. The physical quotient/graph producer is still pending.
The Air declaration namespace is the exact frozen statement provider, not a blind coimport
of its separately accepted public implementation. The accepted Air existence proof needs
an explicit consistent-provider intake before closing the corresponding antecedent. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The original complex atlas supplies exactly its canonical real smooth structure. -/
local instance realManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- No new physical carrier: this is the already proposed actual a.e. quotient. -/
abbrev QL2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) := PhysicalL2 g
/-- Real scalar restriction of the SAME produced complex Hilbert structure. -/
local instance realPhysicalSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] : NormedSpace ℝ (QL2 g) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- The canonical real isometric normalization is F divided by sqrt(2), not F itself. -/
def NormalizationLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] QL2 g)
    (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g)
    (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B) : Prop :=
  (∀ f, T f = ((Real.sqrt 2)⁻¹ : ℝ) • F f) ∧
  (∀ u, V u = ((Real.sqrt 2)⁻¹ : ℝ) • K u) ∧
  (∀ f, T (CanonicalMinimalHodgeJOriginal.J0 g hg f) = Complex.I • T f) ∧
  (∀ u, V (H u) = Complex.I • V u) ∧
  (∀ u, P (V u) = T (realize B u)) ∧
  ∀ u v, complexGraphEnergy B (V u) (V v) =
    CanonicalMinimalHodgeJOriginal.complexEnergy B H u v

/-- Actual complex weak graph on exactly the produced minimal joint domain. -/
def ComplexWeakGraph (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
    (B : CoreMaps g) [InnerProductSpace ℂ (complexGraphDomain B)]
    (P : complexGraphDomain B →L[ℂ] QL2 g) (x h : QL2 g) : Prop :=
  ∃ u : complexGraphDomain B, P u = x ∧
    ∀ v, complexGraphEnergy B u v = ⟪h, P v⟫_ℂ

/-- Same positive operator, physical weak graph and compact Hodge sign. -/
def OperatorLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] [CompleteSpace (QL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (P : complexGraphDomain B →L[ℂ] QL2 g)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (Ac : QL2 g →ₗ.[ℂ] QL2 g) : Prop :=
  (∀ f h, (F f, F h) ∈ Ac.graph ↔ (f, h) ∈ A.graph) ∧
  (∀ x h, (x, h) ∈ Ac.graph ↔ ComplexWeakGraph g B P x h) ∧
  Dense (Ac.domain : Set (QL2 g)) ∧ Ac.IsClosed ∧ IsSelfAdjoint Ac ∧
  (∀ h : Ac.domain, 0 ≤ (⟪Ac h, h.val⟫_ℂ).re) ∧
  (∀ α : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
    ∃ γ : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M),
      (∀ x, asCovector γ.val x = -(hodgeHeat g α.val x)) ∧
      (F (oneL2 B α), F (oneL2 B γ)) ∈ Ac.graph) ∧
  ∀ A' : QL2 g →ₗ.[ℂ] QL2 g,
    (∀ x h, (x, h) ∈ A'.graph ↔ ComplexWeakGraph g B P x h) → A' = Ac

/-- Literal complex form resolvent, its actual lift, and both inverse laws. -/
def ResolventLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] [CompleteSpace (QL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] QL2 g)
    (W : Minimal.Realization.FormResolvents B) (Ac : QL2 g →ₗ.[ℂ] QL2 g)
    (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
    (Wc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] complexGraphDomain B) : Prop :=
  (∀ r f, Rc r (F f) = F (Minimal.Realization.resolvent B W r f)) ∧
  (∀ r f, Wc r (F f) = K (W r f)) ∧
  (∀ r x, P (Wc r x) = Rc r x) ∧
  (∀ r x v, complexGraphEnergy B (Wc r x) v +
    (r.val : ℂ) * ⟪Rc r x, P v⟫_ℂ = ⟪x, P v⟫_ℂ) ∧
  (∀ r x u, (∀ v, complexGraphEnergy B u v +
    (r.val : ℂ) * ⟪P u, P v⟫_ℂ = ⟪x, P v⟫_ℂ) → u = Wc r x) ∧
  (∀ r, IsSelfAdjoint (Rc r) ∧ (∀ x, 0 ≤ (⟪Rc r x, x⟫_ℂ).re) ∧
    ‖Rc r‖ ≤ r.val⁻¹ ∧ Function.Injective (Rc r) ∧ DenseRange (Rc r)) ∧
  (∀ r x, (Rc r x, x - (r.val : ℂ) • Rc r x) ∈ Ac.graph) ∧
  (∀ r (h : Ac.domain), Rc r ((r.val : ℂ) • h.val + Ac h) = h.val) ∧
  ∀ r s, Rc r - Rc s = ((s.val - r.val : ℝ) : ℂ) • (Rc r).comp (Rc s)

/-- The actual Euler step of the complex physical resolvent. -/
def complexEuler (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
    (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
    (t : Minimal.Realization.PositiveShift) (n : ℕ) : QL2 g →L[ℂ] QL2 g :=
  let r : Minimal.Realization.PositiveShift :=
    ⟨((n : ℝ) + 1) / t.val, by
      change 0 < ((n : ℝ) + 1) / t.val
      exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) t.property⟩
  (r.val : ℂ) • Rc r

/-- Actual strong solution and initial trace for the positive complex operator. -/
def IsComplexHeatSolution (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
    (Ac : QL2 g →ₗ.[ℂ] QL2 g) (x : QL2 g) (w : ℝ → QL2 g) : Prop :=
  w 0 = x ∧ ContinuousOn w (Ici 0) ∧
    ∀ t, 0 < t → ∃ h : Ac.domain, h.val = w t ∧ HasDerivAt w (-(Ac h)) t

/-- Same real heat, complex-linear refinement, exact strong generator, physical energy
and Laplace transform. No abstract semigroup is an unlabelled target premise. -/
def HeatLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] [CompleteSpace (QL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] QL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (Ac : QL2 g →ₗ.[ℂ] QL2 g)
    (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
    (Sc : ℝ → QL2 g →L[ℂ] QL2 g)
    (Uc : ℝ → QL2 g →L[ℂ] complexGraphDomain B)
    (SB : BoundedC0Semigroup (QL2 g)) : Prop :=
  (∀ t x, SB t x = Sc t x) ∧
  (∀ t f, 0 ≤ t → Sc t (F f) = F (S t f)) ∧
  (∀ t f, 0 < t → Uc t (F f) = K (U t f)) ∧
  (∀ t, 0 ≤ t → IsSelfAdjoint (Sc t)) ∧
  (∀ t : Minimal.Realization.PositiveShift, ∀ x,
    Tendsto (fun n => ((complexEuler g Rc t n) ^ (n + 1)) x)
      atTop (𝓝 (Sc t.val x))) ∧
  (∀ x h, HasDerivWithinAt (fun t : ℝ => Sc t x) (-h) (Ici 0) 0 ↔
    (x, h) ∈ Ac.graph) ∧
  (∀ x, IsComplexHeatSolution g Ac x (fun t => Sc t x)) ∧
  (∀ x w, IsComplexHeatSolution g Ac x w → EqOn w (fun t => Sc t x) (Ici 0)) ∧
  (∀ t x, 0 < t → P (Uc t x) = Sc t x) ∧
  (∀ x, ContinuousOn (fun t : ℝ => Uc t x) (Ioi 0)) ∧
  (∀ x t s, 0 < t → t ≤ s →
    (complexGraphEnergy B (Uc s x) (Uc s x)).re ≤
      (complexGraphEnergy B (Uc t x) (Uc t x)).re) ∧
  (∀ x t, 0 < t → 2 * t * (complexGraphEnergy B (Uc t x) (Uc t x)).re ≤ ‖x‖ ^ 2) ∧
  (∀ x T, 0 ≤ T →
    let e : ℝ → ℝ := fun t => if 0 < t then (complexGraphEnergy B (Uc t x) (Uc t x)).re else 0
    IntervalIntegrable e volume 0 T ∧
      ‖Sc T x‖ ^ 2 + 2 * (∫ t in 0..T, e t) = ‖x‖ ^ 2) ∧
  (∀ r x, IntegrableOn (fun t : ℝ => Real.exp (-r.val * t) • Sc t x) (Ici 0) volume ∧
    (∫ t in Ici 0, Real.exp (-r.val * t) • Sc t x) = Rc r x) ∧
  ∀ x, x ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → Sc t x ≠ 0

/-- One isometric normalization, one operator and one actual physical heat family. -/
def TransportLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] [CompleteSpace (QL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] QL2 g)
    (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g) (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
    (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
    (Wc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] complexGraphDomain B)
    (Ac : QL2 g →ₗ.[ℂ] QL2 g) (Sc : ℝ → QL2 g →L[ℂ] QL2 g)
    (Uc : ℝ → QL2 g →L[ℂ] complexGraphDomain B) (SB : BoundedC0Semigroup (QL2 g)) : Prop :=
  NormalizationLaws g hg F B H K P T V ∧ OperatorLaws g F B P A Ac ∧
    ResolventLaws g F B K P W Ac Rc Wc ∧ HeatLaws g F B K P S U Ac Rc Sc Uc SB

/-- Heat/resolvent witnesses on the same existing F and graph data, produced from Air's
literal realization supplier. The continuation names concrete consumers without new premises. -/
def withHeatWitnesses (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] QL2 g)
    (L : (QL2 g →ₗ.[ℂ] QL2 g) → (ℝ → QL2 g →L[ℂ] QL2 g) →
      (ℝ → QL2 g →L[ℂ] complexGraphDomain B) → Prop) : Prop :=
  ∃ qC : CompleteSpace (QL2 g),
  letI := qC
  ∃ (W : Minimal.Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B),
  ∃ (T : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g) (V : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B)
    (Rc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] QL2 g)
    (Wc : Minimal.Realization.PositiveShift → QL2 g →L[ℂ] complexGraphDomain B)
    (Ac : QL2 g →ₗ.[ℂ] QL2 g) (Sc : ℝ → QL2 g →L[ℂ] QL2 g)
    (Uc : ℝ → QL2 g →L[ℂ] complexGraphDomain B) (SB : BoundedC0Semigroup (QL2 g)),
    Minimal.Realization.OperatorContract B W A ∧
    Minimal.Realization.ResolventContract B W A ∧ Minimal.Realization.HeatContract B W A S U ∧
    TransportLaws g hg F B H K P W A S U T V Rc Wc Ac Sc Uc SB ∧ L Ac Sc Uc

/-- Universal actual-data transport. No commutation conclusion is a hypothesis:
the exact geometric ActionContract is the previously proved native J producer. -/
def UniversalTransport (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
  Minimal.Realization.NativeFromGraph g →
  ∀ (qN : NormedAddCommGroup (QL2 g)),
  letI := qN
  ∀ (qI : InnerProductSpace ℂ (QL2 g)),
  letI := qI
  ∀ (Ar : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (Rr : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ QL2 g) (F : PhysicalMap g),
    RealizationLaws g hg Ar Rr Q F →
  ∀ (B : CoreMaps g) (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B),
    CanonicalMinimalHodgeJOriginal.PhysicalData B →
    CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H →
  ∀ (gI : InnerProductSpace ℂ (complexGraphDomain B)),
  letI := gI
  ∀ (K : graphDomain B ≃L[ℝ] complexGraphDomain B) (P : complexGraphDomain B →L[ℂ] QL2 g),
    GraphLaws g F B C H K P → withHeatWitnesses g hg F B H K P (fun _ _ _ => True)

/-- Existence of the whole actual family is explicitly conditional on the pending
physical quotient theorem and the accepted Air existence theorem's exact provider join. -/
def NativeContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
  PhysicalComplexCovectorOriginal.NativeContract g hg → Minimal.Realization.NativeFromGraph g →
  PhysicalComplexCovectorOriginal.withRealizationWitnesses g fun hg' qN =>
    letI := qN
    fun qI =>
    letI := qI
    fun Ar Rr Q F =>
    PhysicalComplexCovectorOriginal.withGraphWitnesses g fun B C H gI =>
      letI := gI
      fun K P =>
      PhysicalComplexCovectorOriginal.withGraphLaws g hg' Ar Rr Q F B C H K P <|
        withHeatWitnesses g hg' F B H K P (fun _ _ _ => True)

/-- Full original geometry, including zero dimension and Empty, without new bounds. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g),
      UniversalTransport g hg ∧ NativeContract g hg
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
