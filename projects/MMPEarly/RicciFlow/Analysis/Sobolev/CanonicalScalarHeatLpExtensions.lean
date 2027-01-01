/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CanonicalComplexScalarHeat
import RicciFlow.Analysis.Sobolev.ScalarRelativeCanonicalHeatIdentification
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Canonical physical Lp extensions of scalar heat and normalized resolvents -/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

open DifferentialGeometry
open ComplexScalar
open ScalarOrder
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat)
open DifferentialGeometry.Integral.Measure

universe uE uH uM

/-- The full Banach Lp scale, including infinity. -/
abbrev Exponent := {p : ℝ≥0∞ // 1 ≤ p}

/-- The exponent subtype supplies the standard lower bound on the exponent. -/
instance exponentFact (p : Exponent) : Fact (1 ≤ p.1) := ⟨p.2⟩

/-- The exponent one belongs to the Banach Lp scale. -/
def one : Exponent := ⟨1, le_rfl⟩
/-- The exponent two identifies the reference Hilbert space. -/
def two : Exponent := ⟨2, by norm_num⟩
/-- The infinite exponent belongs to the Banach Lp scale. -/
def infinity : Exponent := ⟨∞, le_top⟩

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Use the Borel measurable space of the original manifold. -/
local instance manifoldBorelMeasure : MeasurableSpace M := borel M
/-- The manifold measurable space is its Borel space. -/
local instance manifoldBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Physical scalar Lp for the fixed Riemannian volume. -/
abbrev PhysicalLp (g : SmoothRiemannianMetric I M) (𝕜 : Type) [NormedAddCommGroup 𝕜]
    (p : Exponent) := Lp 𝕜 p.1 (physicalVolume g)

/-- Heat and normalized resolvent on the actual physical Banach scale. -/
structure Operators (g : SmoothRiemannianMetric I M) (𝕜 : Type) [RCLike 𝕜] where
  /-- Heat at a nonnegative time. -/
  heat : (p : Exponent) → NNReal → PhysicalLp g 𝕜 p →L[𝕜] PhysicalLp g 𝕜 p
  /-- The normalized resolvent at a positive rate. -/
  resolvent : (p : Exponent) → (r : ℝ) → 0 < r →
    PhysicalLp g 𝕜 p →L[𝕜] PhysicalLp g 𝕜 p

/-- The reference physical Hilbert space. -/
abbrev DomainTwo (g : SmoothRiemannianMetric I M) (𝕜 : Type) [RCLike 𝕜] :=
  Lp 𝕜 2 (physicalVolume g)

/-- The physical Lp class of the pointwise scalar modulus. -/
def modulus (g : SmoothRiemannianMetric I M) (p : Exponent)
    {𝕜 : Type} [RCLike 𝕜] (f : PhysicalLp g 𝕜 p) : PhysicalLp g ℝ p :=
  (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

/-- Pointwise real part on physical Lp. -/
def realPart (g : SmoothRiemannianMetric I M) (p : Exponent) :
    PhysicalLp g ℂ p →L[ℝ] PhysicalLp g ℝ p :=
  Complex.reCLM.compLpL p.1 (physicalVolume g)

/-- Pointwise imaginary part on physical Lp. -/
def imagPart (g : SmoothRiemannianMetric I M) (p : Exponent) :
    PhysicalLp g ℂ p →L[ℝ] PhysicalLp g ℝ p :=
  Complex.imCLM.compLpL p.1 (physicalVolume g)

/-- Pointwise embedding of real physical Lp into complex physical Lp. -/
def embedReal (g : SmoothRiemannianMetric I M) (p : Exponent) :
    PhysicalLp g ℝ p →L[ℝ] PhysicalLp g ℂ p :=
  Complex.ofRealCLM.compLpL p.1 (physicalVolume g)

/-- This is the conjugate-first integral, with integrability required in the laws below. -/
def pairing (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    {p q : Exponent} (f : PhysicalLp g 𝕜 p) (h : PhysicalLp g 𝕜 q) : 𝕜 :=
  ∫ x, star (f x) * h x ∂physicalVolume g

/-- Integrability of the conjugate-first pairing integrand. -/
def PairIntegrable (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    {p q : Exponent} (f : PhysicalLp g 𝕜 p) (h : PhysicalLp g 𝕜 q) : Prop :=
  Integrable (fun x => star (f x) * h x) (physicalVolume g)

/-- Agreement on all common physical Lp and L² representatives. -/
def CompatibleL2 (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜)
    (H₂ : NNReal → DomainTwo g 𝕜 →L[𝕜] DomainTwo g 𝕜)
    (R₂ : (r : ℝ) → 0 < r → DomainTwo g 𝕜 →L[𝕜] DomainTwo g 𝕜) : Prop :=
  (∀ (p : Exponent) (f : PhysicalLp g 𝕜 p) (h : DomainTwo g 𝕜),
    (⇑f) =ᵐ[physicalVolume g] ⇑h →
    (∀ t : NNReal, (⇑(A.heat p t f)) =ᵐ[physicalVolume g] ⇑(H₂ t h)) ∧
    (∀ (r : ℝ) (hr : 0 < r),
      (⇑(A.resolvent p r hr f)) =ᵐ[physicalVolume g] ⇑(R₂ r hr h)))

/-- Agreement across equal representatives at different exponents. -/
def CompatibleScale (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜) : Prop :=
  ∀ (p q : Exponent) (f : PhysicalLp g 𝕜 p) (h : PhysicalLp g 𝕜 q),
    (⇑f) =ᵐ[physicalVolume g] ⇑h →
    (∀ t : NNReal, (⇑(A.heat p t f)) =ᵐ[physicalVolume g] ⇑(A.heat q t h)) ∧
    (∀ (r : ℝ) (hr : 0 < r),
      (⇑(A.resolvent p r hr f)) =ᵐ[physicalVolume g] ⇑(A.resolvent q r hr h))

/-- Exact conjugate-first duality for heat and normalized resolvents. -/
def Duality (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜) : Prop :=
  ∀ (p q : Exponent), ENNReal.HolderConjugate p.1 q.1 →
    ∀ (f : PhysicalLp g 𝕜 p) (h : PhysicalLp g 𝕜 q),
    PairIntegrable g f h ∧
    (∀ t : NNReal,
      PairIntegrable g (A.heat p t f) h ∧ PairIntegrable g f (A.heat q t h) ∧
      pairing g (A.heat p t f) h = pairing g f (A.heat q t h)) ∧
    (∀ (r : ℝ) (hr : 0 < r),
      PairIntegrable g (A.resolvent p r hr f) h ∧
      PairIntegrable g f (A.resolvent q r hr h) ∧
      pairing g (A.resolvent p r hr f) h = pairing g f (A.resolvent q r hr h))

/-- Temporal and spatial weak-star meanings are exposed through the full L1 pairing. -/
def InfinityLaws (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜) : Prop :=
  (∀ (f : PhysicalLp g 𝕜 infinity) (h : PhysicalLp g 𝕜 one),
    Continuous (fun t : NNReal => pairing g (A.heat infinity t f) h)) ∧
  (∀ (f : PhysicalLp g 𝕜 infinity) (t : NNReal) (y : PhysicalLp g 𝕜 infinity),
    (∀ h : PhysicalLp g 𝕜 one, pairing g y h = pairing g f (A.heat one t h)) →
      y = A.heat infinity t f) ∧
  (∀ (f : PhysicalLp g 𝕜 infinity) (r : ℝ) (hr : 0 < r) (y : PhysicalLp g 𝕜 infinity),
    (∀ h : PhysicalLp g 𝕜 one, pairing g y h = pairing g f (A.resolvent one r hr h)) →
      y = A.resolvent infinity r hr f)

/-- Normalized Laplace on the actual finite-p orbits, and after L1 pairing at infinity. -/
def LaplaceLaws (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜) : Prop :=
  (∀ (p : Exponent), p.1 ≠ (∞ : ℝ≥0∞) → ∀ (r : ℝ) (hr : 0 < r) (f : PhysicalLp g 𝕜 p),
    let k : ℝ → PhysicalLp g 𝕜 p := fun t =>
      (r * Real.exp (-r * t)) • A.heat p (Real.toNNReal t) f
    IntegrableOn k (Ioi (0 : ℝ)) volume ∧
    A.resolvent p r hr f = ∫ t in Ioi (0 : ℝ), k t) ∧
  (∀ (r : ℝ) (hr : 0 < r) (f : PhysicalLp g 𝕜 infinity) (h : PhysicalLp g 𝕜 one),
    let k : ℝ → 𝕜 := fun t =>
      (r * Real.exp (-r * t)) • pairing g (A.heat infinity (Real.toNNReal t) f) h
    IntegrableOn k (Ioi (0 : ℝ)) volume ∧
    pairing g (A.resolvent infinity r hr f) h = ∫ t in Ioi (0 : ℝ), k t)

/-- Full contract for either scalar field on the physical Banach scale. -/
def OperatorLaws (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜)
    (H₂ : NNReal → DomainTwo g 𝕜 →L[𝕜] DomainTwo g 𝕜)
    (R₂ : (r : ℝ) → 0 < r → DomainTwo g 𝕜 →L[𝕜] DomainTwo g 𝕜) : Prop :=
  CompatibleL2 g A H₂ R₂ ∧ CompatibleScale g A ∧
  (∀ (p : Exponent) (t : NNReal), ‖A.heat p t‖ ≤ 1) ∧
  (∀ (p : Exponent) (r : ℝ) (hr : 0 < r), ‖A.resolvent p r hr‖ ≤ 1) ∧
  (∀ (p : Exponent) (f : PhysicalLp g 𝕜 p), A.heat p 0 f = f) ∧
  (∀ (p : Exponent) (s t : NNReal) (f : PhysicalLp g 𝕜 p),
    A.heat p (s + t) f = A.heat p s (A.heat p t f)) ∧
  (∀ (p : Exponent), p.1 ≠ (∞ : ℝ≥0∞) → ∀ f : PhysicalLp g 𝕜 p,
    Continuous (fun t : NNReal => A.heat p t f)) ∧
  Duality g A ∧ InfinityLaws g A ∧ LaplaceLaws g A

/-- Preservation of actual almost-everywhere real order. -/
def RealOrder (g : SmoothRiemannianMetric I M) (A : Operators g ℝ) : Prop :=
  ∀ (p : Exponent) (f h : PhysicalLp g ℝ p),
  (∀ᵐ x ∂physicalVolume g, f x ≤ h x) →
    (∀ t : NNReal, ∀ᵐ x ∂physicalVolume g, A.heat p t f x ≤ A.heat p t h x) ∧
    (∀ (r : ℝ) (hr : 0 < r), ∀ᵐ x ∂physicalVolume g,
      A.resolvent p r hr f x ≤ A.resolvent p r hr h x)

/-- Domination of pointwise modulus by the real positive operators. -/
def ModulusLaws (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g ℝ) (B : Operators g 𝕜) : Prop :=
  ∀ (p : Exponent) (f : PhysicalLp g 𝕜 p),
    (∀ t : NNReal, ∀ᵐ x ∂physicalVolume g,
      ‖B.heat p t f x‖ ≤ A.heat p t (modulus g p f) x) ∧
    (∀ (r : ℝ) (hr : 0 < r), ∀ᵐ x ∂physicalVolume g,
      ‖B.resolvent p r hr f x‖ ≤ A.resolvent p r hr (modulus g p f) x)

/-- Compatibility with actual real and imaginary components. -/
def ComponentLaws (g : SmoothRiemannianMetric I M) (A : Operators g ℝ) (B : Operators g ℂ) :
    Prop :=
  (∀ (p : Exponent) (t : NNReal) (f : PhysicalLp g ℂ p),
    realPart g p (B.heat p t f) = A.heat p t (realPart g p f) ∧
    imagPart g p (B.heat p t f) = A.heat p t (imagPart g p f)) ∧
  (∀ (p : Exponent) (r : ℝ) (hr : 0 < r) (f : PhysicalLp g ℂ p),
    realPart g p (B.resolvent p r hr f) = A.resolvent p r hr (realPart g p f) ∧
    imagPart g p (B.resolvent p r hr f) = A.resolvent p r hr (imagPart g p f)) ∧
  (∀ (p : Exponent) (t : NNReal) (f : PhysicalLp g ℝ p),
    B.heat p t (embedReal g p f) = embedReal g p (A.heat p t f)) ∧
  (∀ (p : Exponent) (r : ℝ) (hr : 0 < r) (f : PhysicalLp g ℝ p),
    B.resolvent p r hr (embedReal g p f) = embedReal g p (A.resolvent p r hr f))

/-- The complexification map over the fixed physical L² spaces. -/
abbrev Complexify (g : SmoothRiemannianMetric I M) :=
  (RealL2 g →L[ℝ] RealL2 g) → ComplexL2 g →L[ℂ] ComplexL2 g

/-- Coupled real and complex physical Lp contracts. -/
def PairedLpLaws (g : SmoothRiemannianMetric I M) (extend : Complexify g)
    (A : Operators g ℝ) (B : Operators g ℂ) : Prop :=
  OperatorLaws g A (heat g) (normalizedResolvent g) ∧
  OperatorLaws g B (fun t => extend (heat g t))
    (fun r hr => extend (normalizedResolvent g r hr)) ∧
  RealOrder g A ∧ ModulusLaws g A A ∧ ModulusLaws g A B ∧ ComponentLaws g A B

/-- Existence and uniqueness over the fixed physical heat data. -/
def CanonicalScalarHeatLpAt (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ (d : FormData g) (extend : Complexify g) (A : Operators g ℝ) (B : Operators g ℂ),
    SigmaFinite (physicalVolume g) ∧
    StaticScalarOrderAt g d extend ∧ PairedLpLaws g extend A B ∧
    ∀ (A' : Operators g ℝ) (B' : Operators g ℂ), PairedLpLaws g extend A' B' →
      A' = A ∧ B' = B

/-- Complete heat-extension proposition in the original manifold context. -/
def CanonicalScalarHeatLpOriginal : Prop :=
  ∀ g : SmoothRiemannianMetric I M, CanonicalScalarHeatLpAt g

/-- Complete heat-extension proposition with all manifold arguments exposed. -/
def CanonicalScalarHeatLpNative : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M],
    ∀ g : SmoothRiemannianMetric I M, CanonicalScalarHeatLpAt g

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ENNReal Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

open ComplexScalar
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Use the original manifold's Borel measurable space. -/
local instance analyticMeasurableSpace : MeasurableSpace M := borel M

/-- The selected measurable space is the original Borel space. -/
local instance analyticBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The original manifold's physical volume is sigma finite. -/
theorem physicalVolume_sigmaFinite (g : SmoothRiemannianMetric I M) :
    SigmaFinite (physicalVolume g) := riemannianVolumeMeasure_sigmaFinite g

/-- Finite-exponent inputs are limits of actual shared physical Lp and L² representatives. -/
theorem physicalCommonCore_dense (g : SmoothRiemannianMetric I M) (𝕜 : Type) [RCLike 𝕜]
    (p : Exponent) (hp : p.1 ≠ (∞ : ℝ≥0∞)) :
    Dense {y : PhysicalLp g 𝕜 p |
      ∃ (h : DomainTwo g 𝕜) (φ : SimpleFunc M 𝕜) (C : ℝ≥0),
        physicalVolume g (Function.support φ) < (∞ : ℝ≥0∞) ∧
        (∀ x, ‖φ x‖₊ ≤ C) ∧ (⇑y) =ᵐ[physicalVolume g] ⇑φ ∧
        (⇑h) =ᵐ[physicalVolume g] ⇑φ} := by
  have hp0 : p.1 ≠ 0 := (zero_lt_one.trans_le p.2).ne'
  apply (Lp.simpleFunc.dense (E := 𝕜) (μ := physicalVolume g) hp).mono
  intro y hy
  let s : Lp.simpleFunc 𝕜 p.1 (physicalVolume g) := ⟨y, hy⟩
  let φ := Lp.simpleFunc.toSimpleFunc s
  have hpφ : MemLp φ p.1 (physicalVolume g) := Lp.simpleFunc.memLp s
  have hSupp := (SimpleFunc.memLp_iff_finMeasSupp hp0 hp).mp hpφ
  have h2φ : MemLp φ 2 (physicalVolume g) :=
    (SimpleFunc.memLp_iff_finMeasSupp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mpr hSupp
  refine ⟨h2φ.toLp φ, φ, φ.range.sup (fun z => ‖z‖₊),
    SimpleFunc.finMeasSupp_iff_support.mp hSupp, ?_,
    (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm, h2φ.coeFn_toLp⟩
  exact fun x => Finset.le_sup (φ.mem_range_self x)

/-- One heat operator is spatially continuous against all physical L¹ tests. -/
theorem heat_tendsto_weakStar (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜) (h : Duality g A) (F : Filter (PhysicalLp g 𝕜 infinity))
    (f : PhysicalLp g 𝕜 infinity)
    (hf : ∀ k : PhysicalLp g 𝕜 one,
      Tendsto (fun u => pairing g u k) F (𝓝 (pairing g f k)))
    (t : NNReal) (k : PhysicalLp g 𝕜 one) :
    Tendsto (fun u => pairing g (A.heat infinity t u) k) F
      (𝓝 (pairing g (A.heat infinity t f) k)) := by
  have heq (u : PhysicalLp g 𝕜 infinity) :
      pairing g (A.heat infinity t u) k = pairing g u (A.heat one t k) :=
    ((h infinity one ENNReal.HolderConjugate.top_one u k).2.1 t).2.2
  rw [heq f]
  exact (hf (A.heat one t k)).congr (fun u => (heq u).symm)

/-- One normalized resolvent is spatially continuous against all physical L¹ tests. -/
theorem resolvent_tendsto_weakStar (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : Operators g 𝕜) (h : Duality g A) (F : Filter (PhysicalLp g 𝕜 infinity))
    (f : PhysicalLp g 𝕜 infinity)
    (hf : ∀ k : PhysicalLp g 𝕜 one,
      Tendsto (fun u => pairing g u k) F (𝓝 (pairing g f k)))
    (r : ℝ) (hr : 0 < r) (k : PhysicalLp g 𝕜 one) :
    Tendsto (fun u => pairing g (A.resolvent infinity r hr u) k) F
      (𝓝 (pairing g (A.resolvent infinity r hr f) k)) := by
  have heq (u : PhysicalLp g 𝕜 infinity) :
      pairing g (A.resolvent infinity r hr u) k = pairing g u (A.resolvent one r hr k) :=
    ((h infinity one ENNReal.HolderConjugate.top_one u k).2.2 r hr).2.2
  rw [heq f]
  exact (hf (A.resolvent one r hr k)).congr (fun u => (heq u).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-!
# Coefficient-one estimates and the common physical Lp core
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

private theorem indicatorPair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
    let e : Lp ℝ 2 μ :=
      (memLp_indicator_const 2 hs (1 : ℝ) (Or.inr hμ)).toLp (s.indicator fun _ => 1)
    ⟪u, e⟫_ℝ = ∫ x in s, u x ∂μ := by
  intro e
  have he : (⇑e) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := MemLp.coeFn_toLp _
  rw [MeasureTheory.L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [RCLike.inner_apply', hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

private theorem localMass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hSym : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hUnit : ∀ v : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ A v x ∧ A v x ≤ 1)
    (f : Lp ℝ 2 μ) (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ f x)
    {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
    (∫ x in s, A f x ∂μ) ≤ ∫ x, f x ∂μ := by
  let e : Lp ℝ 2 μ :=
    (memLp_indicator_const 2 hs (1 : ℝ) (Or.inr hμ)).toLp (s.indicator fun _ => 1)
  have he : (⇑e) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := MemLp.coeFn_toLp _
  have hu : ∀ᵐ x ∂μ, 0 ≤ A e x ∧ A e x ≤ 1 := hUnit e (he.mono fun x hx => by
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [hxs])
  have hpair : Integrable (fun x => f x * A e x) μ := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f (A e)).congr ?_
    exact Eventually.of_forall fun x => by
      change ⟪f x, A e x⟫_ℝ = f x * A e x
      simp [mul_comm]
  calc
    (∫ x in s, A f x ∂μ) = ⟪A f, e⟫_ℝ := (indicatorPair (A f) hs hμ).symm
    _ = ⟪f, A e⟫_ℝ := hSym f e
    _ = ∫ x, f x * A e x ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change ⟪f x, A e x⟫_ℝ = f x * A e x
        simp [mul_comm]
    _ ≤ ∫ x, f x ∂μ := integral_mono_ae hpair hf (by
      filter_upwards [hpos, hu] with x hx hy
      exact mul_le_of_le_one_right hx hy.2)

/-- Positive coefficient-one L¹ estimate for the actual L² map. -/
private theorem positiveL1Estimate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hSym : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hUnit : ∀ v : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ A v x ∧ A v x ≤ 1)
    (hPositive : ∀ v : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ v x) → ∀ᵐ x ∂μ, 0 ≤ A v x)
    (f : Lp ℝ 2 μ) (hf : MemLp (⇑f) 1 μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ f x) :
    eLpNorm (⇑(A f)) 1 μ ≤ eLpNorm (⇑f) 1 μ := by
  have hp := hPositive f hpos
  have hx : ∀ n : ℕ, (∫⁻ x in spanningSets μ n, ‖A f x‖ₑ ∂μ) ≤
      ∫⁻ x, ‖f x‖ₑ ∂μ := by
    intro n
    let s := spanningSets μ n
    have hμ : μ s ≠ ∞ := (measure_spanningSets_lt_top μ n).ne
    have hs : MeasurableSet s := measurableSet_spanningSets μ n
    have hfi := memLp_one_iff_integrable.mp hf
    have hAi := integrableOn_Lp_of_measure_ne_top (A f) (by norm_num) hμ
    have hlocal := localMass A hSym hUnit f hfi hpos hs hμ
    have hAe : 0 ≤ᵐ[μ.restrict s] (A f : X → ℝ) := hp.filter_mono (ae_mono Measure.restrict_le_self)
    calc
      (∫⁻ x in s, ‖A f x‖ₑ ∂μ) = ∫⁻ x in s, ENNReal.ofReal (A f x) ∂μ :=
        lintegral_congr_ae (hAe.mono fun _ hx => Real.enorm_of_nonneg hx)
      _ = ENNReal.ofReal (∫ x in s, A f x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hAi hAe).symm
      _ ≤ ENNReal.ofReal (∫ x, f x ∂μ) := ENNReal.ofReal_le_ofReal hlocal
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := ofReal_integral_eq_lintegral_ofReal hfi hpos
      _ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
        lintegral_congr_ae (hpos.mono fun _ hx => (Real.enorm_of_nonneg hx).symm)
  calc
    eLpNorm (⇑(A f)) 1 μ = ∫⁻ x in (⋃ n, spanningSets μ n), ‖A f x‖ₑ ∂μ := by
      rw [iUnion_spanningSets, Measure.restrict_univ,
        eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (A f))]
    _ = ⨆ n, ∫⁻ x in spanningSets μ n, ‖A f x‖ₑ ∂μ :=
      setLIntegral_iUnion_of_directed _ (monotone_spanningSets μ).directed_le
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := iSup_le hx
    _ = eLpNorm (⇑f) 1 μ := (eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)).symm

/-- The common core is a submodule of actual L². Geometry has not changed its underlying volume. -/
private def commonCore {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) : Submodule 𝕜 (Lp 𝕜 2 μ) where
  carrier := {f | MemLp (⇑f) p μ}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero 𝕜 p μ).symm
  add_mem' hf hh := (hf.add hh).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' a _ hf := (hf.const_smul a).ae_eq (Lp.coeFn_smul _ _).symm

/-- Linear inclusion of the common L² and Lp core into Lp. -/
private def commonCoreInclusion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) :
    commonCore μ (𝕜 := 𝕜) p →ₗ[𝕜] Lp 𝕜 p μ where
  toFun f := f.property.toLp (⇑f.val)
  map_add' f h := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + h).property, MemLp.coeFn_toLp f.property,
      MemLp.coeFn_toLp h.property, Lp.coeFn_add f.val h.val,
      Lp.coeFn_add (f.property.toLp (⇑f.val)) (h.property.toLp (⇑h.val))] with x ha hf hh h₂ hₚ
    change (f + h).val x = f.val x + h.val x at h₂
    simp only [ha, h₂, hₚ, Pi.add_apply, hf, hh]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (a • f).property, MemLp.coeFn_toLp f.property,
      Lp.coeFn_smul a f.val, Lp.coeFn_smul a (f.property.toLp (⇑f.val))] with x ha hf h₂ hₚ
    change (a • f).val x = a • f.val x at h₂
    change (a • f).property.toLp (⇑(a • f).val) x = (a • f.property.toLp (⇑f.val)) x
    rw [ha, h₂, hₚ]
    change a • f.val x = a • (f.property.toLp (⇑f.val)) x
    rw [hf]

/-- Bounded finite-support simple data are dense in a finite physical Lp space. -/
private theorem commonCoreDense {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (commonCoreInclusion μ (𝕜 := 𝕜) p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  change Dense (Set.range (commonCoreInclusion μ (𝕜 := 𝕜) p))
  apply (Lp.simpleFunc.dense (E := 𝕜) (μ := μ) hp).mono
  intro y hy
  let s : Lp.simpleFunc 𝕜 p μ := ⟨y, hy⟩
  let φ := Lp.simpleFunc.toSimpleFunc s
  have hpφ : MemLp φ p μ := Lp.simpleFunc.memLp s
  have hsφ := (SimpleFunc.memLp_iff_finMeasSupp hp0 hp).mp hpφ
  have h2φ : MemLp φ 2 μ :=
    (SimpleFunc.memLp_iff_finMeasSupp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mpr hsφ
  let f : Lp 𝕜 2 μ := h2φ.toLp φ
  have hf : MemLp (⇑f) p μ := hpφ.ae_eq h2φ.coeFn_toLp.symm
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Lp.ext
  exact hf.coeFn_toLp.trans (h2φ.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s))

/-- Exact linear extension from the common representative core. -/
private theorem extendFromCommonCore {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A₂ : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hbound : ∀ f : Lp 𝕜 2 μ, MemLp (⇑f) p μ →
      eLpNorm (⇑(A₂ f)) p μ ≤ eLpNorm (⇑f) p μ) :
    ∃! A : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ,
      ‖A‖ ≤ 1 ∧ ∀ (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) p μ),
        (⇑(A (hf.toLp (⇑f)))) =ᵐ[μ] ⇑(A₂ f) := by
  let e := commonCoreInclusion μ (𝕜 := 𝕜) p
  have hclosed : ∀ f : commonCore μ (𝕜 := 𝕜) p, (A₂ f.val) ∈ commonCore μ p :=
    fun f => by
      have hf : MemLp (⇑f.val) p μ := f.property
      exact (hbound f.val hf).trans_lt hf.eLpNorm_lt_top
  let a : commonCore μ (𝕜 := 𝕜) p →ₗ[𝕜] commonCore μ (𝕜 := 𝕜) p :=
    LinearMap.codRestrict _ (A₂.toLinearMap.comp (commonCore μ p).subtype) hclosed
  let b := e.comp a
  have hb (f : commonCore μ (𝕜 := 𝕜) p) : ‖b f‖ ≤ 1 * ‖e f‖ := by
    change ‖(show MemLp (⇑(A₂ f.val)) p μ from hclosed f).toLp (⇑(A₂ f.val))‖ ≤
      1 * ‖(show MemLp (⇑f.val) p μ from f.property).toLp (⇑f.val)‖
    simpa only [one_mul, Lp.norm_toLp] using ENNReal.toReal_mono
      f.property.eLpNorm_ne_top (hbound f.val f.property)
  have hd : DenseRange e := commonCoreDense μ p hp
  let T := b.extendOfNorm e
  have hT (f : commonCore μ (𝕜 := 𝕜) p) : T (e f) = b f :=
    LinearMap.extendOfNorm_eq hd ⟨1, hb⟩ f
  refine ⟨T, ⟨LinearMap.opNorm_extendOfNorm_le hd zero_le_one hb, ?_⟩, ?_⟩
  · intro f hf
    rw [show T (hf.toLp (⇑f)) = b ⟨f, hf⟩ from hT ⟨f, hf⟩]
    exact MemLp.coeFn_toLp (show MemLp (⇑(A₂ f)) p μ from hclosed ⟨f, hf⟩)
  · intro V hV
    symm
    apply LinearMap.extendOfNorm_unique hd 1 hb V
    apply LinearMap.ext
    intro f
    apply Lp.ext
    exact (hV.2 f.val f.property).trans
      (MemLp.coeFn_toLp (show MemLp (⇑(A₂ f.val)) p μ from hclosed f)).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Finite-power estimates for positive sub-Markov maps on the common simple core -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def realIndicator {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) : Lp ℝ 2 μ :=
  (memLp_indicator_const 2 hs (1 : ℝ) (Or.inr hμ)).toLp (s.indicator fun _ => 1)

private theorem realIndicator_ae {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
    (⇑(realIndicator hs hμ)) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) :=
  MemLp.coeFn_toLp _

private def simpleAtom (s : SimpleFunc X ℝ) (hs : s.FinMeasSupp μ) (c : ℝ) : Lp ℝ 2 μ :=
  if hc : c = 0 then 0 else
    realIndicator (s.measurableSet_fiber c) (hs.meas_preimage_singleton_ne_zero hc).ne

private theorem simpleAtom_ae (s : SimpleFunc X ℝ) (hs : s.FinMeasSupp μ)
    {c : ℝ} (hc : c ≠ 0) :
    (⇑(simpleAtom s hs c)) =ᵐ[μ] (s ⁻¹' {c}).indicator (fun _ => (1 : ℝ)) := by
  rw [simpleAtom, dite_eq_right hc]
  exact realIndicator_ae _ _

private theorem simpleAtom_sum (s : SimpleFunc X ℝ) (hs : s.FinMeasSupp μ)
    (w : ℝ → ℝ) (hw : w 0 = 0) (hm : MemLp (fun x => w (s x)) 2 μ) :
    (∑ c ∈ s.range.erase 0, w c • simpleAtom s hs c) = hm.toLp (fun x => w (s x)) := by
  classical
  let I := s.range.erase 0
  have hAtoms : ∀ᵐ x ∂μ, ∀ c ∈ I,
      (w c • simpleAtom s hs c) x = w c * (s ⁻¹' {c}).indicator (fun _ => 1) x := by
    rw [Filter.eventually_all_finset]
    intro c hc
    have hc' : c ≠ 0 := (Finset.mem_erase.mp hc).1
    filter_upwards [Lp.coeFn_smul (w c) (simpleAtom s hs c), simpleAtom_ae s hs hc']
      with x hx hAtom
    rw [hx]
    change w c * simpleAtom s hs c x = _
    rw [hAtom]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum I (fun c => w c • simpleAtom s hs c),
    MemLp.coeFn_toLp hm, hAtoms] with x hx hy hAtoms
  rw [hx, hy]
  rw [Finset.sum_congr rfl (fun c hc => hAtoms c hc)]
  by_cases h0 : s x = 0
  · rw [h0, hw]
    apply Finset.sum_eq_zero
    intro c hc
    have hcx : x ∉ s ⁻¹' {c} := by
      simpa only [mem_preimage, mem_singleton_iff, h0] using (Finset.mem_erase.mp hc).1.symm
    rw [indicator_of_notMem hcx, mul_zero]
  · have hi : s x ∈ I := Finset.mem_erase.mpr ⟨h0, s.mem_range_self x⟩
    rw [Finset.sum_eq_single_of_mem (s x) hi]
    · rw [indicator_of_mem (show x ∈ s ⁻¹' {s x} from rfl), mul_one]
    · intro c _ hc
      rw [indicator_of_notMem (show x ∉ s ⁻¹' {c} from fun h => hc h.symm), mul_zero]

private theorem finiteSimpleLp (s : SimpleFunc X ℝ) (hs : s.FinMeasSupp μ)
    (w : ℝ → ℝ) (hw : w 0 = 0) {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) :
    MemLp (fun x => w (s x)) p μ :=
  (SimpleFunc.memLp_iff_finMeasSupp hp hpt).mpr (hs.map hw)

private theorem simpleJensen (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hPos : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ A f x)
    (hUnit : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ A f x ∧ A f x ≤ 1)
    (s : SimpleFunc X ℝ) (hs : s.FinMeasSupp μ) (hsn : ∀ x, 0 ≤ s x)
    (r : ℝ) (hr : 1 ≤ r)
    (h₁ : MemLp (⇑s) 2 μ) (hr₂ : MemLp (fun x => s x ^ r) 2 μ) :
    ∀ᵐ x ∂μ, (A (h₁.toLp s) x) ^ r ≤ A (hr₂.toLp (fun y => s y ^ r)) x := by
  classical
  let I := s.range.erase 0
  let e := simpleAtom s hs
  let hN (c : ℝ) : ℝ := if c = 0 then 0 else 1
  have hZero : hN 0 = 0 := ite_eq_left rfl
  have hIndicator : MemLp (fun x => hN (s x)) 2 μ :=
    finiteSimpleLp s hs hN hZero (by norm_num) (by simp)
  have he (c : ℝ) (h : c ∈ I) : ∀ᵐ x ∂μ, 0 ≤ A (e c) x :=
    hPos _ ((simpleAtom_ae s hs (Finset.mem_erase.mp h).1).mono fun x hx => by
      rw [hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) x)
  have hAE : ∀ᵐ x ∂μ, ∀ c ∈ I, 0 ≤ A (e c) x :=
    (Filter.eventually_all_finset I).mpr he
  have hWeighted (w : ℝ → ℝ) (hw : w 0 = 0) (hm : MemLp (fun x => w (s x)) 2 μ) :
      ∀ᵐ x ∂μ, A (hm.toLp (fun y => w (s y))) x = ∑ c ∈ I, A (e c) x * w c := by
    have hI := congrArg A (simpleAtom_sum s hs w hw hm)
    simp only [map_sum, map_smul] at hI
    have hS : ∀ᵐ x ∂μ, ∀ c ∈ I, (w c • A (e c)) x = A (e c) x * w c := by
      rw [Filter.eventually_all_finset]
      intro c _
      filter_upwards [Lp.coeFn_smul (w c) (A (e c))] with x hx
      rw [hx]
      change w c * A (e c) x = A (e c) x * w c
      exact mul_comm _ _
    filter_upwards [Lp.coeFn_fun_finsetSum I (fun c => w c • A (e c)), hS]
      with x hSum hS
    have hh := congrArg (fun u : Lp ℝ 2 μ => u x) hI
    exact hh.symm.trans (hSum.trans (Finset.sum_congr rfl fun c hc => hS c hc))
  have hW : ∀ᵐ x ∂μ, ∑ c ∈ I, A (e c) x ≤ 1 := by
    have hU := hUnit (hIndicator.toLp (fun x => hN (s x)))
      (hIndicator.coeFn_toLp.mono fun x hx => by rw [hx]; dsimp [hN]; split <;> norm_num)
    filter_upwards [hU, hWeighted hN hZero hIndicator] with x hx hxW
    have hh : (∑ c ∈ I, A (e c) x * hN c) = ∑ c ∈ I, A (e c) x := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [show hN c = 1 from ite_eq_right (Finset.mem_erase.mp hc).1, mul_one]
    rw [hxW, hh] at hx
    exact hx.2
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  filter_upwards [hAE, hW, hWeighted id rfl h₁,
    hWeighted (fun v => v ^ r) (Real.zero_rpow hr0.ne') hr₂]
    with x hn hw hx hxR
  change A (h₁.toLp s) x = ∑ c ∈ I, A (e c) x * c at hx
  rw [hx, hxR]
  have hc (c : ℝ) (hc : c ∈ I) : c ∈ Ici (0 : ℝ) := by
    obtain ⟨y, rfl⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp hc).2
    exact hsn y
  have hj := (convexOn_rpow hr).map_add_sum_le (t := I) (q := 0)
    (w := fun c => A (e c) x) (p := id) (v := 1 - ∑ c ∈ I, A (e c) x)
    hn (sub_add_cancel _ _) hc (sub_nonneg.mpr hw) (mem_Ici.mpr le_rfl)
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.zero_rpow hr0.ne', id_eq] using hj

private theorem positiveSimpleBound (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hPos : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ A f x)
    (hUnit : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ A f x ∧ A f x ≤ 1)
    (hL1 : ∀ f : Lp ℝ 2 μ, MemLp (⇑f) 1 μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
      eLpNorm (⇑(A f)) 1 μ ≤ eLpNorm (⇑f) 1 μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (s : SimpleFunc X ℝ) (hs : s.FinMeasSupp μ) (hsn : ∀ x, 0 ≤ s x)
    (hm : MemLp (⇑s) 2 μ) :
    eLpNorm (⇑(A (hm.toLp s))) p μ ≤ eLpNorm (⇑(hm.toLp s)) p μ := by
  let r := p.toReal
  have hr : 1 ≤ r := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt hp
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let w : X → ℝ := fun x => s x ^ r
  have hw2 : MemLp w 2 μ :=
    finiteSimpleLp s hs (fun v => v ^ r) (Real.zero_rpow hr0.ne') (by norm_num) (by simp)
  have hw1 : MemLp w 1 μ :=
    finiteSimpleLp s hs (fun v => v ^ r) (Real.zero_rpow hr0.ne') (by norm_num) (by simp)
  let v := hm.toLp s
  let W := hw2.toLp w
  have hv : (⇑v) =ᵐ[μ] ⇑s := hm.coeFn_toLp
  have hW : (⇑W) =ᵐ[μ] w := hw2.coeFn_toLp
  have hpv := hPos v (hv.mono fun x hx => hx.symm ▸ hsn x)
  have hpW : ∀ᵐ x ∂μ, 0 ≤ W x := hW.mono fun x hx =>
    hx.symm ▸ Real.rpow_nonneg (hsn x) r
  have hAW := hPos W hpW
  have hj := simpleJensen A hPos hUnit s hs hsn r hr hm hw2
  have hI : (∫⁻ x, ‖A v x‖ₑ ^ r ∂μ) ≤ ∫⁻ x, ‖v x‖ₑ ^ r ∂μ := calc
    (∫⁻ x, ‖A v x‖ₑ ^ r ∂μ) ≤ ∫⁻ x, ‖A W x‖ₑ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hpv, hAW, hj] with x hx hy hz
      change (A v x) ^ r ≤ A W x at hz
      rw [Real.enorm_of_nonneg hx, ENNReal.ofReal_rpow_of_nonneg hx hr0.le,
        Real.enorm_of_nonneg hy]
      exact ENNReal.ofReal_le_ofReal hz
    _ = eLpNorm (⇑(A W)) 1 μ :=
      (eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (A W))).symm
    _ ≤ eLpNorm (⇑W) 1 μ := hL1 W (hw1.ae_eq hW.symm) hpW
    _ = ∫⁻ x, ‖v x‖ₑ ^ r ∂μ := by
      rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable W)]
      apply lintegral_congr_ae
      filter_upwards [hv, hW] with x hx hy
      rw [hx, hy]
      change ‖s x ^ r‖ₑ = ‖s x‖ₑ ^ r
      rw [Real.enorm_of_nonneg (Real.rpow_nonneg (hsn x) r), Real.enorm_of_nonneg (hsn x),
        ENNReal.ofReal_rpow_of_nonneg (hsn x) hr0.le]
  change eLpNorm (⇑(A v)) p μ ≤ eLpNorm (⇑v) p μ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (Lp.aestronglyMeasurable (A v)),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (Lp.aestronglyMeasurable v)]
  exact ENNReal.rpow_le_rpow hI (by positivity : 0 ≤ 1 / r)

/-- Positive finite-exponent contraction on the actual common L² and Lp core. -/
private theorem positiveFiniteLpEstimate (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hPos : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ A f x)
    (hUnit : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ A f x ∧ A f x ≤ 1)
    (hL1 : ∀ f : Lp ℝ 2 μ, MemLp (⇑f) 1 μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
      eLpNorm (⇑(A f)) 1 μ ≤ eLpNorm (⇑f) 1 μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (f : Lp ℝ 2 μ) (hf : MemLp (⇑f) p μ) (hfp : ∀ᵐ x ∂μ, 0 ≤ f x) :
    eLpNorm (⇑(A f)) p μ ≤ eLpNorm (⇑f) p μ := by
  let u : X → ℝ := fun x => max (f x) 0
  have hu : u =ᵐ[μ] ⇑f := hfp.mono fun _ hx => max_eq_left hx
  have hum : Measurable u := (Lp.stronglyMeasurable f).measurable.max measurable_const
  have hu2 : MemLp u 2 μ := (Lp.memLp f).ae_eq hu.symm
  have hup : MemLp u p μ := hf.ae_eq hu.symm
  let s (n : ℕ) := SimpleFunc.approxOn u hum (range u ∪ {0}) 0 (by simp) n
  have hs (n : ℕ) : ∀ x, 0 ≤ s n x :=
    SimpleFunc.approxOn_range_nonneg (f := u) (fun _ => le_max_right _ _) n
  let h2 (n : ℕ) : MemLp (⇑(s n)) 2 μ := SimpleFunc.memLp_approxOn_range hum hu2 n
  let hp (n : ℕ) : MemLp (⇑(s n)) p μ := SimpleFunc.memLp_approxOn_range hum hup n
  let v (n : ℕ) := (h2 n).toLp (s n)
  let vp (n : ℕ) := (hp n).toLp (s n)
  have hv : Tendsto v atTop (𝓝 f) := by
    have hh : hu2.toLp u = f := Lp.ext (hu2.coeFn_toLp.trans hu)
    rw [← hh]
    exact SimpleFunc.tendsto_approxOn_range_Lp (by simp : (2 : ℝ≥0∞) ≠ ∞) hum hu2
  have hvp : Tendsto vp atTop (𝓝 (hf.toLp f)) := by
    have hh : hup.toLp u = hf.toLp f := Lp.ext
      (hup.coeFn_toLp.trans (hu.trans hf.coeFn_toLp.symm))
    rw [← hh]
    exact SimpleFunc.tendsto_approxOn_range_Lp hpt hum hup
  have hnorm : Tendsto (fun n => eLpNorm (⇑(v n)) p μ) atTop (𝓝 (eLpNorm (⇑f) p μ)) := by
    have ht := (continuous_enorm.tendsto (hf.toLp f)).comp hvp
    refine (ht.congr (fun n => ?_)).trans_eq ?_
    · change ‖vp n‖ₑ = _
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae ((hp n).coeFn_toLp.trans (h2 n).coeFn_toLp.symm)
    · rw [Lp.enorm_def]
      exact congrArg nhds (eLpNorm_congr_ae hf.coeFn_toLp)
  have hA : Tendsto (fun n => A (v n)) atTop (𝓝 (A f)) :=
    (A.continuous.tendsto f).comp hv
  have hM := tendstoInMeasure_of_tendsto_Lp hA
  by_contra! h
  obtain ⟨C, hC, hCa⟩ := exists_between h
  have hbound : ∀ᶠ n in atTop, eLpNorm (⇑(A (v n))) p μ ≤ C := by
    filter_upwards [hnorm.eventually (gt_mem_nhds hC)] with n hn
    have hsupp : (s n).FinMeasSupp μ :=
      (SimpleFunc.memLp_iff_finMeasSupp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp (h2 n)
    exact (positiveSimpleBound A hPos hUnit hL1 Fact.out hpt (s n) hsupp (hs n) (h2 n)).trans hn.le
  exact hCa.not_ge (eLpNorm_le_of_tendstoInMeasure hbound hM
    (fun n => Lp.aestronglyMeasurable (A (v n))))

/-- Modulus domination transfers the positive estimate to either scalar field at the same p. -/
private theorem modulusLpEstimate {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hA : ∀ f : Lp ℝ 2 μ, MemLp (⇑f) p μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
      eLpNorm (⇑(A f)) p μ ≤ eLpNorm (⇑f) p μ)
    (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) p μ)
    (hB : ∀ᵐ x ∂μ, ‖B f x‖ ≤ A ((Lp.memLp f).norm.toLp (fun x => ‖f x‖)) x) :
    eLpNorm (⇑(B f)) p μ ≤ eLpNorm (⇑f) p μ := by
  let n : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have hn : (⇑n) =ᵐ[μ] fun x => ‖f x‖ := MemLp.coeFn_toLp _
  calc
    eLpNorm (⇑(B f)) p μ ≤ eLpNorm (⇑(A n)) p μ :=
      eLpNorm_mono_ae_real (Lp.aestronglyMeasurable (B f)) hB
    _ ≤ eLpNorm (⇑n) p μ :=
      hA n (hf.norm.ae_eq hn.symm) (hn.mono fun x hx => hx.symm ▸ norm_nonneg (f x))
    _ = eLpNorm (⇑f) p μ := by
      rw [eLpNorm_congr_ae hn, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Constructive bounded extension through a physical exhaustion -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Restrict a shared representative to a member of the sigma-finite exhaustion. -/
private theorem cutoff_memLp {f : X → 𝕜} {p : ℝ≥0∞} (hf : MemLp f ∞ μ) (n : ℕ) :
    MemLp ((spanningSets μ n).indicator f) p μ := by
  let s := spanningSets μ n
  let : IsFiniteMeasure (μ.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top μ n⟩
  exact (memLp_indicator_iff_restrict (measurableSet_spanningSets μ n)).2
    ((hf.restrict s).mono_exponent le_top)

/-- The actual L² class of the bounded representative restricted to a finite-measure piece. -/
private def cutoffTwo {f : X → 𝕜} (hf : MemLp f ∞ μ) (n : ℕ) : Lp 𝕜 2 μ :=
  (cutoff_memLp hf n).toLp ((spanningSets μ n).indicator f)

/-- The finite cutoffs retain their literal representatives. -/
private theorem cutoffTwo_ae {f : X → 𝕜} (hf : MemLp f ∞ μ) (n : ℕ) :
    (⇑(cutoffTwo hf n)) =ᵐ[μ] (spanningSets μ n).indicator f :=
  (cutoff_memLp hf n).coeFn_toLp

/-- Cutoffs respect equality of the original physical representatives. -/
private theorem cutoffTwo_congr {f h : X → 𝕜} (hf : MemLp f ∞ μ) (hh : MemLp h ∞ μ)
    (he : f =ᵐ[μ] h) (n : ℕ) : cutoffTwo hf n = cutoffTwo hh n := by
  apply Lp.ext
  filter_upwards [cutoffTwo_ae hf n, cutoffTwo_ae hh n, he] with x hx hy he
  rw [hx, hy]
  by_cases h : x ∈ spanningSets μ n <;> simp [h, he]

omit [SigmaFinite μ] in
private theorem essentialBound (f : Lp 𝕜 ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have h : eLpNormEssSup (⇑f) μ = (‖f‖₊ : ℝ≥0∞) := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ← Lp.enorm_def]
    rfl
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑f) (μ := μ)] with x hx
  change (‖f x‖₊ : ℝ≥0∞) ≤ eLpNormEssSup (⇑f) μ at hx
  rw [h, ENNReal.coe_le_coe] at hx
  exact hx

private theorem cutoffTwo_bound (f : Lp 𝕜 ∞ μ) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖cutoffTwo (Lp.memLp f) n x‖ ≤ ‖f‖ := by
  filter_upwards [cutoffTwo_ae (Lp.memLp f) n, essentialBound f] with x hx hy
  rw [hx]
  by_cases h : x ∈ spanningSets μ n
  · simpa only [indicator_of_mem h] using hy
  · rw [indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

private theorem cutoffNormSub (f : Lp 𝕜 ∞ μ) {n m : ℕ} (hnm : n ≤ m) :
    let u := (Lp.memLp f).norm
    let a := cutoffTwo u n
    let b := cutoffTwo u m
    let e := cutoffTwo (Lp.memLp f) m - cutoffTwo (Lp.memLp f) n
    (Lp.memLp e).norm.toLp (fun x => ‖e x‖) = b - a := by
  intro u a b e
  apply Lp.ext
  filter_upwards [((Lp.memLp e).norm).coeFn_toLp,
    Lp.coeFn_sub (cutoffTwo (Lp.memLp f) m) (cutoffTwo (Lp.memLp f) n),
    Lp.coeFn_sub b a, cutoffTwo_ae (Lp.memLp f) m, cutoffTwo_ae (Lp.memLp f) n,
    cutoffTwo_ae u m, cutoffTwo_ae u n] with x hnorm he hab hm hn hbm han
  change e x = cutoffTwo (Lp.memLp f) m x - cutoffTwo (Lp.memLp f) n x at he
  change (b - a) x = b x - a x at hab
  change b x = (spanningSets μ m).indicator (fun y => ‖f y‖) x at hbm
  change a x = (spanningSets μ n).indicator (fun y => ‖f y‖) x at han
  rw [hnorm, he, hab, hm, hn, hbm, han]
  by_cases h : x ∈ spanningSets μ n
  · have h' := monotone_spanningSets μ hnm h
    simp [h, h']
  · by_cases h' : x ∈ spanningSets μ m <;> simp [h, h']

private theorem cutoff_image_cauchy
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hOrd : ∀ f h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, A f x ≤ A h x)
    (hBound : ∀ (C : ℝ≥0) (f : Lp ℝ 2 μ), (∀ᵐ x ∂μ, ‖f x‖ ≤ (C : ℝ)) →
      ∀ᵐ x ∂μ, ‖A f x‖ ≤ (C : ℝ))
    (hDom : ∀ f : Lp 𝕜 2 μ, ∀ᵐ x ∂μ, ‖B f x‖ ≤
      A ((Lp.memLp f).norm.toLp (fun y => ‖f y‖)) x)
    (f : Lp 𝕜 ∞ μ) :
    ∀ᵐ x ∂μ, CauchySeq (fun n => B (cutoffTwo (Lp.memLp f) n) x) := by
  let u := (Lp.memLp f).norm
  let v (n : ℕ) := A (cutoffTwo u n)
  let z (n : ℕ) := B (cutoffTwo (Lp.memLp f) n)
  have hMono (n m : ℕ) : ∀ᵐ x ∂μ, n ≤ m → v n x ≤ v m x := by
    by_cases h : n ≤ m
    · apply (hOrd _ _ ?_).mono (fun _ hx _ => hx)
      filter_upwards [cutoffTwo_ae u n, cutoffTwo_ae u m] with x hn hm
      rw [hn, hm]
      by_cases hy : x ∈ spanningSets μ n
      · rw [indicator_of_mem hy, indicator_of_mem (monotone_spanningSets μ h hy)]
      · rw [indicator_of_notMem hy]
        exact indicator_nonneg (fun y _ => norm_nonneg (f y)) x
    · exact Eventually.of_forall fun _ hx => (h hx).elim
  have hV (n : ℕ) : ∀ᵐ x ∂μ, v n x ≤ ‖f‖ := by
    have hIn : ∀ᵐ x ∂μ, ‖cutoffTwo u n x‖ ≤ ‖f‖ := by
      filter_upwards [cutoffTwo_ae u n, essentialBound f] with x hx hy
      rw [hx]
      by_cases h : x ∈ spanningSets μ n
      · simpa only [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hy
      · rw [indicator_of_notMem h, norm_zero]
        exact norm_nonneg _
    exact (hBound ‖f‖₊ _ hIn).mono fun _ hx => (le_abs_self _).trans hx
  have hDiff (n m : ℕ) : ∀ᵐ x ∂μ, n ≤ m → dist (z n x) (z m x) ≤ v m x - v n x := by
    by_cases hnm : n ≤ m
    · let a := cutoffTwo (Lp.memLp f) n
      let b := cutoffTwo (Lp.memLp f) m
      have hD := hDom (b - a)
      rw [cutoffNormSub f hnm, map_sub, map_sub] at hD
      filter_upwards [hD, Lp.coeFn_sub (B b) (B a), Lp.coeFn_sub (v m) (v n)]
        with x hx hb hv _
      change (B b - B a) x = z m x - z n x at hb
      change (v m - v n) x = v m x - v n x at hv
      rw [hb, hv] at hx
      rw [dist_comm, dist_eq_norm]
      exact hx
    · exact Eventually.of_forall fun _ hx => (hnm hx).elim
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => hMono n m,
    ae_all_iff.mpr hV, ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => hDiff n m]
    with x hmx hvx hdx
  have hm : Monotone (fun n => v n x) := fun n m hn => hmx n m hn
  have hb : BddAbove (range fun n => v n x) :=
    ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact hvx n⟩
  have ht := (tendsto_atTop_ciSup hm hb).const_sub (⨆ n, v n x)
  rw [sub_self] at ht
  apply cauchySeq_of_le_tendsto_0' (fun n => (⨆ m, v m x) - v n x) _ ht
  intro n m hn
  exact (hdx n m hn).trans (sub_le_sub_right (le_ciSup hb m) _)

/-- Bounded limits of the actual L² cutoff outputs. -/
private theorem exists_bounded_cutoff_limit
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hOrd : ∀ f h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, A f x ≤ A h x)
    (hBound : ∀ (C : ℝ≥0) (f : Lp ℝ 2 μ), (∀ᵐ x ∂μ, ‖f x‖ ≤ (C : ℝ)) →
      ∀ᵐ x ∂μ, ‖A f x‖ ≤ (C : ℝ))
    (hBoundB : ∀ (C : ℝ≥0) (f : Lp 𝕜 2 μ), (∀ᵐ x ∂μ, ‖f x‖ ≤ (C : ℝ)) →
      ∀ᵐ x ∂μ, ‖B f x‖ ≤ (C : ℝ))
    (hDom : ∀ f : Lp 𝕜 2 μ, ∀ᵐ x ∂μ, ‖B f x‖ ≤
      A ((Lp.memLp f).norm.toLp (fun y => ‖f y‖)) x)
    (f : Lp 𝕜 ∞ μ) :
    ∃ (y : Lp 𝕜 ∞ μ), ‖y‖ ≤ ‖f‖ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (y x)) := by
  classical
  let z (n : ℕ) := B (cutoffTwo (Lp.memLp f) n)
  let y (x : X) : 𝕜 :=
    if h : ∃ k : 𝕜, Tendsto (fun n => z n x) atTop (𝓝 k) then h.choose else 0
  have hc := cutoff_image_cauchy A B hOrd hBound hDom f
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => z n x) atTop (𝓝 (y x)) := by
    filter_upwards [hc] with x hx
    have h : ∃ k : 𝕜, Tendsto (fun n => z n x) atTop (𝓝 k) :=
      cauchySeq_tendsto_of_complete hx
    rw [show y x = h.choose from dite_eq_left h]
    exact h.choose_spec
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (z n)) ht
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖z n x‖ ≤ ‖f‖ :=
    hBoundB ‖f‖₊ _ (cutoffTwo_bound f n)
  have hby : ∀ᵐ x ∂μ, ‖y x‖ ≤ ‖f‖ := by
    filter_upwards [ht, ae_all_iff.mpr hb] with x hx hb
    exact le_of_tendsto ((continuous_norm.tendsto (y x)).comp hx) (Eventually.of_forall hb)
  have hnum : eLpNormEssSup y μ ≤ (‖f‖₊ : ℝ≥0∞) :=
    eLpNormEssSup_le_of_ae_nnnorm_bound hby
  have hmem : MemLp y ∞ μ := by
    rw [memLp_iff, eLpNorm_exponent_top hm]
    exact hnum.trans_lt ENNReal.coe_lt_top
  refine ⟨hmem.toLp y, ?_, ?_⟩
  · rw [Lp.norm_toLp, eLpNorm_exponent_top hm]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hnum).trans_eq rfl
  · filter_upwards [ht, hmem.coeFn_toLp] with x hx hy
    rw [hy]
    exact hx

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Finite exponents and compatibility on common representatives -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The finite extension agrees on any pair of actual shared representatives. -/
private theorem coreMatch
    {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} {A : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ}
    (hA : ∀ (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) p μ),
      (⇑(A (hf.toLp f))) =ᵐ[μ] ⇑(B f))
    (f : Lp 𝕜 p μ) (h : Lp 𝕜 2 μ)
    (he : (⇑f) =ᵐ[μ] ⇑h) : (⇑(A f)) =ᵐ[μ] ⇑(B h) := by
  have hm := (Lp.memLp f).ae_eq he
  have hh : hm.toLp h = f := Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [← hh]
  exact hA h hm

/-- Contractive maps with the same common L² values agree at every finite exponent. -/
private theorem finiteExtensionUnique (hpt : p ≠ ∞)
    {A C : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ} {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    (hA : ∀ (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) p μ),
      (⇑(A (hf.toLp f))) =ᵐ[μ] ⇑(B f))
    (hC : ∀ (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) p μ),
      (⇑(C (hf.toLp f))) =ᵐ[μ] ⇑(B f)) : A = C := by
  apply ContinuousLinearMap.ext
  intro y
  have hd := commonCoreDense μ (𝕜 := 𝕜) p hpt
  refine hd.induction_on y (isClosed_eq A.continuous C.continuous) ?_
  intro f
  change A (f.property.toLp f.val) = C (f.property.toLp f.val)
  exact Lp.ext ((hA f.val f.property).trans (hC f.val f.property).symm)

/-- Agreement of finite extensions at distinct exponents via one simple approximation sequence. -/
private theorem finiteScaleMatch (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    {A : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ} {C : Lp 𝕜 q μ →L[𝕜] Lp 𝕜 q μ}
    (hA : ∀ (f : Lp 𝕜 p μ) (h : Lp 𝕜 2 μ),
      (⇑f) =ᵐ[μ] ⇑h → (⇑(A f)) =ᵐ[μ] ⇑(B h))
    (hC : ∀ (f : Lp 𝕜 q μ) (h : Lp 𝕜 2 μ),
      (⇑f) =ᵐ[μ] ⇑h → (⇑(C f)) =ᵐ[μ] ⇑(B h))
    (f : Lp 𝕜 p μ) (h : Lp 𝕜 q μ)
    (he : (⇑f) =ᵐ[μ] ⇑h) : (⇑(A f)) =ᵐ[μ] ⇑(C h) := by
  have hp : MemLp (⇑f) p μ := Lp.memLp f
  have hq : MemLp (⇑f) q μ := (Lp.memLp h).ae_eq he.symm
  have hm := (Lp.stronglyMeasurable f).measurable
  let s (n : ℕ) := SimpleFunc.approxOn (⇑f) hm (range (⇑f) ∪ {0}) 0 (by simp) n
  let hp' (n : ℕ) : MemLp (⇑(s n)) p μ := SimpleFunc.memLp_approxOn_range hm hp n
  let hq' (n : ℕ) : MemLp (⇑(s n)) q μ := SimpleFunc.memLp_approxOn_range hm hq n
  have h₂ (n : ℕ) : MemLp (⇑(s n)) 2 μ := by
    have h0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    exact (SimpleFunc.memLp_iff_finMeasSupp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mpr
      ((SimpleFunc.memLp_iff_finMeasSupp h0 hpt).mp (hp' n))
  let x (n : ℕ) := (hp' n).toLp (s n)
  let y (n : ℕ) := (hq' n).toLp (s n)
  let z (n : ℕ) := (h₂ n).toLp (s n)
  have hx : Tendsto x atTop (𝓝 f) := by
    rw [← Lp.toLp_coeFn f hp]
    exact SimpleFunc.tendsto_approxOn_range_Lp hpt hm hp
  have hy : Tendsto y atTop (𝓝 h) := by
    rw [← show hq.toLp f = h from Lp.ext (hq.coeFn_toLp.trans he)]
    exact SimpleFunc.tendsto_approxOn_range_Lp hqt hm hq
  have heq (n : ℕ) : (⇑(A (x n))) =ᵐ[μ] ⇑(C (y n)) :=
    (hA _ (z n) ((hp' n).coeFn_toLp.trans (h₂ n).coeFn_toLp.symm)).trans
      (hC _ (z n) ((hq' n).coeFn_toLp.trans (h₂ n).coeFn_toLp.symm)).symm
  have hAx := tendstoInMeasure_of_tendsto_Lp ((A.continuous.tendsto f).comp hx)
  have hCy := tendstoInMeasure_of_tendsto_Lp ((C.continuous.tendsto h).comp hy)
  exact tendstoInMeasure_ae_unique (hAx.congr_left heq) hCy

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # The bounded map and its agreement with finite physical Lp -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {𝕜 : Type*} [RCLike 𝕜]

private theorem cutoff_add (f h : Lp 𝕜 ∞ μ) (n : ℕ) :
    cutoffTwo (Lp.memLp (f + h)) n =
      cutoffTwo (Lp.memLp f) n + cutoffTwo (Lp.memLp h) n := by
  apply Lp.ext
  filter_upwards [cutoffTwo_ae (Lp.memLp (f + h)) n,
    cutoffTwo_ae (Lp.memLp f) n, cutoffTwo_ae (Lp.memLp h) n,
    Lp.coeFn_add f h, Lp.coeFn_add (cutoffTwo (Lp.memLp f) n) (cutoffTwo (Lp.memLp h) n)]
    with x hx hf hh he ha
  rw [hx, ha]
  simp only [Pi.add_apply, hf, hh]
  by_cases hs : x ∈ spanningSets μ n
  · simpa only [indicator_of_mem hs, Pi.add_apply] using he
  · simp [hs]

private theorem cutoff_smul (c : 𝕜) (f : Lp 𝕜 ∞ μ) (n : ℕ) :
    cutoffTwo (Lp.memLp (c • f)) n = c • cutoffTwo (Lp.memLp f) n := by
  apply Lp.ext
  filter_upwards [cutoffTwo_ae (Lp.memLp (c • f)) n, cutoffTwo_ae (Lp.memLp f) n,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (cutoffTwo (Lp.memLp f) n)]
    with x hx hf he ha
  rw [hx, ha]
  change (spanningSets μ n).indicator (⇑(c • f)) x = c • cutoffTwo (Lp.memLp f) n x
  rw [hf]
  by_cases hs : x ∈ spanningSets μ n
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    exact he
  · simp [hs]

/-- A cutoff-limit assignment gives a coefficient-one continuous linear map on physical L∞. -/
private theorem buildBoundedMap (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hB : ∀ f : Lp 𝕜 ∞ μ, ∃ (y : Lp 𝕜 ∞ μ), ‖y‖ ≤ ‖f‖ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (y x))) :
    ∃ C : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 ∞ μ, ‖C‖ ≤ 1 ∧
      ∀ f : Lp 𝕜 ∞ μ, ∀ᵐ x ∂μ,
        Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (C f x)) := by
  classical
  choose y hy ht using hB
  let c : Lp 𝕜 ∞ μ →ₗ[𝕜] Lp 𝕜 ∞ μ :=
    { toFun := y
      map_add' f h := by
        let a (n : ℕ) := B (cutoffTwo (Lp.memLp f) n)
        let b (n : ℕ) := B (cutoffTwo (Lp.memLp h) n)
        have he (n : ℕ) : ∀ᵐ x ∂μ, B (cutoffTwo (Lp.memLp (f + h)) n) x = a n x + b n x := by
          rw [cutoff_add, map_add]
          exact Lp.coeFn_add (a n) (b n)
        apply Lp.ext
        filter_upwards [ht (f + h), ht f, ht h, ae_all_iff.mpr he,
          Lp.coeFn_add (y f) (y h)] with x hx hf hh he hy
        rw [hy]
        exact tendsto_nhds_unique (hx.congr he) (hf.add hh)
      map_smul' d f := by
        let a (n : ℕ) := B (cutoffTwo (Lp.memLp f) n)
        have he (n : ℕ) : ∀ᵐ x ∂μ, B (cutoffTwo (Lp.memLp (d • f)) n) x = d • a n x := by
          rw [cutoff_smul, map_smul]
          exact Lp.coeFn_smul d (a n)
        apply Lp.ext
        filter_upwards [ht (d • f), ht f, ae_all_iff.mpr he, Lp.coeFn_smul d (y f)]
          with x hx hf he hy
        change y (d • f) x = (d • y f) x
        rw [hy]
        exact tendsto_nhds_unique (hx.congr he) (hf.const_smul d) }
  have hnorm (f : Lp 𝕜 ∞ μ) : ‖c f‖ ≤ 1 * ‖f‖ := by
    change ‖y f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact hy f
  let C := c.mkContinuous 1 hnorm
  exact ⟨C, c.mkContinuous_norm_le (by norm_num) hnorm, ht⟩

/-- Cutting off an Lp representative on the physical exhaustion converges for finite p. -/
private theorem cutoff_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {f : X → 𝕜} (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ => (hf.indicator (measurableSet_spanningSets μ n)).toLp
      ((spanningSets μ n).indicator f)) atTop (𝓝 (hf.toLp f)) := by
  let d (n : ℕ) : X → 𝕜 := (spanningSets μ n).indicator f - f
  let r := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hpt
  have hm (n : ℕ) : AEStronglyMeasurable (d n) μ :=
    ((hf.indicator (measurableSet_spanningSets μ n)).sub hf).aestronglyMeasurable
  have hfI : (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ≠ ∞ := by
    intro h
    have hF := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable, h,
      ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / r)] at hF
    exact (lt_irrefl _ hF)
  have hD : Tendsto (fun n => ∫⁻ x, ‖d n x‖ₑ ^ r ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x => ‖d n x‖ₑ ^ r) (f := fun _ => 0) (fun x => ‖f x‖ₑ ^ r)
      (fun n => (hm n).enorm.pow_const r) ?_ hfI ?_
    · simpa only [lintegral_zero] using ht
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ spanningSets μ n
      · simp [d, hx, ENNReal.zero_rpow_of_pos hr0]
      · simp [d, hx]
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_spanningSets μ x] with n hx
      simp [d, hx, ENNReal.zero_rpow_of_pos hr0]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto (0 : ℝ≥0∞)
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / r)] at hpow
  exact (hpow.comp hD).congr fun n =>
    (eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hm n)).symm

/-- An endpoint cutoff map agrees with the original L² map on shared inputs. -/
private theorem boundedMap_coreMatch
    {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} {C : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 ∞ μ}
    (hC : ∀ f : Lp 𝕜 ∞ μ, ∀ᵐ x ∂μ,
      Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (C f x)))
    (f : Lp 𝕜 ∞ μ) (h : Lp 𝕜 2 μ) (he : (⇑f) =ᵐ[μ] ⇑h) :
    (⇑(C f)) =ᵐ[μ] ⇑(B h) := by
  have hm := (Lp.memLp h).ae_eq he.symm
  have h0 : hm.toLp f = h := Lp.ext (hm.coeFn_toLp.trans he)
  have hh := cutoff_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hm
  rw [h0] at hh
  have ht : Tendsto (fun n => cutoffTwo (Lp.memLp f) n) atTop (𝓝 h) := hh
  have hv := tendstoInMeasure_of_tendsto_Lp ((B.continuous.tendsto h).comp ht)
  obtain ⟨ns, hns, ha⟩ := hv.exists_seq_tendsto_ae'
  filter_upwards [ha, hC f] with x hx hc
  exact tendsto_nhds_unique (hc.comp hns) hx

/-- Agreement of a finite extension and the endpoint map on the same physical representative. -/
private theorem boundedMap_scaleMatch {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    {A : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ} {C : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 ∞ μ}
    (hA : ∀ (f : Lp 𝕜 p μ) (h : Lp 𝕜 2 μ), (⇑f) =ᵐ[μ] ⇑h → (⇑(A f)) =ᵐ[μ] ⇑(B h))
    (hC : ∀ f : Lp 𝕜 ∞ μ, ∀ᵐ x ∂μ,
      Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (C f x)))
    (f : Lp 𝕜 ∞ μ) (h : Lp 𝕜 p μ) (he : (⇑f) =ᵐ[μ] ⇑h) :
    (⇑(C f)) =ᵐ[μ] ⇑(A h) := by
  have hm := (Lp.memLp h).ae_eq he.symm
  have h0 : hm.toLp f = h := Lp.ext (hm.coeFn_toLp.trans he)
  let hmn (n : ℕ) := hm.indicator (measurableSet_spanningSets μ n)
  let u (n : ℕ) := (hmn n).toLp ((spanningSets μ n).indicator (⇑f))
  have hh := cutoff_tendsto hp hm
  rw [h0] at hh
  have ht : Tendsto u atTop (𝓝 h) := hh
  have hv := tendstoInMeasure_of_tendsto_Lp ((A.continuous.tendsto h).comp ht)
  have heq (n : ℕ) : (⇑(A (u n))) =ᵐ[μ] ⇑(B (cutoffTwo (Lp.memLp f) n)) :=
    hA _ _ ((hmn n).coeFn_toLp.trans (cutoffTwo_ae (Lp.memLp f) n).symm)
  obtain ⟨ns, hns, ha⟩ := (hv.congr_left heq).exists_seq_tendsto_ae'
  filter_upwards [ha, hC f] with x hx hc
  exact tendsto_nhds_unique (hc.comp hns) hx

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Actual physical pairings, finite-set probes, and the bounded preadjoint -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def scalarPair : 𝕜 →L[ℝ] 𝕜 →L[ℝ] 𝕜 :=
  (ContinuousLinearMap.mul ℝ 𝕜).comp (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap

/-- The conjugate-first physical pairing, real linear in each slot. -/
private def lpInnerPair (hpq : ENNReal.HolderConjugate p q) :
    Lp 𝕜 p μ →L[ℝ] Lp 𝕜 q μ →L[ℝ] 𝕜 :=
  letI : ENNReal.HolderConjugate p q := hpq
  scalarPair.lpPairing μ p q

/-- The continuous pairing is precisely the actual conjugate-first integral. -/
private theorem lpInnerPair_integral (hpq : ENNReal.HolderConjugate p q)
    (f : Lp 𝕜 p μ) (h : Lp 𝕜 q μ) :
    lpInnerPair hpq f h = ∫ x, star (f x) * h x ∂μ := by
  let : ENNReal.HolderConjugate p q := hpq
  change scalarPair.lpPairing μ p q f h = ∫ x, star (f x) * h x ∂μ
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => rfl

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- Every physical Hölder-conjugate pair has an integrable pairing integrand. -/
private theorem lpInnerPair_integrable (hpq : ENNReal.HolderConjugate p q)
    (f : Lp 𝕜 p μ) (h : Lp 𝕜 q μ) : Integrable (fun x => star (f x) * h x) μ := by
  let : ENNReal.HolderConjugate p q := hpq
  exact memLp_one_iff_integrable.mp (scalarPair.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp h))

/-- Pairings across exponents preserve the actual shared representatives. -/
private theorem lpInnerPair_congr {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]
    (hpq : ENNReal.HolderConjugate p q) (hab : ENNReal.HolderConjugate a b)
    {f : Lp 𝕜 p μ} {h : Lp 𝕜 q μ} {u : Lp 𝕜 a μ} {v : Lp 𝕜 b μ}
    (hf : (⇑f) =ᵐ[μ] ⇑u) (hh : (⇑h) =ᵐ[μ] ⇑v) :
    lpInnerPair hpq f h = lpInnerPair hab u v := by
  rw [lpInnerPair_integral, lpInnerPair_integral]
  exact integral_congr_ae (hf.fun_comp star |>.mul hh)

private theorem holderTwoTwo : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := by infer_instance

/-- At exponent two the same pairing is the pinned scalar product. -/
private theorem lpInnerPair_two (f h : Lp 𝕜 2 μ) :
    lpInnerPair holderTwoTwo f h = ⟪f, h⟫_𝕜 := by
  rw [lpInnerPair_integral, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change star (f x) * h x = ⟪f x, h x⟫_𝕜
    exact (RCLike.inner_apply' (f x) (h x)).symm

/-- A coefficient-one indicator of a measurable physical set with finite volume. -/
private def setProbe (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) : Lp 𝕜 p μ :=
  (memLp_indicator_const p hs (1 : 𝕜) (Or.inr hμ)).toLp (s.indicator fun _ => 1)

omit [Fact (1 ≤ p)] in
/-- The finite-set class is represented by its literal indicator. -/
private theorem setProbe_ae {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
    (⇑(setProbe 𝕜 p hs hμ)) =ᵐ[μ] s.indicator (fun _ => (1 : 𝕜)) := MemLp.coeFn_toLp _

/-- Pairing after a finite-set indicator in the first slot is the actual set integral. -/
private theorem lpInnerPair_probe (hpq : ENNReal.HolderConjugate p q) (f : Lp 𝕜 q μ)
    {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ∞) :
    lpInnerPair hpq (setProbe 𝕜 p hs hμ) f = ∫ x in s, f x ∂μ := by
  rw [lpInnerPair_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [setProbe_ae (p := p) (𝕜 := 𝕜) hs hμ] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- The same finite-set integrals separate local representatives over the physical measure. -/
private theorem eq_of_same_local_integrals [SigmaFinite μ]
    (f : Lp 𝕜 p μ) (h : Lp 𝕜 q μ)
    (he : ∀ s : Set X, MeasurableSet s → μ s < ∞ → (∫ x in s, f x ∂μ) = ∫ x in s, h x ∂μ) :
    (⇑f) =ᵐ[μ] ⇑h :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ hμ => integrableOn_Lp_of_measure_ne_top f Fact.out hμ.ne)
    (fun _ _ hμ => integrableOn_Lp_of_measure_ne_top h Fact.out hμ.ne) he

/-- Reversing a physical conjugate-first pairing conjugates its value. -/
private theorem lpInnerPair_star (hpq : ENNReal.HolderConjugate p q)
    (f : Lp 𝕜 p μ) (h : Lp 𝕜 q μ) :
    star (lpInnerPair hpq f h) = lpInnerPair hpq.symm h f := by
  rw [lpInnerPair_integral, lpInnerPair_integral]
  change (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap
    (∫ x, star (f x) * h x ∂μ) = _
  rw [← (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.integral_comp_comm
    (lpInnerPair_integrable hpq f h)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change star (star (f x) * h x) = _
    rw [star_mul, star_star]

/-- L¹ pairings separate physical L∞ classes. -/
private theorem endpoint_separation [SigmaFinite μ] (f h : Lp 𝕜 ∞ μ)
    (he : ∀ k : Lp 𝕜 1 μ, lpInnerPair ENNReal.HolderConjugate.top_one f k =
      lpInnerPair ENNReal.HolderConjugate.top_one h k) : f = h := by
  apply Lp.ext
  apply eq_of_same_local_integrals
  intro s hs hm
  have ht := congrArg star (he (setProbe 𝕜 1 hs hm.ne))
  rw [lpInnerPair_star, lpInnerPair_star, lpInnerPair_probe, lpInnerPair_probe] at ht
  exact ht

/-- The actual bounded extension is the preadjoint dual of the finite L¹ extension. -/
private theorem bounded_preDual [SigmaFinite μ]
    (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (A : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ) (C : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 ∞ μ)
    (hSym : ∀ u v, ⟪B u, v⟫_𝕜 = ⟪u, B v⟫_𝕜)
    (hB : ∀ (c : ℝ≥0) (f : Lp 𝕜 2 μ), (∀ᵐ x ∂μ, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, ‖B f x‖ ≤ (c : ℝ))
    (hA : ∀ (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) 1 μ),
      (⇑(A (hf.toLp f))) =ᵐ[μ] ⇑(B f))
    (hC : ∀ f : Lp 𝕜 ∞ μ, ∀ᵐ x ∂μ,
      Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (C f x)))
    (f : Lp 𝕜 ∞ μ) (h : Lp 𝕜 1 μ) :
    lpInnerPair ENNReal.HolderConjugate.top_one (C f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f (A h) := by
  let P : Lp 𝕜 1 μ → Prop := fun h =>
    lpInnerPair ENNReal.HolderConjugate.top_one (C f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f (A h)
  refine (commonCoreDense μ (𝕜 := 𝕜) 1 (by simp)).induction_on (p := P) h
    (isClosed_eq (lpInnerPair ENNReal.HolderConjugate.top_one (C f)).continuous
      ((lpInnerPair ENNReal.HolderConjugate.top_one f).continuous.comp A.continuous)) ?_
  intro v
  let g : Lp 𝕜 1 μ := v.property.toLp v.val
  change lpInnerPair ENNReal.HolderConjugate.top_one (C f) g =
    lpInnerPair ENNReal.HolderConjugate.top_one f (A g)
  let z (n : ℕ) := cutoffTwo (Lp.memLp f) n
  have hz (n : ℕ) : ∀ᵐ x ∂μ, ‖z n x‖ ≤ ‖f‖ := by
    filter_upwards [cutoffTwo_ae (Lp.memLp f) n, essentialBound f] with x hx hy
    rw [hx]
    by_cases hs : x ∈ spanningSets μ n
    · rw [indicator_of_mem hs]
      exact hy
    · rw [indicator_of_notMem hs, norm_zero]
      exact norm_nonneg _
  have hBz (n : ℕ) : ∀ᵐ x ∂μ, ‖B (z n) x‖ ≤ ‖f‖ := hB ‖f‖₊ (z n) (hz n)
  have ht1 : Tendsto (fun n => ∫ x, star (B (z n) x) * g x ∂μ)
      atTop (𝓝 (∫ x, star (C f x) * g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f‖ * ‖g x‖)
      (fun n => (Lp.aestronglyMeasurable (B (z n))).star.mul (Lp.aestronglyMeasurable g))
      (((memLp_one_iff_integrable.mp (Lp.memLp g)).norm).const_mul _)
    · intro n
      filter_upwards [hBz n] with x hx
      change ‖star (B (z n) x) * g x‖ ≤ ‖f‖ * ‖g x‖
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · filter_upwards [hC f] with x hx
      exact ((continuous_star.tendsto _).comp hx).mul_const _
  have hzlim : ∀ᵐ x ∂μ, Tendsto (fun n => z n x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_all_iff.mpr fun n => cutoffTwo_ae (Lp.memLp f) n] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets μ x] with n hn
    exact ((hx n).trans (indicator_of_mem hn _)).symm
  have ht2 : Tendsto (fun n => ∫ x, star (z n x) * A g x ∂μ)
      atTop (𝓝 (∫ x, star (f x) * A g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f‖ * ‖A g x‖)
      (fun n => (Lp.aestronglyMeasurable (z n)).star.mul (Lp.aestronglyMeasurable (A g)))
      (((memLp_one_iff_integrable.mp (Lp.memLp (A g))).norm).const_mul _)
    · intro n
      filter_upwards [hz n] with x hx
      change ‖star (z n x) * A g x‖ ≤ ‖f‖ * ‖A g x‖
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · filter_upwards [hzlim] with x hx
      exact ((continuous_star.tendsto _).comp hx).mul_const _
  have he (n : ℕ) : (∫ x, star (B (z n) x) * g x ∂μ) =
      ∫ x, star (z n x) * A g x ∂μ := calc
    _ = ⟪B (z n), v.val⟫_𝕜 := by
      rw [← lpInnerPair_two, lpInnerPair_integral]
      exact integral_congr_ae (EventuallyEq.rfl.mul v.property.coeFn_toLp)
    _ = ⟪z n, B v.val⟫_𝕜 := hSym (z n) v.val
    _ = _ := by
      rw [← lpInnerPair_two, lpInnerPair_integral]
      exact integral_congr_ae (EventuallyEq.rfl.mul (hA v.val v.property).symm)
  rw [lpInnerPair_integral, lpInnerPair_integral]
  exact tendsto_nhds_unique (ht1.congr he) ht2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # A single bounded physical operator on every exponent -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- A map on the whole physical scale, tied to one fixed L² operator by common values. -/
private structure ScaleMap (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) where
  /-- The map at each actual exponent. -/
  atExponent (p : Exponent) : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ
  /-- The coefficient-one bound. -/
  bound (p : Exponent) : ‖atExponent p‖ ≤ 1
  /-- The actual common L² values. -/
  core (p : Exponent) (f : Lp 𝕜 p.1 μ) (h : Lp 𝕜 2 μ) :
    (⇑f) =ᵐ[μ] ⇑h → (⇑(atExponent p f)) =ᵐ[μ] ⇑(B h)
  /-- Agreement on the same almost-everywhere values across exponents. -/
  scale (p q : Exponent) (f : Lp 𝕜 p.1 μ) (h : Lp 𝕜 q.1 μ) :
    (⇑f) =ᵐ[μ] ⇑h → (⇑(atExponent p f)) =ᵐ[μ] ⇑(atExponent q h)
  /-- The bounded endpoint is constructed by the physical cutoff limit. -/
  boundedLimit (f : Lp 𝕜 ∞ μ) : ∀ᵐ x ∂μ,
    Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (atExponent infinity f x))

private theorem val_infinity (p : Exponent) : p.1 = ∞ ↔ p = infinity :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Construct the coupled finite and bounded extension of a given L² operator. -/
private def makeScaleMap (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hfinite : ∀ p : Exponent, p.1 ≠ ∞ → ∀ (f : Lp 𝕜 2 μ), MemLp (⇑f) p.1 μ →
      eLpNorm (⇑(B f)) p.1 μ ≤ eLpNorm (⇑f) p.1 μ)
    (hbounded : ∃ C : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 ∞ μ, ‖C‖ ≤ 1 ∧
      ∀ f : Lp 𝕜 ∞ μ, ∀ᵐ x ∂μ,
        Tendsto (fun n => B (cutoffTwo (Lp.memLp f) n) x) atTop (𝓝 (C f x))) :
    ScaleMap B := by
  classical
  let C := hbounded.choose
  have hC := hbounded.choose_spec
  have hA (p : Exponent) (hp : p ≠ infinity) :
      ∃ D : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ, ‖D‖ ≤ 1 ∧
        ∀ (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) p.1 μ),
          (⇑(D (hf.toLp f))) =ᵐ[μ] ⇑(B f) :=
    (extendFromCommonCore μ p.1 ((val_infinity p).not.mpr hp) B
      (hfinite p ((val_infinity p).not.mpr hp))).exists
  let D (p : Exponent) : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ :=
    if hp : p = infinity then hp.symm ▸ C else (hA p hp).choose
  have hi : D infinity = C := dite_eq_left rfl
  have hd (p : Exponent) (hp : p ≠ infinity) : D p = (hA p hp).choose := dite_eq_right hp
  have hb (p : Exponent) : ‖D p‖ ≤ 1 := by
    by_cases hp : p = infinity
    · subst p
      exact hi.symm ▸ hC.1
    · rw [hd p hp]
      exact (hA p hp).choose_spec.1
  have hcore (p : Exponent) (f : Lp 𝕜 p.1 μ) (h : Lp 𝕜 2 μ)
      (he : (⇑f) =ᵐ[μ] ⇑h) : (⇑(D p f)) =ᵐ[μ] ⇑(B h) := by
    by_cases hp : p = infinity
    · subst p
      rw [hi]
      exact boundedMap_coreMatch hC.2 f h he
    · rw [hd p hp]
      exact coreMatch (hA p hp).choose_spec.2 f h he
  have hscale (p q : Exponent) (f : Lp 𝕜 p.1 μ) (h : Lp 𝕜 q.1 μ)
      (he : (⇑f) =ᵐ[μ] ⇑h) : (⇑(D p f)) =ᵐ[μ] ⇑(D q h) := by
    by_cases hp : p = infinity
    · subst p
      by_cases hq : q = infinity
      · subst q
        rw [Lp.ext he]
      · exact hi.symm ▸ boundedMap_scaleMatch ((val_infinity q).not.mpr hq)
          (hcore q) hC.2 f h he
    · by_cases hq : q = infinity
      · subst q
        rw [hi]
        exact (boundedMap_scaleMatch ((val_infinity p).not.mpr hp) (hcore p)
          hC.2 h f he.symm).symm
      · exact finiteScaleMatch ((val_infinity p).not.mpr hp) ((val_infinity q).not.mpr hq)
          (hcore p) (hcore q) f h he
  exact ⟨D, hb, hcore, hscale, hi.symm ▸ hC.2⟩

/-- At any finite exponent the common values determine the map on the full space. -/
private theorem scaleMap_finiteUnique {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ}
    (A : ScaleMap B) (p : Exponent) (hp : p.1 ≠ ∞)
    (C : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ)
    (hC : ∀ (f : Lp 𝕜 p.1 μ) (h : Lp 𝕜 2 μ), (⇑f) =ᵐ[μ] ⇑h →
      (⇑(C f)) =ᵐ[μ] ⇑(B h)) : C = A.atExponent p := by
  apply finiteExtensionUnique hp
  · exact fun f hf => hC _ f hf.coeFn_toLp
  · exact fun f hf => A.core p _ f hf.coeFn_toLp

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # The normalized Laplace formula on the canonical physical L² space -/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

/-- An exponential weight makes an actual continuous bounded orbit Bochner integrable. -/
private theorem integrable_exp_orbit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℝ → V) (hv : Continuous v) (C : ℝ) (hC : ∀ t, ‖v t‖ ≤ C)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => Real.exp (-r * t) • v t) (Ioi (0 : ℝ)) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) (0 : ℝ)).const_mul C
  apply hi.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    hv).aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    change ‖Real.exp (-r * t) • v t‖ ≤ C * Real.exp (-r * t)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le

private theorem tendsto_exp_orbit_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℝ → V) (C : ℝ) (hC : ∀ t, ‖v t‖ ≤ C) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => Real.exp (-r * t) • v t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have h := he.mul_const C
  rw [zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun _ => norm_nonneg _
  · intro t
    change ‖Real.exp (-r * t) • v t‖ ≤ Real.exp (-r * t) * C
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le

open DifferentialGeometry
open ComplexScalar ScalarOrder
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat continuous_heat)
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Physical scalar classes use the original Borel measurable space. -/
local instance laplaceMeasurableSpace : MeasurableSpace M := borel M

/-- The original topology supplies the physical Borel space. -/
local instance laplaceBorelSpace : BorelSpace M := ⟨rfl⟩

private def laplaceImage (g : SmoothRiemannianMetric I M) (f : RealL2 g) :
    scalarRelativeL2Domain g univ :=
  ⟨f, by simp only [scalarRelativeL2Domain_univ, Submodule.mem_top]⟩

private theorem laplaceHeatImage (g : SmoothRiemannianMetric I M) (t : NNReal) (f : RealL2 g) :
    heat g t f = (scalarRelativeL2Evolution g univ t (laplaceImage g f) : RealL2 g) := by
  have hp : (scalarRelativeL2Domain g univ).orthogonalProjectionOnto f = laplaceImage g f :=
    (scalarRelativeL2Domain g univ).orthogonalProjectionOnto_mem_subspace_eq_self
      (laplaceImage g f)
  simp only [heat, ContinuousLinearMap.comp_apply, hp]
  rfl

/-- The actual normalized real resolvent is the exponentially weighted physical L² orbit. -/
private theorem realLaplaceTwo (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r)
    (f : RealL2 g) :
    let k : ℝ → RealL2 g := fun t => (r * Real.exp (-r * t)) • heat g (Real.toNNReal t) f
    IntegrableOn k (Ioi (0 : ℝ)) ∧ normalizedResolvent g r hr f = ∫ t in Ioi (0 : ℝ), k t := by
  intro k
  let Q := scalarRelativeFormDomain g univ
  let K := scalarRelativeL2Domain g univ
  let F := scalarRelativeToL2 g univ
  let Z := scalarRelativeL2Evolution g univ
  let a : Q := scalarRelativeVariationalSolution g univ r hr f
  let w : K := F a
  let y : K := laplaceImage g f
  let z (v : K) (t : ℝ) := Z (Real.toNNReal t) v
  let P : K →L[ℝ] RealL2 g := K.subtypeL
  have hPa : P w = scalarResolvent g r hr f := by
    change scalarRelativeResolvent g univ r hr f = scalarResolvent g r hr f
    rw [scalarRelativeResolvent_univ]
  have hDomain (b : Q) : scalarMinimalEnergy g a b = -⟪r • w - y, F b⟫_ℝ := by
    have hs := scalarRelativeVariationalSolution_spec g univ r hr f b
    rw [inner_sub_left, real_inner_smul_left]
    change _ = -(r * ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ -
      ⟪f, scalarH1ToL2 g b⟫_ℝ)
    linarith
  have hDer := ((scalarRelativeCanonicalHeatIdentification g univ).2.2.1 a
    (r • w - y) hDomain).2.1
  have hzC (v : K) : Continuous (z v) :=
    (continuous_scalarRelativeL2Evolution g univ v).comp continuous_real_toNNReal
  have hzB (v : K) (t : ℝ) : ‖z v t‖ ≤ ‖v‖ := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg v) (norm_scalarRelativeL2Evolution_le g univ _))
  let G (t : ℝ) := Real.exp (-r * t) • z w t
  let V (t : ℝ) := Real.exp (-r * t) • z y t
  have hG : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (hzC w)
  have hV : IntegrableOn V (Ioi (0 : ℝ)) := integrable_exp_orbit _ (hzC y) ‖y‖ (hzB y) hr
  have hdecay : Tendsto G atTop (𝓝 0) := tendsto_exp_orbit_zero _ _ (hzB w) hr
  have hG0 : G 0 = w := by
    simp [G, z, Z, scalarRelativeL2Evolution_zero]
  have hGder (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt G (-V t) t := by
    have hd : HasDerivAt (z w) (Z (Real.toNNReal t) (r • w - y)) t := hDer t ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (-r * s))
        (Real.exp (-r * t) * -r) t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (-r)).exp)
    refine (he.smul hd).congr_deriv ?_
    change Real.exp (-r * t) • Z (Real.toNNReal t) (r • w - y) +
      (Real.exp (-r * t) * -r) • z w t = -(Real.exp (-r * t) • z y t)
    rw [map_sub, map_smul, smul_sub, smul_smul]
    change (Real.exp (-r * t) * r) • z w t - Real.exp (-r * t) • z y t +
      (Real.exp (-r * t) * -r) • z w t = -(Real.exp (-r * t) • z y t)
    rw [mul_neg, neg_smul]
    abel
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    hG.continuousAt.continuousWithinAt hGder hV.neg hdecay
  rw [integral_neg, zero_sub, hG0, neg_inj] at hI
  have hk (t : ℝ) : k t = r • P (V t) := by
    change (r * Real.exp (-r * t)) • heat g (Real.toNNReal t) f =
      r • P (Real.exp (-r * t) • z y t)
    rw [laplaceHeatImage, map_smul, smul_smul]
    rfl
  have hPV : IntegrableOn (fun t => P (V t)) (Ioi (0 : ℝ)) := P.integrable_comp hV
  refine ⟨?_, ?_⟩
  · rw [show k = fun t => r • P (V t) from funext hk]
    exact hPV.smul r
  · rw [show k = fun t => r • P (V t) from funext hk, integral_smul]
    have hPC : (∫ t in Ioi (0 : ℝ), P (V t)) = P (∫ t in Ioi (0 : ℝ), V t) :=
      P.integral_comp_comm hV
    rw [hPC, hI, hPa]
    rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # The Bochner normalized Laplace formula throughout the physical scale -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {V : Type*} [NormedAddCommGroup V]
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ 𝕜 V]

private def rateKernel (r t : ℝ) : ℝ := r * Real.exp (-r * t)

private theorem rateKernel_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ rateKernel r t :=
  mul_nonneg hr.le (Real.exp_pos _).le

private theorem rateKernel_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (rateKernel r) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0).const_mul r

omit [IsScalarTower ℝ 𝕜 V] in
/-- Normalized exponential weighting is Bochner integrable on a bounded continuous orbit. -/
private theorem integrable_weightedOrbit
    (T : NNReal → V →L[𝕜] V) (hT : ∀ t, ‖T t‖ ≤ 1)
    (hc : ∀ f : V, Continuous (fun t => T t f))
    (r : ℝ) (hr : 0 < r) (f : V) :
    IntegrableOn (fun t : ℝ => (r * Real.exp (-r * t)) • T (Real.toNNReal t) f) (Ioi (0 : ℝ)) := by
  have hv : ∀ t : ℝ, ‖T (Real.toNNReal t) f‖ ≤ ‖f‖ := fun t =>
    ((T (Real.toNNReal t)).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) (hT _))
  have hi := integrable_exp_orbit _ ((hc f).comp continuous_real_toNNReal) ‖f‖ hv hr
  have he : (fun t : ℝ => (r * Real.exp (-r * t)) • T (Real.toNNReal t) f) =
      r • (fun t : ℝ => Real.exp (-r * t) • T (Real.toNNReal t) f) := by
    funext t
    exact mul_smul r _ _
  rw [he]
  exact hi.smul r

variable [CompleteSpace V]

/-- The normalized weighted Bochner integral as a continuous linear map on the same carrier. -/
private def weightedOrbitMap (T : NNReal → V →L[𝕜] V) (hT : ∀ t, ‖T t‖ ≤ 1)
    (hc : ∀ f : V, Continuous (fun t => T t f))
    (r : ℝ) (hr : 0 < r) : V →L[𝕜] V := by
  let J (f : V) := ∫ t in Ioi (0 : ℝ), rateKernel r t • T (Real.toNNReal t) f
  let I (f : V) : IntegrableOn (fun t : ℝ => rateKernel r t • T (Real.toNNReal t) f) (Ioi 0) :=
    integrable_weightedOrbit T hT hc r hr f
  let L : V →ₗ[𝕜] V :=
    { toFun := J
      map_add' f h := by
        simp only [J, map_add, smul_add]
        exact integral_add (I f) (I h)
      map_smul' a f := by
        have he : (fun t : ℝ => rateKernel r t • T (Real.toNNReal t) (a • f)) =
            a • (fun t : ℝ => rateKernel r t • T (Real.toNNReal t) f) := by
          funext t
          change rateKernel r t • T (Real.toNNReal t) (a • f) =
            a • (rateKernel r t • T (Real.toNNReal t) f)
          rw [map_smul]
          exact smul_comm _ _ _
        simp only [J, he, RingHom.id_apply]
        exact integral_smul a _ }
  refine L.mkContinuous (∫ t in Ioi (0 : ℝ), rateKernel r t) ?_
  intro f
  change ‖J f‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  apply integral_mono_ae (I f).norm ((rateKernel_integrable hr).mul_const ‖f‖)
  exact Eventually.of_forall fun t => by
    change ‖rateKernel r t • T (Real.toNNReal t) f‖ ≤ rateKernel r t * ‖f‖
    rw [norm_smul, Real.norm_of_nonneg (rateKernel_nonneg hr t)]
    exact mul_le_mul_of_nonneg_left
      (((T (Real.toNNReal t)).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) (hT _)))
      (rateKernel_nonneg hr t)

omit [CompleteSpace V] in
/-- The actual continuous linear weighted orbit map evaluates to the original Bochner integral. -/
private theorem weightedOrbitMap_apply (T : NNReal → V →L[𝕜] V) (hT : ∀ t, ‖T t‖ ≤ 1)
    (hc : ∀ f : V, Continuous (fun t => T t f))
    (r : ℝ) (hr : 0 < r) (f : V) :
    weightedOrbitMap T hT hc r hr f =
      ∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) • T (Real.toNNReal t) f := rfl

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

local notation "L₂" => Lp 𝕜 2 μ

/-- The Bochner formula on the original L² extends to all finite exponents. -/
private theorem finiteScale_laplace
    (H₂ : NNReal → L₂ →L[𝕜] L₂) (H : ∀ t, ScaleMap (H₂ t))
    (hH₂ : ∀ t, ‖H₂ t‖ ≤ 1) (hC₂ : ∀ f, Continuous (fun t => H₂ t f))
    (R₂ : L₂ →L[𝕜] L₂) (R : ScaleMap R₂)
    (p : Exponent) (hp : p.1 ≠ ∞)
    (hCp : ∀ f, Continuous (fun t => (H t).atExponent p f))
    (r : ℝ) (hr : 0 < r)
    (hL₂ : ∀ f, R₂ f = weightedOrbitMap H₂ hH₂ hC₂ r hr f)
    (f : Lp 𝕜 p.1 μ) :
    IntegrableOn (fun t : ℝ => rateKernel r t • (H (Real.toNNReal t)).atExponent p f)
      (Ioi (0 : ℝ)) ∧ R.atExponent p f =
      ∫ t in Ioi (0 : ℝ), rateKernel r t • (H (Real.toNNReal t)).atExponent p f := by
  let T (t : NNReal) := (H t).atExponent p
  have hT : ∀ t, ‖T t‖ ≤ 1 := fun t => (H t).bound p
  let J := weightedOrbitMap T hT hCp r hr
  have hJ : J = R.atExponent p := by
    apply scaleMap_finiteUnique R p hp
    intro u v huv
    apply eq_of_same_local_integrals
    intro s hs hm
    let q := ENNReal.conjExponent p.1
    let hqp : ENNReal.HolderConjugate q p.1 := (ENNReal.HolderConjugate.conjExponent p.2).symm
    let : Fact (1 ≤ q) := ⟨by
      let : ENNReal.HolderConjugate q p.1 := hqp
      exact ENNReal.HolderConjugate.one_le q p.1⟩
    let h22 : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := inferInstance
    let e := setProbe 𝕜 q hs hm.ne
    let e₂ := setProbe 𝕜 2 hs hm.ne
    let P := lpInnerPair hqp e
    let P₂ := lpInnerPair h22 e₂
    let k (t : ℝ) := rateKernel r t • T (Real.toNNReal t) u
    let k₂ (t : ℝ) := rateKernel r t • H₂ (Real.toNNReal t) v
    have hk : IntegrableOn k (Ioi (0 : ℝ)) := integrable_weightedOrbit T hT hCp r hr u
    have hk₂ : IntegrableOn k₂ (Ioi (0 : ℝ)) := integrable_weightedOrbit H₂ hH₂ hC₂ r hr v
    have he : (⇑e) =ᵐ[μ] ⇑e₂ := (setProbe_ae hs hm.ne).trans (setProbe_ae hs hm.ne).symm
    have hPair (t : ℝ) : P (k t) = P₂ (k₂ t) := by
      change P (rateKernel r t • T (Real.toNNReal t) u) =
        P₂ (rateKernel r t • H₂ (Real.toNNReal t) v)
      rw [map_smul, map_smul]
      exact congrArg (fun z : 𝕜 => rateKernel r t • z)
        (lpInnerPair_congr hqp h22 he ((H (Real.toNNReal t)).core _ u v huv))
    calc
      (∫ x in s, J u x ∂μ) = P (J u) := (lpInnerPair_probe hqp (J u) hs hm.ne).symm
      _ = ∫ t in Ioi (0 : ℝ), P (k t) := (P.integral_comp_comm hk).symm
      _ = ∫ t in Ioi (0 : ℝ), P₂ (k₂ t) := integral_congr_ae (Eventually.of_forall hPair)
      _ = P₂ (R₂ v) := by
        rw [P₂.integral_comp_comm hk₂, hL₂ v]
        rfl
      _ = ∫ x in s, R₂ v x ∂μ := lpInnerPair_probe h22 _ hs hm.ne
  exact ⟨integrable_weightedOrbit T hT hCp r hr f,
    congrArg (fun J : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ => J f) hJ.symm⟩

/-- The bounded endpoint has the Laplace formula after pairing with every actual L¹ datum. -/
private theorem boundedScale_laplace
    (H₂ : NNReal → L₂ →L[𝕜] L₂) (H : ∀ t, ScaleMap (H₂ t))
    (R₂ : L₂ →L[𝕜] L₂) (R : ScaleMap R₂)
    (hH : ∀ t f h, lpInnerPair ENNReal.HolderConjugate.top_one ((H t).atExponent infinity f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f ((H t).atExponent one h))
    (hR : ∀ f h, lpInnerPair ENNReal.HolderConjugate.top_one (R.atExponent infinity f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f (R.atExponent one h))
    (r : ℝ)
    (hL : ∀ h : Lp 𝕜 one.1 μ,
      let v : ℝ → Lp 𝕜 one.1 μ := fun t => rateKernel r t • (H (Real.toNNReal t)).atExponent one h
      IntegrableOn v (Ioi (0 : ℝ)) ∧ R.atExponent one h = ∫ t in Ioi (0 : ℝ), v t)
    (f : Lp 𝕜 infinity.1 μ) (h : Lp 𝕜 one.1 μ) :
    let k : ℝ → 𝕜 := fun t => rateKernel r t •
      lpInnerPair ENNReal.HolderConjugate.top_one ((H (Real.toNNReal t)).atExponent infinity f) h
    IntegrableOn k (Ioi (0 : ℝ)) ∧
      lpInnerPair ENNReal.HolderConjugate.top_one (R.atExponent infinity f) h =
        ∫ t in Ioi (0 : ℝ), k t := by
  intro k
  let P := lpInnerPair ENNReal.HolderConjugate.top_one f
  let v (t : ℝ) := rateKernel r t • (H (Real.toNNReal t)).atExponent one h
  have he (t : ℝ) : k t = P (v t) := by
    change rateKernel r t • _ = P (rateKernel r t • _)
    exact (congrArg (fun z : 𝕜 => rateKernel r t • z) (hH (Real.toNNReal t) f h)).trans
      (P.map_smul _ _).symm
  rw [show k = fun t => P (v t) from funext he]
  refine ⟨P.integrable_comp (hL h).1, ?_⟩
  exact (hR f h).trans ((congrArg P (hL h).2).trans (P.integral_comp_comm (hL h).1).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Physical-scale identities obtained from the common core and the preadjoint -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {𝕜 : Type*} [RCLike 𝕜]

local notation "L₂" => Lp 𝕜 2 μ

/-- Actual physical finite-exponent duality is determined on the common L² core. -/
private theorem finiteScale_duality {B : L₂ →L[𝕜] L₂} (A : ScaleMap B)
    (hSym : ∀ u v, ⟪B u, v⟫_𝕜 = ⟪u, B v⟫_𝕜)
    (p q : Exponent) (hp : p.1 ≠ ∞) (hq : q.1 ≠ ∞)
    (hpq : ENNReal.HolderConjugate p.1 q.1) (u : Lp 𝕜 p.1 μ) (v : Lp 𝕜 q.1 μ) :
    lpInnerPair hpq (A.atExponent p u) v = lpInnerPair hpq u (A.atExponent q v) := by
  let P : Lp 𝕜 p.1 μ → Lp 𝕜 q.1 μ → Prop := fun u v =>
    lpInnerPair hpq (A.atExponent p u) v = lpInnerPair hpq u (A.atExponent q v)
  have hC₁ : Continuous (fun z : Lp 𝕜 p.1 μ × Lp 𝕜 q.1 μ =>
      lpInnerPair hpq (A.atExponent p z.1) z.2) :=
    ((lpInnerPair hpq).continuous.comp ((A.atExponent p).continuous.comp continuous_fst)).clm_apply
      continuous_snd
  have hC₂ : Continuous (fun z : Lp 𝕜 p.1 μ × Lp 𝕜 q.1 μ =>
      lpInnerPair hpq z.1 (A.atExponent q z.2)) :=
    ((lpInnerPair hpq).continuous.comp continuous_fst).clm_apply
      ((A.atExponent q).continuous.comp continuous_snd)
  refine ((commonCoreDense μ (𝕜 := 𝕜) p.1 hp).prodMap
    (commonCoreDense μ (𝕜 := 𝕜) q.1 hq)).induction_on (p := fun z => P z.1 z.2)
      (u, v) (isClosed_eq hC₁ hC₂) ?_
  rintro ⟨a, b⟩
  let f : Lp 𝕜 p.1 μ := a.property.toLp a.val
  let h : Lp 𝕜 q.1 μ := b.property.toLp b.val
  have hf : (⇑f) =ᵐ[μ] ⇑a.val := a.property.coeFn_toLp
  have hh : (⇑h) =ᵐ[μ] ⇑b.val := b.property.coeFn_toLp
  have h₂ : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := by infer_instance
  change lpInnerPair hpq (A.atExponent p f) h = lpInnerPair hpq f (A.atExponent q h)
  rw [lpInnerPair_congr hpq h₂ (A.core p f _ hf) hh, lpInnerPair_congr hpq h₂ hf (A.core q h _ hh),
    lpInnerPair_two, lpInnerPair_two]
  exact hSym _ _

/-- The bounded physical extension has the actual L¹ preadjoint. -/
private theorem scaleMap_preDual {B : L₂ →L[𝕜] L₂} (A : ScaleMap B)
    (hSym : ∀ u v, ⟪B u, v⟫_𝕜 = ⟪u, B v⟫_𝕜)
    (hB : ∀ (c : NNReal) (f : L₂), (∀ᵐ x ∂μ, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, ‖B f x‖ ≤ (c : ℝ))
    (f : Lp 𝕜 infinity.1 μ) (h : Lp 𝕜 one.1 μ) :
    lpInnerPair ENNReal.HolderConjugate.top_one (A.atExponent infinity f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f (A.atExponent one h) :=
  bounded_preDual B (A.atExponent one) (A.atExponent infinity) hSym hB
    (fun u hu => A.core one _ u hu.coeFn_toLp) A.boundedLimit f h

private theorem eq_one_of_infty_holder (p : Exponent)
    (hp : ENNReal.HolderConjugate ∞ p.1) : p = one := by
  let : ENNReal.HolderConjugate ∞ p.1 := hp
  let : ENNReal.HolderConjugate ∞ (1 : ℝ≥0∞) := ENNReal.HolderConjugate.top_one
  exact Subtype.ext (ENNReal.HolderConjugate.unique ∞ p.1 1)

/-- Full Hölder duality follows by the common finite part and the actual L¹ preadjoint. -/
private theorem scaleMap_duality {B : L₂ →L[𝕜] L₂} (A : ScaleMap B)
    (hSym : ∀ u v, ⟪B u, v⟫_𝕜 = ⟪u, B v⟫_𝕜)
    (hB : ∀ (c : NNReal) (f : L₂), (∀ᵐ x ∂μ, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, ‖B f x‖ ≤ (c : ℝ))
    (p q : Exponent) (hpq : ENNReal.HolderConjugate p.1 q.1)
    (u : Lp 𝕜 p.1 μ) (v : Lp 𝕜 q.1 μ) :
    lpInnerPair hpq (A.atExponent p u) v = lpInnerPair hpq u (A.atExponent q v) := by
  by_cases hp : p.1 = ∞
  · have hp' : p = infinity := Subtype.ext hp
    subst p
    have hq := eq_one_of_infty_holder q hpq
    subst q
    exact scaleMap_preDual A hSym hB u v
  by_cases hq : q.1 = ∞
  · have hq' : q = infinity := Subtype.ext hq
    subst q
    have hq' := eq_one_of_infty_holder p hpq.symm
    subst p
    have he := congrArg star (scaleMap_preDual A hSym hB v u)
    have h₁ := lpInnerPair_star (p := infinity.1) (q := one.1)
      ENNReal.HolderConjugate.top_one (A.atExponent infinity v) u
    have h₂ := lpInnerPair_star (p := infinity.1) (q := one.1)
      ENNReal.HolderConjugate.top_one v (A.atExponent one u)
    exact h₂.symm.trans (he.symm.trans h₁)
  exact finiteScale_duality A hSym p q hp hq hpq u v

/-- Finite-exponent compositions are fixed by composition of the actual L² operators. -/
private theorem scaleMap_comp_finite {B D F : L₂ →L[𝕜] L₂}
    (A : ScaleMap B) (C : ScaleMap D) (S : ScaleMap F)
    (hF : ∀ f, F f = B (D f)) (p : Exponent) (hp : p.1 ≠ ∞) :
    (A.atExponent p).comp (C.atExponent p) = S.atExponent p := by
  apply scaleMap_finiteUnique S p hp
  intro f h he
  rw [ContinuousLinearMap.comp_apply, hF]
  exact A.core p _ _ (C.core p f h he)

/-- The physical identity follows from the actual L² identity and L¹ separation. -/
private theorem scaleMap_id {B : L₂ →L[𝕜] L₂}
    (A : ScaleMap B) (h : ∀ f, B f = f)
    (hDual : ∀ (f : Lp 𝕜 infinity.1 μ) (k : Lp 𝕜 one.1 μ),
      lpInnerPair ENNReal.HolderConjugate.top_one (A.atExponent infinity f) k =
        lpInnerPair ENNReal.HolderConjugate.top_one f (A.atExponent one k))
    (p : Exponent) (f : Lp 𝕜 p.1 μ) : A.atExponent p f = f := by
  have hFin (p : Exponent) (hp : p.1 ≠ ∞) : ContinuousLinearMap.id 𝕜 _ = A.atExponent p :=
    scaleMap_finiteUnique A p hp _ (fun f v he => by rw [h]; exact he)
  by_cases hp : p.1 = ∞
  · have hpi : p = infinity := Subtype.ext hp
    subst p
    apply endpoint_separation
    intro k
    exact (hDual f k).trans (congrArg (lpInnerPair ENNReal.HolderConjugate.top_one f)
      (congrArg (fun A : Lp 𝕜 one.1 μ →L[𝕜] Lp 𝕜 one.1 μ => A k)
        (hFin one (by simp [one])).symm))
  · rw [← hFin p hp, ContinuousLinearMap.id_apply]

/-- The bounded compositions are fixed by the reversed L¹ compositions. -/
private theorem scaleMap_comp_top {B D F : L₂ →L[𝕜] L₂}
    (A : ScaleMap B) (C : ScaleMap D) (S : ScaleMap F)
    (hF : ∀ f, F f = D (B f))
    (hA : ∀ f k, lpInnerPair ENNReal.HolderConjugate.top_one (A.atExponent infinity f) k =
      lpInnerPair ENNReal.HolderConjugate.top_one f (A.atExponent one k))
    (hC : ∀ f k, lpInnerPair ENNReal.HolderConjugate.top_one (C.atExponent infinity f) k =
      lpInnerPair ENNReal.HolderConjugate.top_one f (C.atExponent one k))
    (hS : ∀ f k, lpInnerPair ENNReal.HolderConjugate.top_one (S.atExponent infinity f) k =
      lpInnerPair ENNReal.HolderConjugate.top_one f (S.atExponent one k))
    (f : Lp 𝕜 infinity.1 μ) :
    A.atExponent infinity (C.atExponent infinity f) = S.atExponent infinity f := by
  apply endpoint_separation
  intro k
  have h1 := scaleMap_comp_finite C A S hF one (by simp [one])
  calc
    _ = lpInnerPair ENNReal.HolderConjugate.top_one (C.atExponent infinity f)
        (A.atExponent one k) := hA _ _
    _ = lpInnerPair ENNReal.HolderConjugate.top_one f (C.atExponent one (A.atExponent one k)) :=
      hC _ _
    _ = lpInnerPair ENNReal.HolderConjugate.top_one f (S.atExponent one k) :=
      congrArg (lpInnerPair ENNReal.HolderConjugate.top_one f)
        (congrArg (fun D : Lp 𝕜 one.1 μ →L[𝕜] Lp 𝕜 one.1 μ => D k) h1)
    _ = _ := (hS f k).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Transferring pointwise modulus and components to the entire scale -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {𝕜 : Type*} [RCLike 𝕜] {𝕝 : Type*} [RCLike 𝕝]

/-- The modulus of an actual Lp class in the real physical space at the same exponent. -/
private abbrev lpModulus {p : ℝ≥0∞} (f : Lp 𝕜 p μ) : Lp ℝ p μ :=
  (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

/-- Literal modulus representation at each exponent. -/
private theorem lpModulus_ae {p : ℝ≥0∞} (f : Lp 𝕜 p μ) :
    (⇑(lpModulus f)) =ᵐ[μ] fun x => ‖f x‖ := MemLp.coeFn_toLp _

private theorem lpModulus_continuous (p : Exponent) :
    Continuous (fun f : Lp 𝕜 p.1 μ => lpModulus f) := by
  apply ((lipschitzWith_iff_dist_le_mul (K := 1)).mpr ?_).continuous
  intro f h
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lpModulus_ae f, lpModulus_ae h, Lp.coeFn_sub (lpModulus f) (lpModulus h),
    Lp.coeFn_sub f h] with x hf hh hx hy
  rw [hx, hy]
  change ‖lpModulus f x - lpModulus h x‖ ≤ ‖f x - h x‖
  rw [hf, hh, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

private theorem aeNormBound_closed (p : Exponent) :
    IsClosed {z : Lp 𝕜 p.1 μ × Lp ℝ p.1 μ | ∀ᵐ x ∂μ, ‖z.1 x‖ ≤ z.2 x} := by
  apply isSeqClosed_iff_isClosed.mp
  intro z u hmem hu
  have h₁ := tendstoInMeasure_of_tendsto_Lp (continuous_fst.continuousAt.tendsto.comp hu)
  have h₂ := tendstoInMeasure_of_tendsto_Lp (continuous_snd.continuousAt.tendsto.comp hu)
  obtain ⟨ns, hn, hN⟩ := h₁.exists_seq_tendsto_ae'
  obtain ⟨ms, hm, hM⟩ := (h₂.comp hn).exists_seq_tendsto_ae'
  filter_upwards [hN, hM, ae_all_iff.mpr hmem] with x hx hy hAll
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp (hx.comp hm)) hy
    (Eventually.of_forall fun n => hAll (ns (ms n)))

variable [SigmaFinite μ]

private theorem cutoff_modulus (f : Lp 𝕜 ∞ μ) (n : ℕ) :
    cutoffTwo (Lp.memLp (lpModulus f)) n = lpModulus (cutoffTwo (Lp.memLp f) n) := by
  apply Lp.ext
  filter_upwards [cutoffTwo_ae (Lp.memLp (lpModulus f)) n, lpModulus_ae f,
    lpModulus_ae (cutoffTwo (Lp.memLp f) n), cutoffTwo_ae (Lp.memLp f) n]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hs : x ∈ spanningSets μ n
  · rw [indicator_of_mem hs, indicator_of_mem hs, h₂]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero]

/-- The actual pointwise modulus bound extends to every physical exponent. -/
private theorem scaleMap_modulus {A₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {B₂ : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} (A : ScaleMap A₂) (B : ScaleMap B₂)
    (hDom : ∀ f : Lp 𝕜 2 μ, ∀ᵐ x ∂μ, ‖B₂ f x‖ ≤ A₂ (lpModulus f) x)
    (p : Exponent) (f : Lp 𝕜 p.1 μ) :
    ∀ᵐ x ∂μ, ‖B.atExponent p f x‖ ≤ A.atExponent p (lpModulus f) x := by
  by_cases hp : p.1 = ∞
  · have hpi : p = infinity := Subtype.ext hp
    subst p
    change Lp 𝕜 ∞ μ at f
    have h₁ := B.boundedLimit f
    have h₂ := A.boundedLimit (lpModulus f)
    have hh (n : ℕ) : ∀ᵐ x ∂μ, ‖B₂ (cutoffTwo (Lp.memLp f) n) x‖ ≤
        A₂ (cutoffTwo (Lp.memLp (lpModulus f)) n) x := by
      rw [cutoff_modulus]
      exact hDom _
    filter_upwards [h₁, h₂, ae_all_iff.mpr hh] with x hx hy ha
    exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp hx) hy
      (Eventually.of_forall ha)
  let P : Lp 𝕜 p.1 μ → Prop := fun f =>
    ∀ᵐ x ∂μ, ‖B.atExponent p f x‖ ≤ A.atExponent p (lpModulus f) x
  have hC : Continuous (fun f : Lp 𝕜 p.1 μ =>
      (B.atExponent p f, A.atExponent p (lpModulus f))) :=
    (B.atExponent p).continuous.prodMk ((A.atExponent p).continuous.comp (lpModulus_continuous p))
  refine (commonCoreDense μ (𝕜 := 𝕜) p.1 hp).induction_on (p := P) f
    ((aeNormBound_closed p).preimage hC) ?_
  intro z
  let u : Lp 𝕜 p.1 μ := z.property.toLp z.val
  have hu : (⇑u) =ᵐ[μ] ⇑z.val := z.property.coeFn_toLp
  have hm : (⇑(lpModulus u)) =ᵐ[μ] ⇑(lpModulus z.val) :=
    (lpModulus_ae u).trans ((hu.fun_comp norm).trans (lpModulus_ae z.val).symm)
  change ∀ᵐ x ∂μ, ‖B.atExponent p u x‖ ≤ A.atExponent p (lpModulus u) x
  filter_upwards [B.core p u _ hu, A.core p (lpModulus u) _ hm, hDom z.val] with x hx hy hz
  rwa [hx, hy]

/-- Positivity of a linear map follows from its identical-field modulus bound. -/
private theorem scaleMap_order {A₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (A : ScaleMap A₂)
    (hDom : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ, ‖A₂ f x‖ ≤ A₂ (lpModulus f) x)
    (p : Exponent) (u v : Lp ℝ p.1 μ) (h : ∀ᵐ x ∂μ, u x ≤ v x) :
    ∀ᵐ x ∂μ, A.atExponent p u x ≤ A.atExponent p v x := by
  let z := v - u
  have hz : lpModulus z = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub v u, h, lpModulus_ae z] with x hx hy hm
    have hz0 : 0 ≤ z x := by
      change (v - u) x = v x - u x at hx
      rw [show z x = v x - u x from hx]
      exact sub_nonneg.mpr hy
    rw [hm, Real.norm_eq_abs, abs_of_nonneg hz0]
  have hA := scaleMap_modulus A A hDom p z
  rw [hz] at hA
  have hs : A.atExponent p z = A.atExponent p v - A.atExponent p u := map_sub _ _ _
  rw [hs] at hA
  filter_upwards [hA, Lp.coeFn_sub (A.atExponent p v) (A.atExponent p u)]
    with x hx hy
  change (A.atExponent p v - A.atExponent p u) x =
    A.atExponent p v x - A.atExponent p u x at hy
  exact sub_nonneg.mp (hy ▸ (norm_nonneg _).trans hx)

private theorem cutoff_comp (L : 𝕜 →L[ℝ] 𝕝) (f : Lp 𝕜 ∞ μ) (n : ℕ) :
    cutoffTwo (Lp.memLp (L.compLpL ∞ μ f)) n = L.compLpL 2 μ (cutoffTwo (Lp.memLp f) n) := by
  apply Lp.ext
  filter_upwards [cutoffTwo_ae (Lp.memLp (L.compLpL ∞ μ f)) n, L.coeFn_compLpL f,
    L.coeFn_compLpL (cutoffTwo (Lp.memLp f) n), cutoffTwo_ae (Lp.memLp f) n]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hs : x ∈ spanningSets μ n
  · rw [indicator_of_mem hs, indicator_of_mem hs, h₂]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, map_zero]

/-- An actual real-linear pointwise component identity extends to the whole scale. -/
private theorem scaleMap_component {A₂ : Lp 𝕝 2 μ →L[𝕝] Lp 𝕝 2 μ}
    {B₂ : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} (A : ScaleMap A₂) (B : ScaleMap B₂)
    (L : 𝕜 →L[ℝ] 𝕝)
    (hComp : ∀ f : Lp 𝕜 2 μ, L.compLpL 2 μ (B₂ f) = A₂ (L.compLpL 2 μ f))
    (p : Exponent) (f : Lp 𝕜 p.1 μ) :
    L.compLpL p.1 μ (B.atExponent p f) = A.atExponent p (L.compLpL p.1 μ f) := by
  by_cases hp : p.1 = ∞
  · have hpi : p = infinity := Subtype.ext hp
    subst p
    change Lp 𝕜 ∞ μ at f
    let u : Lp 𝕝 ∞ μ := L.compLpL ∞ μ f
    have hB := B.boundedLimit f
    have hA := A.boundedLimit u
    have he (n : ℕ) : ∀ᵐ x ∂μ, A₂ (cutoffTwo (Lp.memLp u) n) x =
        L (B₂ (cutoffTwo (Lp.memLp f) n) x) := by
      change ∀ᵐ x ∂μ, A₂ (cutoffTwo (Lp.memLp (L.compLpL ∞ μ f)) n) x = _
      rw [cutoff_comp, ← hComp]
      exact L.coeFn_compLpL _
    apply Lp.ext
    filter_upwards [hB, hA, ae_all_iff.mpr he, L.coeFn_compLpL (B.atExponent infinity f)]
      with x hb ha he hx
    change (L.compLpL ∞ μ (B.atExponent infinity f)) x = A.atExponent infinity u x
    exact hx.trans (tendsto_nhds_unique ((L.continuous.tendsto _).comp hb) (ha.congr he))
  let P : Lp 𝕜 p.1 μ → Prop := fun f =>
    L.compLpL p.1 μ (B.atExponent p f) = A.atExponent p (L.compLpL p.1 μ f)
  refine (commonCoreDense μ (𝕜 := 𝕜) p.1 hp).induction_on (p := P) f
    (isClosed_eq ((L.compLpL p.1 μ).continuous.comp (B.atExponent p).continuous)
      ((A.atExponent p).continuous.comp (L.compLpL p.1 μ).continuous)) ?_
  intro z
  let u : Lp 𝕜 p.1 μ := z.property.toLp z.val
  have hu : (⇑u) =ᵐ[μ] ⇑z.val := z.property.coeFn_toLp
  have hm : (⇑(L.compLpL p.1 μ u)) =ᵐ[μ] ⇑(L.compLpL 2 μ z.val) :=
    (L.coeFn_compLpL u).trans ((hu.fun_comp L).trans (L.coeFn_compLpL z.val).symm)
  apply Lp.ext
  change (⇑(L.compLpL p.1 μ (B.atExponent p u))) =ᵐ[μ]
    ⇑(A.atExponent p (L.compLpL p.1 μ u))
  have hR := A.core p (L.compLpL p.1 μ u) _ hm
  rw [← hComp] at hR
  exact (L.coeFn_compLpL _).trans
    (((B.core p u z.val hu).fun_comp L).trans
      ((L.coeFn_compLpL (B₂ z.val)).symm.trans hR.symm))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Strong continuity on every finite physical Lp space -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]

private theorem modulusTwo_norm {𝕝 : Type*} [RCLike 𝕝] (f : Lp 𝕝 2 μ) :
    ‖lpModulus f‖ = ‖f‖ := by
  rw [lpModulus, Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]

private theorem localL1_bound {𝕝 : Type*} [RCLike 𝕝] (f : Lp 𝕝 2 μ)
    {s : Set X} (hs : MeasurableSet s) (hm : μ s ≠ ∞) :
    (∫ x in s, ‖f x‖ ∂μ) ≤ ‖setProbe ℝ 2 hs hm‖ * ‖f‖ := by
  let e := setProbe ℝ 2 hs hm
  let g := lpModulus f
  have he := lpInnerPair_probe (by infer_instance : ENNReal.HolderConjugate 2 2) g hs hm
  rw [lpInnerPair_two] at he
  have ht : (∫ x in s, g x ∂μ) = ∫ x in s, ‖f x‖ ∂μ :=
    integral_congr_ae ((lpModulus_ae f).filter_mono (ae_mono Measure.restrict_le_self))
  rw [← ht, ← he]
  change ⟪e, g⟫_ℝ ≤ ‖e‖ * ‖f‖
  have h := norm_inner_le_norm (𝕜 := ℝ) e g
  rw [show ‖g‖ = ‖f‖ from modulusTwo_norm f, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem norm_one_le_local (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hMass : ∀ (f : Lp ℝ 2 μ), MemLp (⇑f) 1 μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
      eLpNorm (⇑(A f)) 1 μ ≤ eLpNorm (⇑f) 1 μ)
    (hDom : ∀ f : Lp 𝕜 2 μ, ∀ᵐ x ∂μ, ‖B f x‖ ≤ A (lpModulus f) x)
    (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) 1 μ) {s : Set X} (hs : MeasurableSet s)
    (hm : μ s ≠ ∞) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (y : Lp 𝕜 1 μ) (hy : (⇑y) =ᵐ[μ] fun x => B f x - f x) :
    ‖y‖ ≤ ‖setProbe ℝ 2 hs hm‖ * (‖B f - f‖ + ‖A (lpModulus f) - lpModulus f‖) := by
  let v := lpModulus f
  let w : Lp ℝ 2 μ := A v
  have hvA : (⇑v) =ᵐ[μ] fun x => ‖f x‖ := lpModulus_ae f
  have hv : 0 ≤ᵐ[μ] (⇑v) := hvA.mono fun _ hx => hx.symm ▸ norm_nonneg _
  have hvm : MemLp (⇑v) 1 μ := hf.norm.ae_eq hvA.symm
  have hwA : ∀ᵐ x ∂μ, ‖B f x‖ ≤ w x := hDom f
  have hw : 0 ≤ᵐ[μ] (⇑w) := hwA.mono fun _ hx => (norm_nonneg _).trans hx
  have hM := hMass v hvm hv
  have hwm : MemLp (⇑w) 1 μ := hM.trans_lt hvm.eLpNorm_lt_top
  have hyI : Integrable (⇑y) μ := memLp_one_iff_integrable.mp (Lp.memLp y)
  have hvI : Integrable (⇑v) μ := memLp_one_iff_integrable.mp hvm
  have hwI : Integrable (⇑w) μ := memLp_one_iff_integrable.mp hwm
  have hMass' : (∫ x, w x ∂μ) ≤ ∫ x, v x ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable w),
      eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable v),
      lintegral_congr_ae (hw.mono fun _ hx => Real.enorm_of_nonneg hx),
      lintegral_congr_ae (hv.mono fun _ hx => Real.enorm_of_nonneg hx),
      ← ofReal_integral_eq_lintegral_ofReal hwI hw,
      ← ofReal_integral_eq_lintegral_ofReal hvI hv] at hM
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hv)).mp hM
  have hvS : (∫ x, v x ∂μ) = ∫ x in s, v x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hfs, hvA] with x hf0 hvx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs, hvx, hf0 hxs, norm_zero]
  have hOn : (∫ x in s, ‖y x‖ ∂μ) = ∫ x in s, ‖(B f - f) x‖ ∂μ := by
    apply integral_congr_ae
    exact ((hy.trans (Lp.coeFn_sub _ _).symm).fun_comp norm).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hOff : (∫ x in sᶜ, ‖y x‖ ∂μ) ≤ ∫ x in sᶜ, w x ∂μ := by
    apply integral_mono_ae hyI.norm.integrableOn hwI.integrableOn
    have hSC : ∀ᵐ x ∂μ.restrict sᶜ, x ∈ sᶜ := ae_restrict_mem hs.compl
    filter_upwards [((hy.and hfs).and hwA).filter_mono (ae_mono Measure.restrict_le_self), hSC]
      with x hx hxS
    rw [hx.1.1, hx.1.2 hxS, sub_zero]
    exact hx.2
  have hWsplit := integral_add_compl hs hwI
  have hVW : (∫ x in s, v x ∂μ) - (∫ x in s, w x ∂μ) ≤
      ∫ x in s, ‖(w - v) x‖ ∂μ := by
    rw [← integral_sub hvI.integrableOn hwI.integrableOn]
    apply integral_mono_ae (hvI.sub hwI).integrableOn
      (integrableOn_Lp_of_measure_ne_top (w - v) (by norm_num) hm).norm
    filter_upwards [(Lp.coeFn_sub w v).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    rw [hx]
    change v x - w x ≤ |w x - v x|
    simpa only [neg_sub] using neg_le_abs (w x - v x)
  rw [L1.norm_eq_integral_norm, ← integral_add_compl hs hyI.norm, hOn]
  have hloc1 := localL1_bound (B f - f) hs hm
  have hloc2 := localL1_bound (w - v) hs hm
  rw [hvS] at hMass'
  change _ ≤ ‖setProbe ℝ 2 hs hm‖ * (‖B f - f‖ + ‖w - v‖)
  rw [mul_add]
  linarith

/-- For bounded finite-support data the true physical L¹ orbit is continuous at zero. -/
private theorem oneOrbit_at_zero [SigmaFinite μ]
    (A₂ : NNReal → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (B₂ : NNReal → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (B : ∀ t, ScaleMap (B₂ t))
    (hMass : ∀ t (f : Lp ℝ 2 μ), MemLp (⇑f) 1 μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
      eLpNorm (⇑(A₂ t f)) 1 μ ≤ eLpNorm (⇑f) 1 μ)
    (hDom : ∀ t (f : Lp 𝕜 2 μ), ∀ᵐ x ∂μ, ‖B₂ t f x‖ ≤ A₂ t (lpModulus f) x)
    (hContA : ∀ f, Tendsto (fun t => A₂ t f) (𝓝 0) (𝓝 f))
    (hContB : ∀ f, Tendsto (fun t => B₂ t f) (𝓝 0) (𝓝 f))
    (f : Lp 𝕜 2 μ) (hf : MemLp (⇑f) 1 μ) {s : Set X} (hs : MeasurableSet s)
    (hm : μ s ≠ ∞) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    Tendsto (fun t => (B t).atExponent one (hf.toLp f)) (𝓝 0) (𝓝 (hf.toLp f)) := by
  let u : Lp 𝕜 one.1 μ := hf.toLp f
  let y (t : NNReal) : Lp 𝕜 one.1 μ := (B t).atExponent one u - u
  have hy (t : NNReal) : (⇑(y t)) =ᵐ[μ] fun x => B₂ t f x - f x :=
    (Lp.coeFn_sub _ _).trans (((B t).core one u f hf.coeFn_toLp).sub hf.coeFn_toLp)
  have hD := fun t => norm_one_le_local (A₂ t) (B₂ t) (hMass t) (hDom t) f hf hs hm hfs
    (y t) (hy t)
  have h₁ := ((hContB f).sub (tendsto_const_nhds (x := f))).norm
  have h₂ := ((hContA (lpModulus f)).sub (tendsto_const_nhds (x := lpModulus f))).norm
  rw [sub_self, norm_zero] at h₁ h₂
  have hh := (h₁.add h₂).const_mul ‖setProbe ℝ 2 hs hm‖
  rw [add_zero, mul_zero] at hh
  have hn : Tendsto (fun t => ‖y t‖) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => norm_nonneg _) hD
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Propagating the strong origin limit to the whole finite scale -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {𝕜 : Type*} [RCLike 𝕜]

omit [SigmaFinite μ] in
private theorem finiteBdd_seminorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {f : X → 𝕜} (hf : AEStronglyMeasurable f μ) {C : ℝ≥0}
    (hC : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ C) :
    eLpNorm f p μ ≤ (((C : ℝ≥0∞) ^ (p.toReal - 1)) * eLpNorm f 1 μ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt (Fact.out : 1 ≤ p)
  have hr0 : 0 ≤ p.toReal - 1 := sub_nonneg.mpr hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf,
    eLpNorm_one_eq_lintegral_enorm hf, ← lintegral_const_mul'' _ hf.enorm]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [hC] with x hx
  change ‖f x‖ₑ ^ p.toReal ≤ (C : ℝ≥0∞) ^ (p.toReal - 1) * ‖f x‖ₑ
  conv_lhs =>
    rw [show p.toReal = (p.toReal - 1) + 1 by ring,
      ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 hr0 zero_le_one, ENNReal.rpow_one]
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hx) hr0) zero_le

omit [SigmaFinite μ] in
private theorem normContract {p : Exponent} (A : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ)
    (hA : ‖A‖ ≤ 1) (f : Lp 𝕜 p.1 μ) : ‖A f‖ ≤ ‖f‖ :=
  (A.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

omit [SigmaFinite μ] in
/-- A bounded cutoff-simple core in each finite Lp that is also present in actual L² and L¹. -/
private theorem boundedSimpleCore_dense (p : Exponent) (hp : p.1 ≠ ∞) :
    Dense {u : Lp 𝕜 p.1 μ | ∃ (f : Lp 𝕜 2 μ) (s : Set X),
      MeasurableSet s ∧ μ s ≠ ∞ ∧ (⇑u) =ᵐ[μ] ⇑f ∧
      MemLp (⇑f) 1 μ ∧ MemLp (⇑f) ∞ μ ∧ (∀ᵐ x ∂μ, x ∉ s → f x = 0)} := by
  have hp0 : p.1 ≠ 0 := (zero_lt_one.trans_le p.2).ne'
  apply (Lp.simpleFunc.dense (E := 𝕜) (μ := μ) hp).mono
  intro u hu
  let b : Lp.simpleFunc 𝕜 p.1 μ := ⟨u, hu⟩
  let φ := Lp.simpleFunc.toSimpleFunc b
  have hpp : MemLp φ p.1 μ := Lp.simpleFunc.memLp b
  have hsupp := (SimpleFunc.memLp_iff_finMeasSupp hp0 hp).mp hpp
  have h2 := (SimpleFunc.memLp_iff_finMeasSupp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp)).mpr hsupp
  have h1 := (SimpleFunc.memLp_iff_finMeasSupp (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (by simp)).mpr hsupp
  have hφt : MemLp φ ∞ μ := by
    have hb (x : X) : ‖φ x‖₊ ≤ φ.range.sup (fun z => ‖z‖₊) :=
      Finset.le_sup (φ.mem_range_self x)
    rw [memLp_iff, eLpNorm_exponent_top φ.aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_nnnorm_bound (Eventually.of_forall hb)).trans_lt
      ENNReal.coe_lt_top
  let f := h2.toLp φ
  have hf : (⇑f) =ᵐ[μ] ⇑φ := h2.coeFn_toLp
  refine ⟨f, Function.support φ, φ.measurableSet_support,
    (SimpleFunc.finMeasSupp_iff_support.mp hsupp).ne,
    (Lp.simpleFunc.toSimpleFunc_eq_toFun b).symm.trans hf.symm, h1.ae_eq hf.symm,
    hφt.ae_eq hf.symm, hf.mono fun x hx hs => hx.trans (Function.notMem_support.mp hs)⟩

/-- The common bounded core has a strong origin limit at every finite exponent. -/
private theorem finiteOrbit_coreZero
    (B₂ : NNReal → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (B : ∀ t, ScaleMap (B₂ t))
    (f : Lp 𝕜 2 μ) (h₁ : MemLp (⇑f) 1 μ) (hTop : MemLp (⇑f) ∞ μ)
    (hTime : Tendsto (fun t => (B t).atExponent one (h₁.toLp f)) (𝓝 0) (𝓝 (h₁.toLp f)))
    (p : Exponent) (hp : p.1 ≠ ∞) (u : Lp 𝕜 p.1 μ) (hu : (⇑u) =ᵐ[μ] ⇑f) :
    Tendsto (fun t => (B t).atExponent p u) (𝓝 0) (𝓝 u) := by
  let a : Lp 𝕜 one.1 μ := h₁.toLp f
  let b : Lp 𝕜 infinity.1 μ := hTop.toLp f
  let e (t : NNReal) : Lp 𝕜 one.1 μ := (B t).atExponent one a - a
  let d (t : NNReal) : Lp 𝕜 infinity.1 μ := (B t).atExponent infinity b - b
  let w (t : NNReal) : Lp 𝕜 p.1 μ := (B t).atExponent p u - u
  let C : ℝ≥0 := 2 * ‖b‖₊
  have hab : (⇑a) =ᵐ[μ] ⇑b := h₁.coeFn_toLp.trans hTop.coeFn_toLp.symm
  have hua : (⇑u) =ᵐ[μ] ⇑a := hu.trans h₁.coeFn_toLp.symm
  have hda (t : NNReal) : (⇑(w t)) =ᵐ[μ] ⇑(e t) :=
    (Lp.coeFn_sub _ _).trans ((((B t).scale p one u a hua).sub hua).trans
      (Lp.coeFn_sub _ _).symm)
  have hdb (t : NNReal) : (⇑(w t)) =ᵐ[μ] ⇑(d t) :=
    (Lp.coeFn_sub _ _).trans (((B t).scale p infinity u b (hua.trans hab)).sub
      (hua.trans hab) |>.trans (Lp.coeFn_sub _ _).symm)
  have hb (t : NNReal) : ‖d t‖ ≤ (C : ℝ) := by
    have h := norm_sub_le ((B t).atExponent infinity b) b
    exact h.trans (by
      change _ ≤ 2 * ‖b‖
      linarith [normContract _ ((B t).bound infinity) b])
  have hwp (t : NNReal) : ∀ᵐ x ∂μ, ‖w t x‖₊ ≤ C := by
    filter_upwards [hdb t, essentialBound (d t)] with x hx hy
    exact hx ▸ hy.trans (show ‖d t‖₊ ≤ C from hb t)
  have hlim := (hTime.sub (tendsto_const_nhds (x := a))).enorm
  rw [sub_self, enorm_zero] at hlim
  have he : Tendsto (fun t => eLpNorm (⇑(w t)) 1 μ) (𝓝 0) (𝓝 0) := by
    refine hlim.congr fun t => ?_
    change ‖e t‖ₑ = _
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (hda t).symm
  let c : ℝ≥0∞ := (C : ℝ≥0∞) ^ (p.1.toReal - 1)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
    simpa only [ENNReal.toReal_one] using sub_nonneg.mpr (ENNReal.toReal_mono hp p.2))
      ENNReal.coe_ne_top
  have hmul := ((ENNReal.continuous_const_mul hc).tendsto 0).comp he
  rw [mul_zero] at hmul
  have hr : 0 < 1 / p.1.toReal := by
    exact one_div_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans_le p.2).ne' hp)
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / p.1.toReal)).tendsto (0 : ℝ≥0∞)
  rw [ENNReal.zero_rpow_of_pos hr] at hpow
  have hn : Tendsto (fun t => ‖w t‖ₑ) (𝓝 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hpow.comp hmul)
      (fun _ => zero_le)
    intro t
    change ‖w t‖ₑ ≤ (c * eLpNorm (⇑(w t)) 1 μ) ^ (1 / p.1.toReal)
    rw [Lp.enorm_def]
    exact finiteBdd_seminorm hp (Lp.aestronglyMeasurable (w t)) (hwp t)
  have hn' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hn
  change Tendsto (fun t => ‖w t‖) (𝓝 0) (𝓝 0) at hn'
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn'

/-- Uniformly contractive orbit maps have a strong origin limit on the closure of any dense core. -/
private theorem orbitZero_of_dense {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (T : NNReal → V →L[𝕜] V) (hT : ∀ t, ‖T t‖ ≤ 1) {S : Set V} (hS : Dense S)
    (h0 : ∀ u ∈ S, Tendsto (fun t => T t u) (𝓝 0) (𝓝 u)) (f : V) :
    Tendsto (fun t => T t f) (𝓝 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp (hS f) (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h0 u hu) (ε / 3) (by positivity)]
    with t ht
  have htu : dist (T t f) (T t u) ≤ dist f u :=
    ((T t).dist_le_opNorm f u).trans (mul_le_of_le_one_left dist_nonneg (hT t))
  have hdist' : dist u f = dist f u := dist_comm _ _
  linarith [dist_triangle (T t f) (T t u) f, dist_triangle (T t u) u f]

/-- The semigroup law propagates strong continuity at zero to every time. -/
private theorem orbitContinuous_of_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (T : NNReal → V →L[𝕜] V) (hT : ∀ t, ‖T t‖ ≤ 1)
    (hSem : ∀ s t u, T (s + t) u = T s (T t u))
    (f : V) (h0 : Tendsto (fun t => T t f) (𝓝 0) (𝓝 f)) :
    Continuous (fun t => T t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb (s : NNReal) : dist (T s f) (T t f) ≤ dist (T (nndist s t) f) f := by
    rcases le_total t s with hs | hs
    · rw [NNReal.nndist_eq, tsub_eq_zero_of_le hs, max_eq_left zero_le]
      have h := hSem t (s - t) f
      rw [add_comm _ (_ - _), tsub_add_cancel_of_le hs] at h
      rw [h]
      exact ((T t).dist_le_opNorm _ _).trans (mul_le_of_le_one_left dist_nonneg (hT t))
    · rw [NNReal.nndist_eq, tsub_eq_zero_of_le hs, max_eq_right zero_le, dist_comm (T s f)]
      have h := hSem s (t - s) f
      rw [add_comm _ (_ - _), tsub_add_cancel_of_le hs] at h
      rw [h]
      exact ((T s).dist_le_opNorm _ _).trans (mul_le_of_le_one_left dist_nonneg (hT s))
  have hi : Tendsto (fun s : NNReal => nndist s t) (𝓝 t) (𝓝 0) := by
    have hh : Continuous (fun s : NNReal => nndist s t) := continuous_id.nndist continuous_const
    simpa only [ContinuousAt, nndist_self] using hh.continuousAt (x := t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_iff_dist_tendsto_zero.mp h0).comp hi) (fun _ => dist_nonneg) hb

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # The admitted scalar order and form suppliers yield the selected heat maps -/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

open DifferentialGeometry ComplexScalar ScalarOrder
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat continuous_heat)
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Actual physical classes use the original Borel measurable space. -/
local instance scaleMeasurableSpace : MeasurableSpace M := borel M

/-- The original topology fixes the Borel structure. -/
local instance scaleBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The original physical measure is sigma-finite for every supplied metric. -/
local instance scaleVolumeSigmaFinite (g : SmoothRiemannianMetric I M) :
    SigmaFinite (physicalVolume g) := riemannianVolumeMeasure_sigmaFinite g

/-- Scalar modulus expressed as an actual real L² class. -/
private abbrev scalarModulusTwo (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (f : DomainTwo g 𝕜) : RealL2 g :=
  (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

/-- An L² operator's actual scalar product is symmetric when its adjoint is itself. -/
private theorem innerSymmetric {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝕜 : Type*} [RCLike 𝕜] (B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (h : B.adjoint = B) : ∀ f k, ⟪B f, k⟫_𝕜 = ⟪f, B k⟫_𝕜 := by
  intro f k
  rw [← ContinuousLinearMap.adjoint_inner_right, h]

omit [I.Boundaryless] in
private theorem ofReal_inner (g : SmoothRiemannianMetric I M) (f h : RealL2 g) :
    ⟪ofRealLp g f, ofRealLp g h⟫_ℂ = ((⟪f, h⟫_ℝ : ℝ) : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f, Complex.ofRealCLM.coeFn_compLpL h]
    with x hf hh
  change ⟪ofRealLp g f x, ofRealLp g h x⟫_ℂ = (⟪f x, h x⟫_ℝ : ℂ)
  rw [show ofRealLp g f x = (f x : ℂ) from hf,
    show ofRealLp g h x = (h x : ℂ) from hh]
  simp only [RCLike.inner_apply', Complex.ofReal_mul]
  change star (f x : ℂ) * (h x : ℂ) = (f x : ℂ) * (h x : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal]

/-- Symmetry of the actual real operator follows from its produced complex extension. -/
private theorem realSymmetric_of_extension (g : SmoothRiemannianMetric I M) (d : FormData g)
    (A : RealL2 g →L[ℝ] RealL2 g) (B : ComplexL2 g →L[ℂ] ComplexL2 g)
    (hC : ComplexExtensionLaws g d A B) (hS : B.adjoint = B) :
    ∀ f h, ⟪A f, h⟫_ℝ = ⟪f, A h⟫_ℝ := by
  intro f h
  have he := innerSymmetric B hS (ofRealLp g f) (ofRealLp g h)
  rw [hC.2.2.1, hC.2.2.1, ofReal_inner, ofReal_inner] at he
  exact Complex.ofReal_injective he

omit [I.Boundaryless] in
/-- Real positivity supplies domination for the actual absolute-value L² class. -/
private theorem realModulusTwo (g : SmoothRiemannianMetric I M) (A : RealL2 g →L[ℝ] RealL2 g)
    (hOrd : RealMapOrder g A) (f : RealL2 g) :
    ∀ᵐ x ∂physicalVolume g, ‖A f x‖ ≤ A (scalarModulusTwo g f) x := by
  let v := scalarModulusTwo g f
  have hv : (⇑v) =ᵐ[physicalVolume g] fun x => ‖f x‖ := MemLp.coeFn_toLp _
  have h₁ := hOrd.1 f v (hv.mono fun x hx => hx.symm ▸ le_abs_self (f x))
  have h₂ := hOrd.1 (-f) v (by
    filter_upwards [hv, Lp.coeFn_neg f] with x hx hn
    rw [hx, hn]
    exact neg_le_abs (f x))
  rw [map_neg] at h₂
  filter_upwards [h₁, h₂, Lp.coeFn_neg (A f)] with x h₁ h₂ hn
  rw [hn] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

/-- Multiplication by the positive normalization rate preserves actual real L² order. -/
private theorem normalizedResolvent_order (g : SmoothRiemannianMetric I M) (r : ℝ)
    (hr : 0 < r) (h : RealMapOrder g (scalarResolvent g r hr)) :
    RealMapOrder g (normalizedResolvent g r hr) := by
  let R := scalarResolvent g r hr
  have hR (f : RealL2 g) :
      (⇑(normalizedResolvent g r hr f)) =ᵐ[physicalVolume g] fun x => r * R f x :=
    Lp.coeFn_smul r (R f)
  constructor
  · intro f k he
    filter_upwards [hR f, hR k, h.1 f k he] with x hf hk hx
    rw [hf, hk]
    exact mul_le_mul_of_nonneg_left hx hr.le
  · intro f hf
    filter_upwards [hR f, h.2 f hf] with x hx hy
    rw [hx]
    exact mul_nonneg hr.le hy

/-- Recover finite and bounded extensions from one concrete real positive operator
and an actual dominated L² operator. -/
private def extendActualMap (g : SmoothRiemannianMetric I M) {𝕜 : Type} [RCLike 𝕜]
    (A : RealL2 g →L[ℝ] RealL2 g) (B : DomainTwo g 𝕜 →L[𝕜] DomainTwo g 𝕜)
    (hSym : ∀ f k, ⟪A f, k⟫_ℝ = ⟪f, A k⟫_ℝ)
    (hOrd : RealMapOrder g A) (hBounds : RealMapBounds g A)
    (hMod : ∀ f : DomainTwo g 𝕜, ∀ᵐ x ∂physicalVolume g,
      ‖B f x‖ ≤ A (scalarModulusTwo g f) x)
    (hB : ∀ (c : NNReal) (f : DomainTwo g 𝕜), (∀ᵐ x ∂physicalVolume g, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂physicalVolume g, ‖B f x‖ ≤ (c : ℝ)) :
    ScaleMap B :=
  makeScaleMap B
    (fun _ hp f hf => modulusLpEstimate A B
      (positiveFiniteLpEstimate A hOrd.2 hBounds.1
        (positiveL1Estimate A hSym hBounds.1 hOrd.2) hp) f hf (hMod f))
    (buildBoundedMap B (exists_bounded_cutoff_limit A B hOrd.1 hBounds.2.1 hB hMod))

/-- Complex extensions of continuous real heat orbits are continuous in physical L². -/
private theorem complexHeat_continuous (g : SmoothRiemannianMetric I M) (d : FormData g)
    (extend : Complexify g) (hc : CanonicalComplexificationLaws g d extend) (f : ComplexL2 g) :
    Continuous (fun t : NNReal => extend (heat g t) f) := by
  let u := physicalRe g f
  let v := physicalIm g f
  have h (t : NNReal) : extend (heat g t) f =
      ofRealLp g (heat g t u) + Complex.I • ofRealLp g (heat g t v) := by
    let a := ofRealLp g (heat g t u)
    let b := ofRealLp g (heat g t v)
    apply Lp.ext
    filter_upwards [((hc.1 (heat g t)).1).2.1 f, Lp.coeFn_add a (Complex.I • b),
      Lp.coeFn_smul Complex.I b, Complex.ofRealCLM.coeFn_compLpL (heat g t u),
      Complex.ofRealCLM.coeFn_compLpL (heat g t v)] with x h hAdd hMul hRe hIm
    change extend (heat g t) f x = (a + Complex.I • b) x
    rw [h, hAdd, Pi.add_apply, hMul]
    change Complex.mk (heat g t u x) (heat g t v x) = a x + Complex.I * b x
    rw [show a x = (heat g t u x : ℂ) from hRe, show b x = (heat g t v x : ℂ) from hIm]
    apply Complex.ext <;> simp
  exact ((ofRealLp g).continuous.comp (continuous_heat g u)).add
    (((ofRealLp g).continuous.comp (continuous_heat g v)).const_smul Complex.I) |>.congr
      (fun t => (h t).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # The actual complex L² Laplace formula from its two real components -/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

open DifferentialGeometry ComplexScalar ScalarOrder
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat continuous_heat)
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The original Borel measurable space for physical scalar representatives. -/
local instance complexLaplaceMeasurable : MeasurableSpace M := borel M

/-- The measure uses the original topology's Borel space. -/
local instance complexLaplaceBorel : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem complexL2_ext (g : SmoothRiemannianMetric I M) {u v : ComplexL2 g}
    (hr : physicalRe g u = physicalRe g v) (hi : physicalIm g u = physicalIm g v) :
    u = v := by
  apply Lp.ext
  have hR : (⇑(physicalRe g u)) =ᵐ[physicalVolume g] fun x => (u x).re :=
    Complex.reCLM.coeFn_compLpL u
  have hR' : (⇑(physicalRe g v)) =ᵐ[physicalVolume g] fun x => (v x).re :=
    Complex.reCLM.coeFn_compLpL v
  have hI : (⇑(physicalIm g u)) =ᵐ[physicalVolume g] fun x => (u x).im :=
    Complex.imCLM.coeFn_compLpL u
  have hI' : (⇑(physicalIm g v)) =ᵐ[physicalVolume g] fun x => (v x).im :=
    Complex.imCLM.coeFn_compLpL v
  rw [hr] at hR
  rw [hi] at hI
  filter_upwards [hR.symm.trans hR', hI.symm.trans hI'] with x hr hi
  exact Complex.ext hr hi

/-- The actual normalized complex resolvent is the normalized Bochner integral of its L² heat. -/
private theorem complexLaplaceTwo (g : SmoothRiemannianMetric I M) (d : FormData g)
    (extend : Complexify g) (hC : CanonicalComplexificationLaws g d extend)
    (hB : ∀ t : NNReal, ‖extend (heat g t)‖ ≤ 1)
    (r : ℝ) (hr : 0 < r) (f : ComplexL2 g) :
    let k : ℝ → ComplexL2 g := fun t =>
      (r * Real.exp (-r * t)) • extend (heat g (Real.toNNReal t)) f
    IntegrableOn k (Ioi (0 : ℝ)) ∧
      extend (normalizedResolvent g r hr) f = ∫ t in Ioi (0 : ℝ), k t := by
  intro k
  have hk : IntegrableOn k (Ioi (0 : ℝ)) :=
    integrable_weightedOrbit (fun t => extend (heat g t)) hB (complexHeat_continuous g d extend hC)
      r hr f
  refine ⟨hk, complexL2_ext g ?_ ?_⟩
  · have hR := ((hC.1 (normalizedResolvent g r hr)).1.1 f).1
    let v (t : ℝ) := (r * Real.exp (-r * t)) • heat g (Real.toNNReal t) (physicalRe g f)
    have hV (t : ℝ) : physicalRe g (k t) = v t := by
      change physicalRe g ((r * Real.exp (-r * t)) • extend (heat g (Real.toNNReal t)) f) = _
      rw [map_smul, ((hC.1 (heat g (Real.toNNReal t))).1.1 f).1]
    calc
      _ = normalizedResolvent g r hr (physicalRe g f) := hR
      _ = ∫ t in Ioi (0 : ℝ), v t := (realLaplaceTwo g r hr (physicalRe g f)).2
      _ = ∫ t in Ioi (0 : ℝ), physicalRe g (k t) := integral_congr_ae
        (Eventually.of_forall fun t => (hV t).symm)
      _ = _ := (physicalRe g).integral_comp_comm hk
  · have hR := ((hC.1 (normalizedResolvent g r hr)).1.1 f).2
    let v (t : ℝ) := (r * Real.exp (-r * t)) • heat g (Real.toNNReal t) (physicalIm g f)
    have hV (t : ℝ) : physicalIm g (k t) = v t := by
      change physicalIm g ((r * Real.exp (-r * t)) • extend (heat g (Real.toNNReal t)) f) = _
      rw [map_smul, ((hC.1 (heat g (Real.toNNReal t))).1.1 f).2]
    calc
      _ = normalizedResolvent g r hr (physicalIm g f) := hR
      _ = ∫ t in Ioi (0 : ℝ), v t := (realLaplaceTwo g r hr (physicalIm g f)).2
      _ = ∫ t in Ioi (0 : ℝ), physicalIm g (k t) := integral_congr_ae
        (Eventually.of_forall fun t => (hV t).symm)
      _ = _ := (physicalIm g).integral_comp_comm hk

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Organizing the physical scale as a single canonical heat family -/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The two operator laws propagate from the same L² semigroup to every exponent. -/
private theorem scale_heat_semigroup
    (H₂ : NNReal → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (H : ∀ t, ScaleMap (H₂ t))
    (hS : ∀ t u v, ⟪H₂ t u, v⟫_𝕜 = ⟪u, H₂ t v⟫_𝕜)
    (hB : ∀ t (c : NNReal) (f : Lp 𝕜 2 μ), (∀ᵐ x ∂μ, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, ‖H₂ t f x‖ ≤ (c : ℝ))
    (hId : ∀ f, H₂ 0 f = f)
    (hSem : ∀ s t f, H₂ (s + t) f = H₂ s (H₂ t f)) :
    (∀ (p : Exponent) f, (H 0).atExponent p f = f) ∧
    (∀ (p : Exponent) (s t : NNReal) f,
      (H (s + t)).atExponent p f = (H s).atExponent p ((H t).atExponent p f)) := by
  refine ⟨scaleMap_id (H 0) hId (scaleMap_preDual (H 0) (hS 0) (hB 0)), ?_⟩
  intro p s t f
  by_cases hp : p.1 = (∞ : ℝ≥0∞)
  · have he : p = infinity := Subtype.ext hp
    subst p
    apply Eq.symm
    exact scaleMap_comp_top (H s) (H t) (H (s + t)) (fun u => by
      rw [add_comm s t]
      exact hSem t s u)
      (scaleMap_preDual (H s) (hS s) (hB s))
      (scaleMap_preDual (H t) (hS t) (hB t))
      (scaleMap_preDual (H (s + t)) (hS (s + t)) (hB (s + t))) f
  · exact congrArg (fun A : Lp 𝕜 p.1 μ →L[𝕜] Lp 𝕜 p.1 μ => A f)
      (scaleMap_comp_finite (H s) (H t) (H (s + t)) (hSem s t) p hp).symm

/-- All finite-exponent trajectories are strongly continuous on the original physical measure. -/
private theorem scale_heat_continuous
    (A₂ : NNReal → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (B₂ : NNReal → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (B : ∀ t, ScaleMap (B₂ t))
    (hMass : ∀ t (f : Lp ℝ 2 μ), MemLp (⇑f) 1 μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
      eLpNorm (⇑(A₂ t f)) 1 μ ≤ eLpNorm (⇑f) 1 μ)
    (hDom : ∀ t (f : Lp 𝕜 2 μ), ∀ᵐ x ∂μ, ‖B₂ t f x‖ ≤ A₂ t (lpModulus f) x)
    (hContA : ∀ f, Tendsto (fun t => A₂ t f) (𝓝 0) (𝓝 f))
    (hContB : ∀ f, Tendsto (fun t => B₂ t f) (𝓝 0) (𝓝 f))
    (hSem : ∀ (p : Exponent) (s t : NNReal) f,
      (B (s + t)).atExponent p f = (B s).atExponent p ((B t).atExponent p f))
    (p : Exponent) (hp : p.1 ≠ (∞ : ℝ≥0∞)) (f : Lp 𝕜 p.1 μ) :
    Continuous (fun t : NNReal => (B t).atExponent p f) := by
  let F (t : NNReal) := (B t).atExponent p
  have hF : ∀ t, ‖F t‖ ≤ 1 := fun t => (B t).bound p
  apply orbitContinuous_of_zero F hF (hSem p) f
  apply orbitZero_of_dense F hF (boundedSimpleCore_dense p hp) _ f
  rintro u ⟨v, s, hs, hm, hu, h1, hTop, hv⟩
  exact finiteOrbit_coreZero B₂ B v h1 hTop
    (oneOrbit_at_zero A₂ B₂ B hMass hDom hContA hContB v h1 hs hm hv) p hp u hu

/-- The scale contract includes the coefficient-one bound on the original L² operator. -/
private theorem scale_norm_two {B : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} (A : ScaleMap B) : ‖B‖ ≤ 1 := by
  have he : B = A.atExponent two := by
    apply ContinuousLinearMap.ext
    intro f
    exact (Lp.ext (A.core two f f EventuallyEq.rfl)).symm
  exact he.symm ▸ A.bound two

private theorem top_eq_of_same_preadjoint
    (A B : Lp 𝕜 infinity.1 μ →L[𝕜] Lp 𝕜 infinity.1 μ)
    (a b : Lp 𝕜 one.1 μ →L[𝕜] Lp 𝕜 one.1 μ)
    (ha : ∀ f h, lpInnerPair ENNReal.HolderConjugate.top_one (A f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f (a h))
    (hb : ∀ f h, lpInnerPair ENNReal.HolderConjugate.top_one (B f) h =
      lpInnerPair ENNReal.HolderConjugate.top_one f (b h))
    (he : a = b) : A = B := by
  subst b
  apply ContinuousLinearMap.ext
  intro f
  exact endpoint_separation (A f) (B f) (fun h => (ha f h).trans (hb f h).symm)

section Manifold

variable {𝕝 : Type} [RCLike 𝕝]

open DifferentialGeometry ComplexScalar ScalarOrder
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Use the physical Borel measurable space of the fixed manifold. -/
local instance assemblyMeasurableSpace : MeasurableSpace M := borel M

/-- The physical measurable space has the original topology's Borel structure. -/
local instance assemblyBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The actual Riemannian volume of the manifold is sigma-finite. -/
local instance assemblySigmaFinite (g : SmoothRiemannianMetric I M) :
    SigmaFinite (physicalVolume g) := riemannianVolumeMeasure_sigmaFinite g

variable (g : SmoothRiemannianMetric I M)

/-- The generic conjugate-first Hölder pairing is the fixed physical pairing. -/
private theorem physical_pairing {p q : Exponent} (hpq : ENNReal.HolderConjugate p.1 q.1)
    (u : PhysicalLp g 𝕝 p) (v : PhysicalLp g 𝕝 q) :
    pairing g u v = lpInnerPair hpq u v :=
  (lpInnerPair_integral hpq u v).symm

variable
  (H₂ : NNReal → DomainTwo g 𝕝 →L[𝕝] DomainTwo g 𝕝)
  (R₂ : (r : ℝ) → 0 < r → DomainTwo g 𝕝 →L[𝕝] DomainTwo g 𝕝)
  (HS : ∀ t, ScaleMap (H₂ t)) (RS : ∀ r hr, ScaleMap (R₂ r hr))

/-- Collect the constructed heat and resolvent maps on their exact physical exponent carriers. -/
private def operatorsOfScale : Operators g 𝕝 :=
  ⟨fun p t => (HS t).atExponent p, fun p r hr => (RS r hr).atExponent p⟩

variable
  (hHS : ∀ t u v, ⟪H₂ t u, v⟫_𝕝 = ⟪u, H₂ t v⟫_𝕝)
  (hRS : ∀ r hr u v, ⟪R₂ r hr u, v⟫_𝕝 = ⟪u, R₂ r hr v⟫_𝕝)
  (hHB : ∀ t (c : NNReal) (f : DomainTwo g 𝕝), (∀ᵐ x ∂physicalVolume g, ‖f x‖ ≤ (c : ℝ)) →
    ∀ᵐ x ∂physicalVolume g, ‖H₂ t f x‖ ≤ (c : ℝ))
  (hRB : ∀ r hr (c : NNReal) (f : DomainTwo g 𝕝), (∀ᵐ x ∂physicalVolume g, ‖f x‖ ≤ (c : ℝ)) →
    ∀ᵐ x ∂physicalVolume g, ‖R₂ r hr f x‖ ≤ (c : ℝ))

include hHS hRS hHB hRB in
private theorem physicalDuality :
    Duality g (operatorsOfScale g H₂ R₂ HS RS) := by
  intro p q h f k
  refine ⟨lpInnerPair_integrable h f k, ?_, ?_⟩
  · intro t
    refine ⟨lpInnerPair_integrable h _ _, lpInnerPair_integrable h _ _, ?_⟩
    exact (physical_pairing g h _ _).trans
      ((scaleMap_duality (HS t) (hHS t) (hHB t) p q h f k).trans
        (physical_pairing g h _ _).symm)
  · intro r hr
    refine ⟨lpInnerPair_integrable h _ _, lpInnerPair_integrable h _ _, ?_⟩
    exact (physical_pairing g h _ _).trans
      ((scaleMap_duality (RS r hr) (hRS r hr) (hRB r hr) p q h f k).trans
        (physical_pairing g h _ _).symm)

private abbrev endPair (f : PhysicalLp g 𝕝 infinity) (k : PhysicalLp g 𝕝 one) : 𝕝 :=
  lpInnerPair (p := infinity.1) (q := one.1) ENNReal.HolderConjugate.top_one f k

private theorem pair_eq_endPair (f : PhysicalLp g 𝕝 infinity) (k : PhysicalLp g 𝕝 one) :
    pairing g f k = endPair g f k :=
  physical_pairing g (p := infinity) (q := one) ENNReal.HolderConjugate.top_one f k

private theorem physicalHeatPredual (A : Operators g 𝕝) (hDual : Duality g A)
    (t : NNReal) (f : PhysicalLp g 𝕝 infinity) (k : PhysicalLp g 𝕝 one) :
    endPair g (A.heat infinity t f) k = endPair g f (A.heat one t k) :=
  (pair_eq_endPair g (A.heat infinity t f) k).symm.trans
    ((((hDual infinity one ENNReal.HolderConjugate.top_one f k).2.1 t).2.2).trans
      (pair_eq_endPair g f (A.heat one t k)))

private theorem physicalResPredual (A : Operators g 𝕝) (hDual : Duality g A)
    (r : ℝ) (hr : 0 < r) (f : PhysicalLp g 𝕝 infinity) (k : PhysicalLp g 𝕝 one) :
    endPair g (A.resolvent infinity r hr f) k = endPair g f (A.resolvent one r hr k) :=
  (pair_eq_endPair g (A.resolvent infinity r hr f) k).symm.trans
    ((((hDual infinity one ENNReal.HolderConjugate.top_one f k).2.2 r hr).2.2).trans
      (pair_eq_endPair g f (A.resolvent one r hr k)))

private theorem physicalEnd_time (A : Operators g 𝕝) (hDual : Duality g A)
    (hc : ∀ k : PhysicalLp g 𝕝 one, Continuous (fun t => A.heat one t k))
    (f : PhysicalLp g 𝕝 infinity) (k : PhysicalLp g 𝕝 one) :
    Continuous (fun t => pairing g (A.heat infinity t f) k) := by
  let P := lpInnerPair (p := infinity.1) (q := one.1) ENNReal.HolderConjugate.top_one f
  have h : Continuous (fun t => P (A.heat one t k)) := P.continuous.comp (hc k)
  exact h.congr (fun t => (physicalHeatPredual g A hDual t f k).symm.trans
    (pair_eq_endPair g (A.heat infinity t f) k).symm)

private theorem physicalEnd_sep (f z : PhysicalLp g 𝕝 infinity)
    (h : ∀ k : PhysicalLp g 𝕝 one, pairing g f k = pairing g z k) : f = z :=
  endpoint_separation f z (fun k =>
    (pair_eq_endPair g f k).symm.trans ((h k).trans (pair_eq_endPair g z k)))

private theorem physicalInfinity (A : Operators g 𝕝) (hDual : Duality g A)
    (hc : ∀ k : PhysicalLp g 𝕝 one, Continuous (fun t => A.heat one t k)) : InfinityLaws g A := by
  refine ⟨physicalEnd_time g A hDual hc, ?_, ?_⟩
  · intro f t y hy
    exact physicalEnd_sep g y (A.heat infinity t f) fun k =>
      (hy k).trans (((hDual infinity one ENNReal.HolderConjugate.top_one f k).2.1 t).2.2).symm
  · intro f r hr y hy
    exact physicalEnd_sep g y (A.resolvent infinity r hr f) fun k =>
      (hy k).trans (((hDual infinity one ENNReal.HolderConjugate.top_one f k).2.2 r hr).2.2).symm

private theorem physicalEnd_laplace
    (r : ℝ) (hr : 0 < r)
    (hL : ∀ k : PhysicalLp g 𝕝 one,
      let v : ℝ → PhysicalLp g 𝕝 one := fun t =>
        (r * Real.exp (-r * t)) • (HS (Real.toNNReal t)).atExponent one k
      IntegrableOn v (Ioi (0 : ℝ)) ∧ (RS r hr).atExponent one k = ∫ t in Ioi (0 : ℝ), v t)
    (hH : ∀ t f k,
      endPair g ((HS t).atExponent infinity f) k = endPair g f ((HS t).atExponent one k))
    (hR : ∀ f k, endPair g ((RS r hr).atExponent infinity f) k =
      endPair g f ((RS r hr).atExponent one k))
    (f : PhysicalLp g 𝕝 infinity) (k : PhysicalLp g 𝕝 one) :
    let F : ℝ → 𝕝 := fun t => (r * Real.exp (-r * t)) •
      pairing g ((HS (Real.toNNReal t)).atExponent infinity f) k
    IntegrableOn F (Ioi (0 : ℝ)) ∧
      pairing g ((RS r hr).atExponent infinity f) k = ∫ t in Ioi (0 : ℝ), F t := by
  intro F
  have h := boundedScale_laplace H₂ HS (R₂ r hr) (RS r hr) hH hR r hL f k
  have he (t : ℝ) :=
    pair_eq_endPair g ((HS (Real.toNNReal t)).atExponent infinity f) k
  have hF : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), _ := Eventually.of_forall fun t =>
    congrArg (fun z : 𝕝 => (r * Real.exp (-r * t)) • z) (he t).symm
  exact ⟨h.1.congr hF,
    (pair_eq_endPair g ((RS r hr).atExponent infinity f) k).trans
      (h.2.trans (integral_congr_ae hF))⟩

/-- The actual physical scale satisfies the complete original operator contract. -/
private theorem operatorLawsOfScale
    (hHS : ∀ t u v, ⟪H₂ t u, v⟫_𝕝 = ⟪u, H₂ t v⟫_𝕝)
    (hRS : ∀ r hr u v, ⟪R₂ r hr u, v⟫_𝕝 = ⟪u, R₂ r hr v⟫_𝕝)
    (hHB : ∀ t (c : NNReal) (f : DomainTwo g 𝕝), (∀ᵐ x ∂physicalVolume g, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂physicalVolume g, ‖H₂ t f x‖ ≤ (c : ℝ))
    (hRB : ∀ r hr (c : NNReal) (f : DomainTwo g 𝕝), (∀ᵐ x ∂physicalVolume g, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂physicalVolume g, ‖R₂ r hr f x‖ ≤ (c : ℝ))
    (h0 : ∀ f, H₂ 0 f = f)
    (hSem : ∀ s t f, H₂ (s + t) f = H₂ s (H₂ t f))
    (hC₂ : ∀ f, Continuous (fun t => H₂ t f))
    (hC : ∀ p : Exponent, p.1 ≠ (∞ : ℝ≥0∞) → ∀ f,
      Continuous (fun t => (HS t).atExponent p f))
    (hL₂ : ∀ (r : ℝ) (hr : 0 < r) f, R₂ r hr f =
      ∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) • H₂ (Real.toNNReal t) f) :
    OperatorLaws g (operatorsOfScale g H₂ R₂ HS RS) H₂ R₂ := by
  let A := operatorsOfScale g H₂ R₂ HS RS
  have hScale : CompatibleScale g A := by
    intro p q f k he
    exact ⟨fun t => (HS t).scale p q f k he, fun r hr => (RS r hr).scale p q f k he⟩
  have hCore : CompatibleL2 g A H₂ R₂ := by
    intro p f k he
    exact ⟨fun t => (HS t).core p f k he, fun r hr => (RS r hr).core p f k he⟩
  have hd := physicalDuality g H₂ R₂ HS RS hHS hRS hHB hRB
  have hs := scale_heat_semigroup H₂ HS hHS hHB h0 hSem
  have hnorm := fun t => scale_norm_two (HS t)
  have hL (p : Exponent) (hp : p.1 ≠ (∞ : ℝ≥0∞)) (r : ℝ) (hr : 0 < r) (f : PhysicalLp g 𝕝 p) :
      let k : ℝ → PhysicalLp g 𝕝 p := fun t =>
        (r * Real.exp (-r * t)) • (HS (Real.toNNReal t)).atExponent p f
      IntegrableOn k (Ioi (0 : ℝ)) ∧ (RS r hr).atExponent p f = ∫ t in Ioi (0 : ℝ), k t :=
    finiteScale_laplace H₂ HS hnorm hC₂ (R₂ r hr) (RS r hr) p hp (hC p hp) r hr
      (fun f => (hL₂ r hr f).trans (weightedOrbitMap_apply H₂ hnorm hC₂ r hr f).symm) f
  have hInfinity : InfinityLaws g A := physicalInfinity g A hd (hC one (by simp [one]))
  have hLaplace : LaplaceLaws g A :=
    ⟨hL, fun r hr =>
      physicalEnd_laplace g H₂ R₂ HS RS r hr (hL one (by simp [one]) r hr)
        (fun t => scaleMap_preDual (HS t) (hHS t) (hHB t))
        (scaleMap_preDual (RS r hr) (hRS r hr) (hRB r hr))⟩
  exact ⟨hCore, hScale, fun p t => (HS t).bound p, fun p r hr => (RS r hr).bound p,
    hs.1, hs.2, hC, hd, hInfinity, hLaplace⟩

private theorem operatorExistenceUnique (A B : Operators g 𝕝)
    (hA : CompatibleL2 g A H₂ R₂) (hAd : Duality g A)
    (hB : CompatibleL2 g B H₂ R₂) (hBd : Duality g B) : A = B := by
  have hHeat (p : Exponent) (t : NNReal) (hp : p.1 ≠ (∞ : ℝ≥0∞)) : A.heat p t = B.heat p t := by
    apply finiteExtensionUnique hp
    · exact fun f hf => (hA p _ f hf.coeFn_toLp).1 t
    · exact fun f hf => (hB p _ f hf.coeFn_toLp).1 t
  have hRes (p : Exponent) (r : ℝ) (hr : 0 < r) (hp : p.1 ≠ (∞ : ℝ≥0∞)) :
      A.resolvent p r hr = B.resolvent p r hr := by
    apply finiteExtensionUnique hp
    · exact fun f hf => (hA p _ f hf.coeFn_toLp).2 r hr
    · exact fun f hf => (hB p _ f hf.coeFn_toLp).2 r hr
  have hHeatTop (t : NNReal) : A.heat infinity t = B.heat infinity t :=
    top_eq_of_same_preadjoint _ _ _ _
      (physicalHeatPredual g A hAd t) (physicalHeatPredual g B hBd t)
      (hHeat one t (by simp [one]))
  have hResTop (r : ℝ) (hr : 0 < r) : A.resolvent infinity r hr = B.resolvent infinity r hr :=
    top_eq_of_same_preadjoint _ _ _ _
      (physicalResPredual g A hAd r hr) (physicalResPredual g B hBd r hr)
      (hRes one r hr (by simp [one]))
  have heatEq (p : Exponent) (t : NNReal) : A.heat p t = B.heat p t := by
    by_cases hp : p.1 = (∞ : ℝ≥0∞)
    · have hpi : p = infinity := Subtype.ext hp
      subst p
      exact hHeatTop t
    · exact hHeat p t hp
  have resEq (p : Exponent) (r : ℝ) (hr : 0 < r) : A.resolvent p r hr = B.resolvent p r hr := by
    by_cases hp : p.1 = (∞ : ℝ≥0∞)
    · have hpi : p = infinity := Subtype.ext hp
      subst p
      exact hResTop r hr
    · exact hRes p r hr hp
  have h1 : A.heat = B.heat := funext fun p => funext (heatEq p)
  have h2 : A.resolvent = B.resolvent :=
    funext fun p => funext fun r => funext (resEq p r)
  cases A
  cases B
  cases h1
  cases h2
  rfl

/-- The frozen contract specifies at most one pair for the actual two families of L² maps. -/
private theorem operators_unique (A B : Operators g 𝕝)
    (ha : OperatorLaws g A H₂ R₂) (hb : OperatorLaws g B H₂ R₂) : A = B :=
  operatorExistenceUnique g H₂ R₂ A B ha.1 ha.2.2.2.2.2.2.2.1 hb.1 hb.2.2.2.2.2.2.2.1

end Manifold
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end

/-! # Existence and uniqueness of canonical physical Lp scalar heat -/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

open DifferentialGeometry ComplexScalar ScalarOrder
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat continuous_heat)
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual physical scalar classes use the fixed Borel measure. -/
local instance wholeMeasurableSpace : MeasurableSpace M := borel M

/-- The original topological structure supplies the Borel space. -/
local instance wholeBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The physical measure of the same manifold has a sigma-finite exhaustion. -/
local instance wholeSigmaFinite (g : SmoothRiemannianMetric I M) :
    SigmaFinite (physicalVolume g) := riemannianVolumeMeasure_sigmaFinite g

variable (g : SmoothRiemannianMetric I M) (d : FormData g) (C : Complexify g)

local notation "T₂" => heat g
local notation "R₂" => normalizedResolvent g

private theorem realHeatSym (h : StaticScalarOrderAt g d C) (t : NNReal) :
    ∀ f k, ⟪T₂ t f, k⟫_ℝ = ⟪f, T₂ t k⟫_ℝ :=
  realSymmetric_of_extension g d _ _ (h.2.2.1.1 (T₂ t)).1 (h.2.2.2.2.1.2.2.2.2 t)

private theorem realResSym (h : StaticScalarOrderAt g d C) (r : ℝ) (hr : 0 < r) :
    ∀ f k, ⟪R₂ r hr f, k⟫_ℝ = ⟪f, R₂ r hr k⟫_ℝ :=
  realSymmetric_of_extension g d _ _ (h.2.2.1.1 (R₂ r hr)).1 (h.2.2.2.2.1.2.2.2.1 r hr).2

private theorem complexHeatSym (h : StaticScalarOrderAt g d C) (t : NNReal) :
    ∀ f k, ⟪C (T₂ t) f, k⟫_ℂ = ⟪f, C (T₂ t) k⟫_ℂ :=
  innerSymmetric _ (h.2.2.2.2.1.2.2.2.2 t)

private theorem complexResSym (h : StaticScalarOrderAt g d C) (r : ℝ) (hr : 0 < r) :
    ∀ f k, ⟪C (R₂ r hr) f, k⟫_ℂ = ⟪f, C (R₂ r hr) k⟫_ℂ :=
  innerSymmetric _ (h.2.2.2.2.1.2.2.2.1 r hr).2

private def realHeatScale (h : StaticScalarOrderAt g d C) (t : NNReal) :
    ScaleMap (T₂ t) :=
  let hO := h.2.1.2.1 t
  extendActualMap g _ _ (realHeatSym g d C h t) hO.1 hO.2
    (realModulusTwo g _ hO.1) hO.2.2.1

private def realResScale (h : StaticScalarOrderAt g d C) (r : ℝ) (hr : 0 < r) :
    ScaleMap (R₂ r hr) :=
  let hO := h.2.1.1 r hr
  let hR := normalizedResolvent_order g r hr hO.1
  extendActualMap g _ _ (realResSym g d C h r hr) hR hO.2 (realModulusTwo g _ hR) hO.2.2.1

private def complexHeatScale (h : StaticScalarOrderAt g d C) (t : NNReal) :
    ScaleMap (C (T₂ t)) :=
  let hO := h.2.1.2.1 t
  let hM := h.2.2.2.1
  extendActualMap g _ _ (realHeatSym g d C h t) hO.1 hO.2 (hM.2.2.2.1 t) (hM.2.2.2.2.2.1 t)

private def complexResScale (h : StaticScalarOrderAt g d C) (r : ℝ) (hr : 0 < r) :
    ScaleMap (C (R₂ r hr)) :=
  let hO := h.2.1.1 r hr
  let hM := h.2.2.2.1
  extendActualMap g _ _ (realResSym g d C h r hr) (normalizedResolvent_order g r hr hO.1)
    hO.2 (hM.2.2.1 r hr) (hM.2.2.2.2.1 r hr)

private theorem realHeatMass (h : StaticScalarOrderAt g d C) (t : NNReal)
    (f : RealL2 g) (hf : MemLp (⇑f) 1 (physicalVolume g))
    (hfp : ∀ᵐ x ∂physicalVolume g, 0 ≤ f x) :
    eLpNorm (⇑(T₂ t f)) 1 (physicalVolume g) ≤ eLpNorm (⇑f) 1 (physicalVolume g) :=
  positiveL1Estimate _ (realHeatSym g d C h t) (h.2.1.2.1 t).2.1 (h.2.1.2.1 t).1.2 f hf hfp

private theorem orbitZeroOfCont {V : Type*} [TopologicalSpace V] (z : NNReal → V)
    (hc : Continuous z) {f : V} (h : z 0 = f) : Tendsto z (𝓝 0) (𝓝 f) :=
  h ▸ hc.continuousAt

private theorem realFamily (h : StaticScalarOrderAt g d C) :
    OperatorLaws g
      (operatorsOfScale g T₂ R₂ (realHeatScale g d C h) (realResScale g d C h)) T₂ R₂ := by
  have hHeat (t : NNReal) := h.2.1.2.1 t
  have hR (r : ℝ) (hr : 0 < r) := h.2.1.1 r hr
  have hCont (f : RealL2 g) := orbitZeroOfCont _ (continuous_heat g f) (h.2.1.2.2.1 f)
  have hMod (t : NNReal) := realModulusTwo g _ (hHeat t).1
  have hSem := h.2.1.2.2.2
  have hTime :=
    scale_heat_semigroup T₂ (realHeatScale g d C h) (realHeatSym g d C h)
      (fun t => (hHeat t).2.2.1) h.2.1.2.2.1 hSem
  exact operatorLawsOfScale g T₂ R₂ (realHeatScale g d C h) (realResScale g d C h)
    (realHeatSym g d C h) (realResSym g d C h)
    (fun t => (hHeat t).2.2.1) (fun r hr => (hR r hr).2.2.1)
    h.2.1.2.2.1 hSem (continuous_heat g)
    (scale_heat_continuous T₂ T₂ (realHeatScale g d C h) (realHeatMass g d C h)
      hMod hCont hCont hTime.2)
    (fun r hr f => (realLaplaceTwo g r hr f).2)

private theorem complexFamily (h : StaticScalarOrderAt g d C) :
    OperatorLaws g
      (operatorsOfScale g (fun t => C (T₂ t)) (fun r hr => C (R₂ r hr))
        (complexHeatScale g d C h) (complexResScale g d C h))
      (fun t => C (T₂ t)) (fun r hr => C (R₂ r hr)) := by
  let T (t : NNReal) := C (T₂ t)
  let R (r : ℝ) (hr : 0 < r) := C (R₂ r hr)
  have hM := h.2.2.2.1
  have hReal (f : RealL2 g) := orbitZeroOfCont _ (continuous_heat g f) (h.2.1.2.2.1 f)
  have hCont := complexHeat_continuous g d C h.2.2.1
  have hC (f : ComplexL2 g) := orbitZeroOfCont _ (hCont f) (hM.2.2.2.2.2.2.1 f)
  have hB := hM.2.2.2.2.2.1
  have hSem := hM.2.2.2.2.2.2.2
  have hTime :=
    scale_heat_semigroup T (complexHeatScale g d C h) (complexHeatSym g d C h)
      hB hM.2.2.2.2.2.2.1 hSem
  exact operatorLawsOfScale g T R (complexHeatScale g d C h) (complexResScale g d C h)
    (complexHeatSym g d C h) (complexResSym g d C h)
    hB hM.2.2.2.2.1 hM.2.2.2.2.2.2.1 hSem hCont
    (scale_heat_continuous T₂ T (complexHeatScale g d C h) (realHeatMass g d C h)
      hM.2.2.2.1 hReal hC hTime.2)
    (fun r hr f => (complexLaplaceTwo g d C h.2.2.1
      (fun t => scale_norm_two (complexHeatScale g d C h t)) r hr f).2)

private theorem native_components (h : StaticScalarOrderAt g d C) :
    ComponentLaws g
      (operatorsOfScale g T₂ R₂ (realHeatScale g d C h) (realResScale g d C h))
      (operatorsOfScale g (fun t => C (T₂ t)) (fun r hr => C (R₂ r hr))
        (complexHeatScale g d C h) (complexResScale g d C h)) := by
  have hc := h.2.2.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p t f
    exact ⟨scaleMap_component (realHeatScale g d C h t) (complexHeatScale g d C h t)
      Complex.reCLM (fun v => ((hc (T₂ t)).1.1 v).1) p f,
      scaleMap_component (realHeatScale g d C h t) (complexHeatScale g d C h t)
        Complex.imCLM (fun v => ((hc (T₂ t)).1.1 v).2) p f⟩
  · intro p r hr f
    exact ⟨scaleMap_component (realResScale g d C h r hr) (complexResScale g d C h r hr)
      Complex.reCLM (fun v => ((hc (R₂ r hr)).1.1 v).1) p f,
      scaleMap_component (realResScale g d C h r hr) (complexResScale g d C h r hr)
        Complex.imCLM (fun v => ((hc (R₂ r hr)).1.1 v).2) p f⟩
  · intro p t f
    exact (scaleMap_component (complexHeatScale g d C h t) (realHeatScale g d C h t)
      Complex.ofRealCLM (fun v => ((hc (T₂ t)).1.2.2.1 v).symm) p f).symm
  · intro p r hr f
    exact (scaleMap_component (complexResScale g d C h r hr) (realResScale g d C h r hr)
      Complex.ofRealCLM (fun v => ((hc (R₂ r hr)).1.2.2.1 v).symm) p f).symm

private theorem pairedFamily (h : StaticScalarOrderAt g d C) :
    PairedLpLaws g C
      (operatorsOfScale g T₂ R₂ (realHeatScale g d C h) (realResScale g d C h))
      (operatorsOfScale g (fun t => C (T₂ t)) (fun r hr => C (R₂ r hr))
        (complexHeatScale g d C h) (complexResScale g d C h)) := by
  have hHT (t : NNReal) := realModulusTwo g _ (h.2.1.2.1 t).1
  have hHR (r : ℝ) (hr : 0 < r) :=
    realModulusTwo g _ (normalizedResolvent_order g r hr (h.2.1.1 r hr).1)
  have hM := h.2.2.2.1
  refine ⟨realFamily g d C h, complexFamily g d C h, ?_, ?_, ?_, native_components g d C h⟩
  · intro p f k hf
    exact ⟨fun t => scaleMap_order (realHeatScale g d C h t) (hHT t) p f k hf,
      fun r hr => scaleMap_order (realResScale g d C h r hr) (hHR r hr) p f k hf⟩
  · intro p f
    exact ⟨fun t => scaleMap_modulus (realHeatScale g d C h t)
      (realHeatScale g d C h t) (hHT t) p f,
      fun r hr => scaleMap_modulus (realResScale g d C h r hr)
        (realResScale g d C h r hr) (hHR r hr) p f⟩
  · intro p f
    exact ⟨fun t => scaleMap_modulus (realHeatScale g d C h t)
      (complexHeatScale g d C h t) (hM.2.2.2.1 t) p f,
      fun r hr => scaleMap_modulus (realResScale g d C h r hr)
        (complexResScale g d C h r hr) (hM.2.2.1 r hr) p f⟩

/-- Canonical physical scalar heat on every Banach exponent, with its L¹ predual at infinity. -/
theorem canonicalScalarHeatLp : CanonicalScalarHeatLpOriginal (I := I) (M := M) := by
  intro g
  obtain ⟨d, C, h⟩ := staticScalarOrder (I := I) (M := M) g
  let H (t : NNReal) := C (heat g t)
  let R (r : ℝ) (hr : 0 < r) := C (normalizedResolvent g r hr)
  let A := operatorsOfScale g (heat g) (normalizedResolvent g)
    (realHeatScale g d C h) (realResScale g d C h)
  let B := operatorsOfScale g H R (complexHeatScale g d C h) (complexResScale g d C h)
  have hAB : PairedLpLaws g C A B := pairedFamily g d C h
  refine ⟨d, C, A, B, inferInstance, h, hAB, ?_⟩
  intro A' B' h'
  exact ⟨operators_unique g (heat g) (normalizedResolvent g) A' A h'.1 hAB.1,
    operators_unique g H R B' B h'.2.1 hAB.2.1⟩

/-- The same full result with the independent original model and manifold universes exposed. -/
theorem canonicalScalarHeatLpNative : CanonicalScalarHeatLpNative.{uE,uH,uM} := by
  intro E _ _ _ H _ I M _ _ _ _ _ _
  exact canonicalScalarHeatLp (I := I) (M := M)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarHeatLp

end
