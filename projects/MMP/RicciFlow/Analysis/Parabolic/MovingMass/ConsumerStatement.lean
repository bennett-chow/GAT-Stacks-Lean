/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.NativeStatement
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.MusicalInverse
import RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Unelaborated SOURCE candidates; no kernel-check claim. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
namespace Models
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
/-- Nonconstant compact field strictly inside a genuine curved domain. -/
def roundBump : ContDiffBump (0 : ℂ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
/-- Fixed actual covector; no moving musical identification. -/
def roundCovector : CovectorField 𝓘(ℝ, ℂ) ℂ := fun z => roundBump z • Complex.reCLM
/-- Fixed actual vector for the reverse metric mass. -/
def roundVector : VectorField 𝓘(ℝ, ℂ) ℂ := fun z => (roundBump z : ℝ) • (1 : ℂ)
/-- The canonical shrinking round family and both physical mass laws. -/
def RoundConsumer : Prop :=
  ∃ (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, ℂ)) (M := ℂ) D),
    IsSolutionOn S ∧ Ioo (-1/8 : ℝ) (1/8) ⊆ D.regular ∧
    (∀ t, S.base.metric t = shrinkingMetric t) ∧
    (∀ t ∈ Ioo (-1/8 : ℝ) (1/8), ∀ z, S.scalar t z = 2/(1-2*t)) ∧
    (let Ω := Metric.ball (0 : ℂ) 1
     let C := reversedVectorMass S Ω 0 0 roundVector roundVector
     let Q := covectorMass S Ω 0 roundCovector roundCovector
     0 < C ∧ 0 < Q ∧
     (∀ t ∈ Ioo (-1/8 : ℝ) (1/8),
       covectorMass S Ω t roundCovector roundCovector = Q ∧
       covectorMassDot S Ω t roundCovector roundCovector = 0 ∧
       reversedVectorMass S Ω 0 t roundVector roundVector = (1+2*t)^2*C ∧
       reversedVectorMassDot S Ω 0 t roundVector roundVector = 4*(1+2*t)*C) ∧
     (∀ t ∈ Ioo (-1/8 : ℝ) (1/8), ∀ z,
       density roundMetric (shrinkingMetric t) z = 1-2*t ∧
       (∀ α, covCoefficient roundMetric (shrinkingMetric t) z α = α) ∧
       (∀ v, vecCoefficient roundMetric (shrinkingMetric t) z v = (1-2*t)^2 • v)) ∧
     (∃ (A : nativeDomainL2 roundMetric Ω 0 1 ≃L[ℝ] nativeDomainL2 roundMetric Ω 0 1),
       L2Action roundMetric (shrinkingMetric (1/16)) Ω A ∧ ∀ f, A f = f))
/-- One-dimensional scaling makes the covector coefficient genuinely nonidentity. -/
def ScaledLineConsumer : Prop :=
  let h := euclideanMetric (E := ℝ)
  let g := scaleMetric (4 : ℝ) (by norm_num) h
  let Ω : Set ℝ := Ioo (-1) 1
  (∀ x, density h g x = 2 ∧
    (∀ α, covCoefficient h g x α = (1/2 : ℝ) • α) ∧
    (∀ v, vecCoefficient h g x v = (8 : ℝ) • v)) ∧
  (∃ A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1,
    L2Action h g Ω A ∧ L2InverseAction h g Ω A ∧
    (∀ f, A f = (1/2 : ℝ) • f ∧ A.symm f = (2 : ℝ) • f) ∧
    ∃ f : nativeDomainL2 h Ω 0 1, f ≠ 0 ∧ A f ≠ f) ∧
  (∀ ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1,
    IsNativeInclusion h Ω ι →
    ∃ A₁ : nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1,
      ∀ v, A₁ v = (1/2 : ℝ) • v ∧ ι (A₁ v) = (1/2 : ℝ) • ι v)
/-- Dimension zero is present in the full geometric claim and actual zero tensor fibers. -/
def ZeroDimensionalConsumer : Prop :=
  let Z := EuclideanSpace ℝ (Fin 0)
  (∀ u : CovectorField 𝓘(ℝ, Z) Z, u = 0) ∧
  (∀ D : RealTimeInterval, WholeFamily (I := 𝓘(ℝ, Z)) (M := Z) (D := D))
/-- Empty-domain operators act on the actual zero closed subspaces. -/
def EmptyDomainConsumer : Prop :=
  ∀ (h g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ),
    (∀ f : nativeDomainL2 h (∅ : Set ℝ) 0 1, f = 0) ∧
    (∃ A : nativeDomainL2 h (∅ : Set ℝ) 0 1 ≃L[ℝ] nativeDomainL2 h (∅ : Set ℝ) 0 1,
      L2Action h g ∅ A ∧ L2InverseAction h g ∅ A)
/-- Empty carrier keeps its actual independent manifold context. -/
def EmptyCarrierConsumer : Prop :=
  ∀ hC : ChartedSpace ℝ Empty, letI := hC
  ∀ hM : IsManifold 𝓘(ℝ, ℝ) ∞ Empty, letI := hM
  ∀ D : RealTimeInterval, WholeFamily (I := 𝓘(ℝ, ℝ)) (M := Empty) (D := D)
/-- Both nontrivial geometric models and all degenerate boundaries are mandatory. -/
def ConsumerFamily : Prop :=
  RoundConsumer ∧ ScaledLineConsumer ∧ ZeroDimensionalConsumer ∧
  EmptyDomainConsumer ∧ EmptyCarrierConsumer
/-- Full family, with all universes and all consumers literally joined. -/
def Full : Prop := NativeFull.{uE,uH,uM} ∧ ConsumerFamily
/-- The round reverse mass has positive derivative, derived from its nonzero mass. -/
theorem reverse_round_polynomial (C τ : ℝ) :
    HasDerivAt (fun q : ℝ => (1+2*q)^2*C) (4*(1+2*τ)*C) τ := by
  convert (((hasDerivAt_const τ (1 : ℝ)).add
    ((hasDerivAt_id τ).const_mul 2)).pow 2).mul_const C using 1
  · funext q
    dsimp
  · dsimp
    ring
/-- A nonzero covector cannot be fixed by the scaled-line multiplier. -/
theorem half_smul_ne {W : Type*} [AddCommGroup W] [Module ℝ W]
    {v : W} (hv : v ≠ 0) : (1/2 : ℝ) • v ≠ v := by
  intro he
  have h : ((1/2 : ℝ)-1) • v = 0 := by rw [sub_smul, one_smul, he, sub_self]
  rcases smul_eq_zero.mp h with hc | hz
  · norm_num at hc
  · exact hv hz
end Models

end Pro.MovingMass
