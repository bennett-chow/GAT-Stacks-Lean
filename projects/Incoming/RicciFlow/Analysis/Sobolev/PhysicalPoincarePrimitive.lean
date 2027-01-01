/-
Copyright (c) 2026 Peng Lu, Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import RicciFlow.Analysis.Sobolev.ScalarGlobalWeakGradient
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice
import RicciFlow.Analysis.Sobolev.ScalarH1Truncation
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarWeakH1Realization
import RicciFlow.Analysis.Sobolev.VanishingEnergyCutoffDensity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.UnitBall
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Geometry.Metric.Duality
import Mathlib.Analysis.Normed.Module.Connected
import RicciFlow.Analysis.Sobolev.ScalarChartWeakPartial
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Compactness.SigmaCompact
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.SmoothSobolevBound
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness

/-! # Physical Poincare inequality and finite-energy median primitives

On the original smooth boundaryless manifold, connectedness, finite positive
physical volume, a compact-test Sobolev gain and actual capacity cutoffs imply
one positive Poincare constant and the complete median-primitive conclusions.
Local Rellich compactness, zero-gradient rigidity and local hard truncation are
proved here. No global scalar L2 or desired realization is assumed.

The contract definitions and consumer types retain the approved independent
model, chart and manifold universes. Proof helpers are private. The consumers
include the actual round sphere of positive energy, the inhabited mass-one
point, the empty and disconnected boundaries, and literal closed forms beta+d(v_n)
for an already supplied global finite-energy primitive. This does not produce a
primitive for an arbitrary closed form or prove the geometric equality D = delta_in.
-/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."

noncomputable section ApprovedContract
universe uE uH uM
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

namespace PengPhysicalPoincarePrimitive

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Normalized average for the original physical Riemannian measure. -/
def physicalAverage (g : SmoothRiemannianMetric I M) (f : M → ℝ) : ℝ :=
  (riemannianVolumeMeasure I M g Set.univ).toReal⁻¹ *
    ∫ x, f x ∂riemannianVolumeMeasure I M g

/-- Energy of the given tangent field for the original metric and physical measure. -/
def physicalEnergy (g : SmoothRiemannianMetric I M)
    (G : ∀ x : M, TangentSpace I x) : ℝ :=
  ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g

/-- The original physical measure has finite, strictly positive total mass. -/
def FinitePositiveVolume (g : SmoothRiemannianMetric I M) : Prop :=
  0 < riemannianVolumeMeasure I M g Set.univ ∧
    riemannianVolumeMeasure I M g Set.univ < (∞ : ℝ≥0∞)

/-- Actual weak testing plus local physical L², not global L² of f.
Compact-test integrability is recorded explicitly to exclude a vacuous use
of the Bochner integral's value on a nonintegrable function. -/
def LocalWeakPair (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (G : ∀ x : M, TangentSpace I x) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  AEStronglyMeasurable f μ ∧ HasWeakRiemannianGradLp g f G ∧
  (∀ K : Set M, IsCompact K →
    MemLp f 2 (μ.restrict K) ∧
    MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2 (μ.restrict K)) ∧
  (∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    HasCompactSupport (fun x => (X x : E)) →
      Integrable (fun x => g.inner x (G x) (X x)) μ ∧
      Integrable (fun x => f x * divergenceG g X x) μ)

/-- The given weak gradient has globally square-integrable physical length. -/
def FiniteGradientEnergy (g : SmoothRiemannianMetric I M)
    (G : ∀ x : M, TangentSpace I x) : Prop :=
  MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
    (riemannianVolumeMeasure I M g)

/-- Literal compact-test Sobolev gain q=2*kappa>2 from the manuscript. -/
def CoreSobolev (g : SmoothRiemannianMetric I M) (q C : ℝ) : Prop :=
  2 < q ∧ 0 < C ∧ ∀ f : M → ℝ,
    ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
    MemLp f (ENNReal.ofReal q) (riemannianVolumeMeasure I M g) ∧
    (eLpNorm f (ENNReal.ofReal q) (riemannianVolumeMeasure I M g)).toReal ^ 2 ≤
      C * ((∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) +
        physicalEnergy g (gradFun g f))

/-- Capacity is supplied as the actual smooth compact scalar cutoff family.
No minimal/maximal equality, truncation membership or approximation is assumed. -/
def CapacityCutoffs (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ χ : ℕ → M → ℝ,
    (∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n)) ∧
    (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
    (∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
    Tendsto (fun n => eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)

/-- Connectedness, finite positive volume, compact-test Sobolev gain and capacity cutoffs. -/
def GeometricPremises (g : SmoothRiemannianMetric I M) : Prop :=
  ConnectedSpace M ∧ FinitePositiveVolume g ∧
    (∃ q C : ℝ, CoreSobolev g q C) ∧ CapacityCutoffs g

/-- Both closed half-level sets have at least half the physical volume. -/
def IsPhysicalMedian (g : SmoothRiemannianMetric I M) (f : M → ℝ) (m : ℝ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  μ Set.univ / 2 ≤ μ {x | f x ≤ m} ∧
    μ Set.univ / 2 ≤ μ {x | m ≤ f x}

/-- Finite positive physical volume produces a median of every measurable real function. -/
def MedianExistence (g : SmoothRiemannianMetric I M) : Prop :=
  FinitePositiveVolume g → ∀ f : M → ℝ,
    AEStronglyMeasurable f (riemannianVolumeMeasure I M g) →
      ∃ m : ℝ, IsPhysicalMedian g f m

/-- A zero median controls the average and gives the factor-three variance bound. -/
def MedianVariance (g : SmoothRiemannianMetric I M) : Prop :=
  FinitePositiveVolume g → ∀ u : M → ℝ,
    MemLp u 2 (riemannianVolumeMeasure I M g) → IsPhysicalMedian g u 0 →
    (riemannianVolumeMeasure I M g Set.univ).toReal / 2 *
      (physicalAverage g u) ^ 2 ≤
        (∫ x, (u x - physicalAverage g u) ^ 2 ∂riemannianVolumeMeasure I M g) ∧
    (∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      3 * (∫ x, (u x - physicalAverage g u) ^ 2
        ∂riemannianVolumeMeasure I M g)

/-- Ordinary local compactness of the original manifold supplies the exhaustion;
the vanishing physical-volume tail is also an output. -/
def RegularCompactExhaustion (g : SmoothRiemannianMetric I M) : Prop :=
  FinitePositiveVolume g → ∃ K : ℕ → Set M,
    (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
    (⋃ n, K n) = Set.univ ∧
    Tendsto (fun n => riemannianVolumeMeasure I M g (K n)ᶜ) atTop (𝓝 0)

/-- Concrete identification with the existing native completion and gradient. -/
def RealizesPair (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0)
    (f : M → ℝ) (G : ∀ x : M, TangentSpace I x) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  (fun x => scalarH1ToL2 g a x) =ᵐ[μ] f ∧
  (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ] (fun x => (G x : E)) ∧
  Integrable (fun x => g.inner x (G x) (G x)) μ ∧
  scalarMinimalEnergy g a a = physicalEnergy g G

/-- Required local geometric producer; not supplied compactness data. -/
def LocalRellich (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (K : Set M), IsCompact K → ∀ (a : ℕ → TensorH1Compl g 0 0) (R : ℝ),
    (∀ n, ‖a n‖ ≤ R) → ∃ (σ : ℕ → ℕ) (v : M → ℝ),
      StrictMono σ ∧ MemLp v 2 ((riemannianVolumeMeasure I M g).restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => scalarH1ToL2 g (a (σ n)) x - v x)
        2 ((riemannianVolumeMeasure I M g).restrict K)) atTop (𝓝 0)

/-- Required weak zero-gradient rigidity on the original connected manifold. -/
def ZeroGradientConstant (g : SmoothRiemannianMetric I M) : Prop :=
  ConnectedSpace M → ∀ (f : M → ℝ),
    LocalWeakPair g f (fun _ => 0) →
      ∃ c : ℝ, f =ᵐ[riemannianVolumeMeasure I M g] (fun _ => c)

/-- Required local chain rule before the primitive is known to be L².
The coefficient at the two levels is the existing pinned 1/2 convention. -/
def LocalWeakTruncation (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x), LocalWeakPair g f G →
    (∀ c : ℝ, LocalWeakPair g (fun x => f x - c) G) ∧
    (∀ c R : ℝ, 0 < R →
      LocalWeakPair g (fun x => scalarClip R (f x - c))
        (fun x => scalarClipCoeff R (f x - c) • G x))

/-- An original bounded weak pair is realized using the capacity producer. -/
def BoundedWeakRealization (g : SmoothRiemannianMetric I M) : Prop :=
  FinitePositiveVolume g → CapacityCutoffs g →
    ∀ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x),
      LocalWeakPair g f G → FiniteGradientEnergy g G →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      MemLp f 2 (riemannianVolumeMeasure I M g) ∧
      ∃ a : TensorH1Compl g 0 0, RealizesPair g a f G

/-- Constants and centering belong to the same minimal domain by capacity. -/
def ConstantRealization (g : SmoothRiemannianMetric I M) : Prop :=
  FinitePositiveVolume g → CapacityCutoffs g → ∀ c : ℝ,
    ∃ a : TensorH1Compl g 0 0, RealizesPair g a (fun _ => c) (fun _ => 0)

/-- Extend the compact-test Sobolev bound to the original scalar completion. -/
def NativeSobolevExtension (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ q C : ℝ, CoreSobolev g q C → ∀ a : TensorH1Compl g 0 0,
    MemLp (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q)
      (riemannianVolumeMeasure I M g) ∧
    (eLpNorm (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q)
      (riemannianVolumeMeasure I M g)).toReal ^ 2 ≤ C * ‖a‖ ^ 2

/-- Global compactness is a derived output, never a headline hypothesis. -/
def GlobalCompactness (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (a : ℕ → TensorH1Compl g 0 0) (R : ℝ), (∀ n, ‖a n‖ ≤ R) →
    ∃ (σ : ℕ → ℕ) (v : Lp ℝ 2 (riemannianVolumeMeasure I M g)),
      StrictMono σ ∧ Tendsto (fun n => scalarH1ToL2 g (a (σ n))) atTop (𝓝 v)

/-- Mean-zero variance is controlled by the same native minimal energy. -/
def NativePoincare (g : SmoothRiemannianMetric I M) (CP : ℝ) : Prop :=
  ∀ a : TensorH1Compl g 0 0,
    (∫ x, (scalarH1ToL2 g a x - physicalAverage g (scalarH1ToL2 g a)) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤ CP * scalarMinimalEnergy g a a

/-- The physical variance bound for an original globally square-integrable weak pair. -/
def OriginalPoincare (g : SmoothRiemannianMetric I M) (CP : ℝ) : Prop :=
  ∀ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x), LocalWeakPair g f G →
    MemLp f 2 (riemannianVolumeMeasure I M g) → FiniteGradientEnergy g G →
    (∫ x, (f x - physicalAverage g f) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      CP * physicalEnergy g G

/-- Physical statement of the original finite-energy primitive conclusion. -/
def OriginalPrimitiveResult (g : SmoothRiemannianMetric I M) (CP : ℝ)
    (f : M → ℝ) (G : ∀ x : M, TangentSpace I x) (m : ℝ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsPhysicalMedian g f m ∧ MemLp (fun x => f x - m) 2 μ ∧
  (∫ x, (f x - m) ^ 2 ∂μ) ≤ 3 * CP * physicalEnergy g G ∧
  ∃ v : ℕ → M → ℝ,
    (∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n)) ∧
    Tendsto (fun n => eLpNorm (fun x => v n x - (f x - m)) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x)))
      2 μ) atTop (𝓝 0)

/-- Full native primitive and the SAME hard-clipped sequence, including means,
half-volume inequalities, exact gradient and full form-norm convergence. -/
def NativePrimitiveResult (g : SmoothRiemannianMetric I M) (CP : ℝ)
    (f : M → ℝ) (G : ∀ x : M, TangentSpace I x) (m : ℝ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let fN := fun n : ℕ => fun x => scalarClip ((n : ℝ) + 1) (f x - m)
  OriginalPrimitiveResult g CP f G m ∧
  ∃ (a : TensorH1Compl g 0 0) (b : ℕ → TensorH1Compl g 0 0),
    RealizesPair g a (fun x => f x - m) G ∧
    (∀ n, RealizesPair g (b n) (fN n)
      (fun x => scalarClipCoeff ((n : ℝ) + 1) (f x - m) • G x)) ∧
    (∀ n, MemLp (fN n) 2 μ ∧ IsPhysicalMedian g (fN n) 0 ∧
      (μ Set.univ).toReal / 2 * (physicalAverage g (fN n)) ^ 2 ≤
        (∫ x, (fN n x - physicalAverage g (fN n)) ^ 2 ∂μ) ∧
      (∫ x, fN n x ^ 2 ∂μ) ≤
        3 * (∫ x, (fN n x - physicalAverage g (fN n)) ^ 2 ∂μ) ∧
      (∫ x, (fN n x - physicalAverage g (fN n)) ^ 2 ∂μ) ≤
        CP * scalarMinimalEnergy g (b n) (b n) ∧
      scalarMinimalEnergy g (b n) (b n) ≤ physicalEnergy g G) ∧
    Tendsto b atTop (𝓝 a) ∧
    Tendsto (fun n => ‖scalarH1ToL2 g (b n - a)‖ ^ 2 +
      scalarMinimalEnergy g (b n - a) (b n - a)) atTop (𝓝 0) ∧
    (∃ (v : ℕ → M → ℝ)
      (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n)),
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩) atTop (𝓝 a) ∧
      Tendsto (fun n => eLpNorm (fun x => v n x - (f x - m)) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x)))
        2 μ) atTop (𝓝 0)) ∧
    (∀ c : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g c x) =ᵐ[μ] (fun x => f x - m) → c = a)

/-- Produce one positive constant for the physical Poincare and primitive conclusions. -/
def OriginalContract (g : SmoothRiemannianMetric I M) : Prop :=
  GeometricPremises g → ∃ CP : ℝ, 0 < CP ∧ OriginalPoincare g CP ∧
    ∀ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x),
      LocalWeakPair g f G → FiniteGradientEnergy g G →
      ∃ m : ℝ, OriginalPrimitiveResult g CP f G m

/-- Produce one constant for the native and original conclusions and exact realization. -/
def NativeContract (g : SmoothRiemannianMetric I M) : Prop :=
  GeometricPremises g → ∃ CP : ℝ, 0 < CP ∧
    NativePoincare g CP ∧ OriginalPoincare g CP ∧
    ∀ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x),
      LocalWeakPair g f G → FiniteGradientEnergy g G →
      ∃ m : ℝ, NativePrimitiveResult g CP f G m

/-- The failure boundary is expressed on the actual manifold/physical measure:
two positive-volume clopen components support a zero-energy nonconstant test. -/
def DisconnectedBoundary (g : SmoothRiemannianMetric I M) : Prop :=
  FinitePositiveVolume g → CapacityCutoffs g →
    ∀ A : Set M, IsClopen A →
      0 < riemannianVolumeMeasure I M g A →
      0 < riemannianVolumeMeasure I M g Aᶜ →
      ∃ a : TensorH1Compl g 0 0,
        RealizesPair g a (A.indicator (fun _ => (1 : ℝ))) (fun _ => 0) ∧
        0 < (∫ x, (scalarH1ToL2 g a x - physicalAverage g (scalarH1ToL2 g a)) ^ 2
          ∂riemannianVolumeMeasure I M g) ∧
        ∀ CP : ℝ, ¬ NativePoincare g CP

/-- One whole family: no local compactness, zero-gradient or truncation target
is passed to the headline as an assumed producer. -/
def CompleteNativeFamily (g : SmoothRiemannianMetric I M) : Prop :=
  RegularCompactExhaustion g ∧ LocalRellich g ∧ ZeroGradientConstant g ∧
  LocalWeakTruncation g ∧ MedianExistence g ∧ MedianVariance g ∧
  BoundedWeakRealization g ∧ ConstantRealization g ∧ NativeSobolevExtension g ∧
  (GeometricPremises g → GlobalCompactness g) ∧
  NativeContract g ∧ OriginalContract g ∧ DisconnectedBoundary g

end PengPhysicalPoincarePrimitive

end ApprovedContract

noncomputable section ApprovedConsumers
universe uE uH uM
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace PengPhysicalPoincarePrimitive

/-- The actual three-dimensional Euclidean ambient space of the round two-sphere. -/
abbrev SphereAmbient := EuclideanSpace ℝ (Fin 3)
/-- The actual unit sphere subtype in three-dimensional Euclidean space. -/
abbrev SphereModel := Metric.sphere (0 : SphereAmbient) 1
/-- The native ambient rank equality required by the round two-sphere metric. -/
local instance : Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp⟩

/-- The original round Riemannian metric on the actual two-sphere. -/
def sphereMetric : SmoothRiemannianMetric (𝓡 2) SphereModel :=
  DifferentialGeometry.Geometry.roundMetric (E := SphereAmbient) (n := 2)

/-- The first Euclidean coordinate restricted to the actual round two-sphere. -/
def sphereHeight (x : SphereModel) : ℝ := x.val 0

/-- All geometric data and positive energy are produced, not assumed from a
record. This is the actual round two-sphere and its nonconstant height. -/
def SphereConsumer : Prop :=
  CompactSpace SphereModel ∧ ConnectedSpace SphereModel ∧
  GeometricPremises sphereMetric ∧
  ContMDiff (𝓡 2) 𝓘(ℝ) ∞ sphereHeight ∧
  (∃ x y : SphereModel, sphereHeight x ≠ sphereHeight y) ∧
  LocalWeakPair sphereMetric sphereHeight (gradFun sphereMetric sphereHeight) ∧
  FiniteGradientEnergy sphereMetric (gradFun sphereMetric sphereHeight) ∧
  0 < physicalEnergy sphereMetric (gradFun sphereMetric sphereHeight) ∧
  (NativeContract sphereMetric → ∃ CP : ℝ, 0 < CP ∧
    NativePoincare sphereMetric CP ∧
    ∃ m : ℝ, NativePrimitiveResult sphereMetric CP sphereHeight
      (gradFun sphereMetric sphereHeight) m)

/-- The inhabited zero-dimensional Euclidean manifold. -/
abbrev PointModel := EuclideanSpace ℝ (Fin 0)
/-- The original Euclidean metric on the zero-dimensional point model. -/
def pointMetric : SmoothRiemannianMetric 𝓘(ℝ, PointModel) PointModel :=
  DifferentialGeometry.euclideanMetric

/-- Inhabited rank zero has physical mass one. It is not the empty model. -/
def PointConsumer : Prop :=
  Nonempty PointModel ∧ ConnectedSpace PointModel ∧ CompactSpace PointModel ∧
  riemannianVolumeMeasure 𝓘(ℝ, PointModel) PointModel pointMetric Set.univ = 1 ∧
  GeometricPremises pointMetric ∧ NativePoincare pointMetric 1 ∧
  (∀ c : ℝ, LocalWeakPair pointMetric (fun _ => c) (fun _ => 0) ∧
    FiniteGradientEnergy pointMetric (fun _ => 0)) ∧
  (NativeContract pointMetric → ∀ c : ℝ, ∃ CP : ℝ, 0 < CP ∧
    NativePrimitiveResult pointMetric CP (fun _ => c) (fun _ => 0) c)

section OriginalManifold
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Evaluate a smooth one-form as its native continuous covector. -/
def formCovector (β : DifferentialForm I M 1) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm (β x)

/-- The original metric dual norm of a continuous covector. -/
def covectorLength (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  Real.sqrt (α (metricSharp g x α.toLinearMap))

/-- Consumer of an ALREADY supplied global primitive, on the same physical
manifold. No Albanese representation, klt extension or existence of a global
primitive for an arbitrary closed form is asserted by this scalar family. -/
def ClosedFormApproximation [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) : Prop :=
  NativeContract g → GeometricPremises g →
  ∀ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x),
    LocalWeakPair g f G → FiniteGradientEnergy g G →
    ∀ β : DifferentialForm I M 1, DifferentialForm.exteriorDerivative β = 0 →
    (∃ C : ℝ, ∀ x, covectorLength g x (formCovector β x) ≤ C) →
    let α := fun x => formCovector β x + g.inner x (G x)
    MemLp (fun x => covectorLength g x (α x)) 2 (riemannianVolumeMeasure I M g) ∧
    ∃ (v : ℕ → C^∞⟮I, M; ℝ⟯) (αn : ℕ → DifferentialForm I M 1),
      (∀ n, HasCompactSupport (v n : M → ℝ)) ∧
      (∀ n, αn n = β + DifferentialForm.exteriorDerivative
        (DifferentialForm.ofFunctionMap (v n))) ∧
      (∀ n, DifferentialForm.exteriorDerivative (αn n) = 0) ∧
      (∀ n, ∃ C : ℝ, ∀ x, covectorLength g x (formCovector (αn n) x) ≤ C) ∧
      Tendsto (fun n => eLpNorm
        (fun x => covectorLength g x (formCovector (αn n) x - α x))
        2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)

/-- An empty carrier fails the positive-volume headline hypothesis. -/
def EmptyBoundary (g : SmoothRiemannianMetric I M) : Prop :=
  IsEmpty M → riemannianVolumeMeasure I M g Set.univ = 0 ∧
    ¬ FinitePositiveVolume g

/-- The entire native family together with closed-form and boundary/model consumers. -/
def CompleteWithConsumers [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) : Prop :=
  CompleteNativeFamily g ∧ ClosedFormApproximation g ∧ EmptyBoundary g ∧
    SphereConsumer ∧ PointConsumer

end OriginalManifold
end PengPhysicalPoincarePrimitive

end ApprovedConsumers

noncomputable section Proofs
universe uE uH uM
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Sobolev

namespace PengPhysicalPoincarePrimitive

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The original finite-volume manifold admits a compact exhaustion with vanishing tails. -/
theorem regularCompactExhaustion (g : SmoothRiemannianMetric I M) :
    RegularCompactExhaustion g := by
  intro hvol
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  refine ⟨K, K.isCompact, K.subset_interior_succ, K.iUnion_eq, ?_⟩
  have ht := tendsto_measure_iInter_atTop
    (μ := riemannianVolumeMeasure I M g) (s := fun n : ℕ => (K n)ᶜ)
    (fun n => (K.isCompact n).isClosed.measurableSet.compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.mpr (K.subset h))
    ⟨0, (measure_mono (subset_univ _) |>.trans_lt hvol.2).ne⟩
  simpa only [← compl_iUnion, K.iUnion_eq, compl_univ, measure_empty,
    Function.comp_def] using ht

omit [I.Boundaryless] in
/-- Empty manifolds have zero physical volume and cannot satisfy positive volume. -/
theorem emptyBoundary (g : SmoothRiemannianMetric I M) : EmptyBoundary g := by
  intro h
  let : IsEmpty M := h
  have hz : riemannianVolumeMeasure I M g Set.univ = 0 := by
    have he : (Set.univ : Set M) = ∅ := by
      ext x
      exact isEmptyElim x
    rw [he, measure_empty]
  exact ⟨hz, fun hv => by simpa only [hz, lt_self_iff_false] using hv.1⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Canonical coordinate partials give an actual Euclidean weak Sobolev witness
on any relatively compact open chart domain. No unit-ball or positive-rank
hypothesis is used until applying the corresponding Euclidean theorem. -/
private def scalarChartWeakWitness (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) :
    DeGiorgi.MemW1pWitness 2
      (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ)
      O where
  memLp := Lp.memLp _
  weakGrad y := WithLp.toLp 2 (fun i => scalarChartPartial g α hO hOc hOs i a y)
  weakGrad_component_memLp i := Lp.memLp (scalarChartPartial g α hO hOc hOs i a)
  isWeakGrad i := scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a i

/-- The vector L2 seminorm is bounded by the sum of its coordinate seminorms,
including dimension zero. -/
private theorem euclidean_eLpNorm_two_le_sum {X : Type*} [MeasurableSpace X]
    {d : ℕ} {μ : Measure X} (F : X → EuclideanSpace ℝ (Fin d))
    (hF : MemLp F 2 μ) :
    eLpNorm F 2 μ ≤ ∑ i, eLpNorm (fun x => F x i) 2 μ := by
  have hpoint : ∀ᵐ x ∂μ, ‖F x‖ ≤ ∑ i, ‖F x i‖ := by
    filter_upwards with x
    have hs : F x = ∑ i, EuclideanSpace.single i (F x i) := by
      ext i
      simp
    calc
      ‖F x‖ = ‖∑ i, EuclideanSpace.single i (F x i)‖ := congrArg norm hs
      _ ≤ ∑ i, ‖EuclideanSpace.single i (F x i)‖ := norm_sum_le _ _
      _ = ∑ i, ‖F x i‖ := by simp
  calc
    eLpNorm F 2 μ ≤ eLpNorm (fun x => ∑ i, ‖F x i‖) 2 μ :=
      eLpNorm_mono_ae_real hF.aestronglyMeasurable hpoint
    _ ≤ ∑ i, eLpNorm (fun x => ‖F x i‖) 2 μ := by
      convert eLpNorm_sum_le (μ := μ) (s := Finset.univ)
        (f := fun i x => ‖F x i‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2) using 1
      congr 1
      ext x
      simp
    _ = ∑ i, eLpNorm (fun x => F x i) 2 μ := by
      congr 1
      ext i
      exact eLpNorm_norm _ (hF.eval_piLp i).aestronglyMeasurable

/-- A single finite chart constant bounds both the scalar and the actual weak
coordinate gradient of every native H1 element. -/
private theorem scalarChartWeakWitness_bounds (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : TensorH1Compl g 0 0,
      eLpNorm (chartRestrictionLp g α hO.measurableSet hOc hOs 2
        (scalarH1ToL2 g a) : Eucl → ℝ) 2 (volume.restrict O) ≤
          ENNReal.ofReal (C * ‖a‖) ∧
      (∑ i, eLpNorm (fun y => (scalarChartWeakWitness g α hO hOc hOs a).weakGrad y i)
        2 (volume.restrict O)) ≤ ENNReal.ofReal (C * ‖a‖) ∧
      eLpNorm (scalarChartWeakWitness g α hO hOc hOs a).weakGrad
        2 (volume.restrict O) ≤ ENNReal.ofReal (C * ‖a‖) := by
  let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let D := scalarChartPartial g α hO hOc hOs
  let C := ‖Q‖ + ∑ i, ‖D i‖
  have hsum : 0 ≤ ∑ i, ‖D i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨C, add_nonneg (norm_nonneg _) hsum, ?_⟩
  intro a
  have hb (T : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (volume.restrict O)) :
      eLpNorm (T a : Eucl → ℝ) 2 (volume.restrict O) ≤
        ENNReal.ofReal (‖T‖ * ‖a‖) := by
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (T.le_opNorm a)
  have hc : (∑ i, eLpNorm (D i a : Eucl → ℝ) 2 (volume.restrict O)) ≤
      ENNReal.ofReal (C * ‖a‖) := by
    calc
      _ ≤ ∑ i, ENNReal.ofReal (‖D i‖ * ‖a‖) :=
        Finset.sum_le_sum (fun i _ => hb (D i))
      _ = ENNReal.ofReal ((∑ i, ‖D i‖) * ‖a‖) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ ENNReal.ofReal (C * ‖a‖) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (norm_nonneg Q)) (norm_nonneg a))
  refine ⟨(hb Q).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) (norm_nonneg a))), hc, ?_⟩
  exact (euclidean_eLpNorm_two_le_sum _
    (scalarChartWeakWitness g α hO hOc hOs a).weakGrad_memLp).trans hc

/-- Multiplication by a fixed smooth cutoff preserves uniform scalar and
coordinate-gradient L2 bounds. The derivative constant is explicit. -/
private theorem cutoff_witness_bounds {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {η u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) {C : ℝ} (hC : 0 ≤ C)
    (hηb : ∀ x, |η x| ≤ 1) (hDb : ∀ x, ‖fderiv ℝ η x‖ ≤ C)
    (hw : DeGiorgi.MemW1pWitness 2 u Ω) {A : ℝ≥0∞}
    (hu : eLpNorm u 2 (volume.restrict Ω) ≤ A)
    (hG : ∀ i, eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict Ω) ≤ A) :
    let hv := hw.mulSmoothBoundedP (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hΩ hη zero_le_one hC hηb hDb
    eLpNorm (fun x => η x * u x) 2 (volume.restrict Ω) ≤ A ∧
    ∀ i, eLpNorm (fun x => hv.weakGrad x i) 2 (volume.restrict Ω) ≤
      (1 + ENNReal.ofReal C) * A := by
  dsimp only
  have hm {v : EuclideanSpace ℝ (Fin d) → ℝ}
      (hv : AEStronglyMeasurable v (volume.restrict Ω)) :
      eLpNorm (fun x => η x * v x) 2 (volume.restrict Ω) ≤
        eLpNorm v 2 (volume.restrict Ω) := by
    apply eLpNorm_mono_ae (hη.continuous.aestronglyMeasurable.mul hv)
    exact Eventually.of_forall fun x => by
      change ‖η x * v x‖ ≤ ‖v x‖
      simpa only [norm_mul, Real.norm_eq_abs, one_mul] using
        mul_le_mul_of_nonneg_right (hηb x) (abs_nonneg (v x))
  refine ⟨(hm hw.memLp.aestronglyMeasurable).trans hu, ?_⟩
  intro i
  have hderiv : Continuous (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : eLpNorm (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
      2 (volume.restrict Ω) ≤ ENNReal.ofReal C * A := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hderiv.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable) ?_ 2).trans
      (mul_le_mul' le_rfl hu)
    exact Eventually.of_forall fun x => by
      change ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖ ≤ C * ‖u x‖
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hi : ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ η x‖ := by
        simpa using (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      exact hi.trans (hDb x)
  change eLpNorm (fun x => η x * hw.weakGrad x i +
    (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) 2 (volume.restrict Ω) ≤ _
  calc
    _ ≤ eLpNorm (fun x => η x * hw.weakGrad x i) 2 (volume.restrict Ω) +
        eLpNorm (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
          2 (volume.restrict Ω) := eLpNorm_add_le (by norm_num)
    _ ≤ A + ENNReal.ofReal C * A :=
      add_le_add ((hm (hw.weakGrad_component_memLp i).aestronglyMeasurable).trans (hG i)) hd
    _ = (1 + ENNReal.ofReal C) * A := by rw [add_mul, one_mul]

/-- Interior compactness for genuine Euclidean weak H1 witnesses on a bounded
open set. The proof first creates compact support and then applies zero-trace
Rellich; no boundary condition is imposed on the original functions. -/
private theorem euclidean_rellich_compact_subset {d : ℕ} [NeZero d]
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hK : IsCompact K) (hKO : K ⊆ Ω)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : ∀ n, DeGiorgi.MemW1pWitness 2 (u n) Ω) {R : ℝ}
    (hu : ∀ n, eLpNorm (u n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hG : ∀ n i, eLpNorm (fun x => (hw n).weakGrad x i) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal R) :
    ∃ (σ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono σ ∧ MemLp v 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => u (σ n) x - v x) 2
        (volume.restrict K)) atTop (𝓝 0) := by
  classical
  obtain ⟨δ, η, _, _, hη, hηc, hηrange, hηone, hηsub⟩ :=
    Euclidean.exists_smooth_cutoff_with_neighborhood hK hΩ hKO
  obtain ⟨C, hC⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hηc.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ η 0)).trans (hC 0)
  have hηb : ∀ x, |η x| ≤ 1 := fun x => by
    have hx := hηrange (mem_range_self x)
    simpa only [abs_of_nonneg hx.1] using hx.2
  let w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x => η x * u n x
  let hwη (n : ℕ) := (hw n).mulSmoothBoundedP (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ hη zero_le_one hC0 hηb hC
  have hc (n : ℕ) : HasCompactSupport (w n) := hηc.mul_right
  have hs (n : ℕ) : tsupport (w n) ⊆ Ω := (tsupport_smul_subset_left η (u n)).trans hηsub
  have hm (n : ℕ) : DeGiorgi.MemW01p 2 (w n) Ω := by
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ
      (by norm_num : (1 : ℝ) < 2) (by simpa using (hwη n).memW1p) (hc n) (hs n)
  have hb (n : ℕ) := cutoff_witness_bounds hΩ hη hC0 hηb hC (hw n) (hu n) (hG n)
  let A : ℝ≥0∞ := ENNReal.ofReal R
  let B : ℝ≥0∞ := (1 + ENNReal.ofReal C) * A
  let S : ℝ≥0∞ := A + d * B
  have hS : S ≠ ⊤ := by
    dsimp [S, A, B]
    finiteness
  have hfun (n : ℕ) : eLpNorm (w n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal S.toReal := by
    rw [ENNReal.ofReal_toReal hS]
    exact (hb n).1.trans (le_add_right le_rfl)
  have hgrad (n : ℕ) :
      (∑ i, eLpNorm (fun x => (Classical.choose (hm n).2).weakGrad x i)
        2 (volume.restrict Ω)) ≤ ENNReal.ofReal S.toReal := by
    rw [ENNReal.ofReal_toReal hS]
    have heq := DeGiorgi.MemW1pWitness.ae_eq hΩ (Classical.choose (hm n).2) (hwη n)
    calc
      _ ≤ ∑ _i : Fin d, B := by
        apply Finset.sum_le_sum
        intro i _
        rw [eLpNorm_congr_ae (heq.mono fun x hx => congrArg (fun z => z i) hx)]
        exact (hb n).2 i
      _ = d * B := by simp
      _ ≤ S := le_add_left le_rfl
  obtain ⟨σ, hσ, v, hv, hlim⟩ := rellich_kondrachov_W01p_seq hΩ hΩb
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hm hfun hgrad
  refine ⟨σ, v, hσ, hv.mono_measure (Measure.restrict_mono_set volume hKO), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro n
  calc
    eLpNorm (fun x => u (σ n) x - v x) 2 (volume.restrict K) =
        eLpNorm (fun x => w (σ n) x - v x) 2 (volume.restrict K) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp only [w, hηone x (Metric.self_subset_cthickening K hx), one_mul]
    _ ≤ eLpNorm (fun x => w (σ n) x - v x) 2 (volume.restrict Ω) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hKO)

/-- In rank zero Euclidean volume is the mass-one Dirac measure. Compactness
therefore follows from scalar Bolzano-Weierstrass, without a positive-rank theorem. -/
private theorem euclidean_rellich_rank_zero
    {Ω K : Set (EuclideanSpace ℝ (Fin 0))} (hKO : K ⊆ Ω)
    (u : ℕ → EuclideanSpace ℝ (Fin 0) → ℝ) {R : ℝ}
    (hu : ∀ n, eLpNorm (u n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R) :
    ∃ (σ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 0) → ℝ),
      StrictMono σ ∧ MemLp v 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => u (σ n) x - v x) 2
        (volume.restrict K)) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · subst K
    refine ⟨id, fun _ => 0, strictMono_id, by simp, ?_⟩
    simp
  · have hKu : K = univ := Subsingleton.eq_univ_of_nonempty hK
    have hOu : Ω = univ := Set.eq_univ_of_subset hKO hKu
    rw [hKu, Measure.restrict_univ, volume_euclideanSpace_eq_dirac (Fin 0)]
    have hb (n : ℕ) : u n 0 ∈ Metric.closedBall (0 : ℝ) (max R 0) := by
      have hn := hu n
      rw [hOu, Measure.restrict_univ, volume_euclideanSpace_eq_dirac (Fin 0),
        eLpNorm_dirac _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hn
      have hn' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      simpa only [Metric.mem_closedBall, dist_zero_right, toReal_enorm,
        ENNReal.toReal_ofReal', max_comm] using hn'
    obtain ⟨c, _, σ, hσ, ht⟩ := (isCompact_closedBall (0 : ℝ) (max R 0)).tendsto_subseq hb
    refine ⟨σ, fun _ => c, hσ, memLp_const c, ?_⟩
    simpa only [eLpNorm_dirac _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0),
      Function.comp_def, sub_self, enorm_zero] using (ht.sub_const c).enorm

/-- Euclidean interior Rellich, with the zero-dimensional case supplied separately. -/
private theorem euclidean_rellich_compact_subset_all_ranks {d : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hK : IsCompact K) (hKO : K ⊆ Ω)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : ∀ n, DeGiorgi.MemW1pWitness 2 (u n) Ω) {R : ℝ}
    (hu : ∀ n, eLpNorm (u n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hG : ∀ n i, eLpNorm (fun x => (hw n).weakGrad x i) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal R) :
    ∃ (σ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono σ ∧ MemLp v 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => u (σ n) x - v x) 2
        (volume.restrict K)) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · subst d
    exact euclidean_rellich_rank_zero hKO u hu
  · let : NeZero d := ⟨hd⟩
    exact euclidean_rellich_compact_subset hΩ hΩb hK hKO u hw hu hG

/-- Native H1-bounded sequences have strongly convergent scalar chart restrictions
on every compact subset of a relatively compact open chart domain, in all ranks. -/
private theorem scalarChartLocalRellich (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {K : Set Eucl} (hK : IsCompact K) (hKO : K ⊆ O)
    (a : ℕ → TensorH1Compl g 0 0) {R : ℝ} (ha : ∀ n, ‖a n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (v : Eucl → ℝ), StrictMono σ ∧ MemLp v 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g (a (σ n))) x -
          v x) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := scalarChartWeakWitness_bounds g α hO hOc hOs
  let u (n : ℕ) : Eucl → ℝ :=
    chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g (a n))
  let hw (n : ℕ) := scalarChartWeakWitness g α hO hOc hOs (a n)
  have hbound (n : ℕ) : ENNReal.ofReal (C * ‖a n‖) ≤ ENNReal.ofReal (C * R) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ha n) hC)
  apply euclidean_rellich_compact_subset_all_ranks hO
    (hOc.isBounded.subset subset_closure) hK hKO u hw
  · exact fun n => (hb (a n)).1.trans (hbound n)
  · intro n i
    exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      ((hb (a n)).2.1.trans (hbound n))

section LocalMeasureComparison

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
open DifferentialGeometry.Tensor.Coordinates

omit [I.Boundaryless] in
/-- Physical volume restricted to a precompact chart domain is the actual
chart-density measure. -/
private theorem physical_volume_restrict_chart_domain
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    (riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) =
      (((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' O)).withDensity
        (fun y => ENNReal.ofReal (chartDensityOnE g α y))).map (extChartAt I α).symm := by
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let K := (extChartAt I α).symm '' (e.symm '' closure O)
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    obtain ⟨y', hy', he⟩ := hOs (subset_closure hy)
    exact e.injective he ▸ hy'
  have hDs : e.symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  have hK : IsCompact K :=
    (hOc.image e.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono hDs)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (hDs hy)
  have hW : IsOpen W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact hc.isOpen_inter_preimage (chartAt H α).open_source (hO.preimage e.continuous)
  have hWK : W ⊆ K := by
    rintro x ⟨hx, hxo⟩
    refine ⟨extChartAt I α x, ⟨e (extChartAt I α x), subset_closure hxo, ?_⟩, ?_⟩
    · exact e.symm_apply_apply _
    · exact (extChartAt I α).left_inv (by simpa only [extChartAt_source_eq_chartAt_source] using hx)
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      (chartLocalMeasure g α).restrict W := by
    rw [← Measure.restrict_restrict_of_subset hWK,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs,
      Measure.restrict_restrict_of_subset hWK]
  have hm : AEMeasurable (extChartAt I α).symm
      (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
        (fun y => ENNReal.ofReal (chartDensityOnE g α y))) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hset : (extChartAt I α).symm ⁻¹' W ∩ (extChartAt I α).target = A := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      change (extChartAt I α).symm y ∈ (chartAt H α).source ∧
        extChartAt I α ((extChartAt I α).symm y) ∈ A at hy
      simpa only [(extChartAt I α).right_inv hyt] using hy.2
    · intro hy
      have hyt := hAs hy
      refine ⟨⟨?_, ?_⟩, hyt⟩
      · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hyt
      · change extChartAt I α ((extChartAt I α).symm y) ∈ A
        rwa [(extChartAt I α).right_inv hyt]
  change (riemannianVolumeMeasure I M g).restrict W = _
  rw [hvol, chartLocalMeasure_def]
  change (Measure.map (extChartAt I α).symm
    (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
      (fun y => ENNReal.ofReal (chartDensityOnE g α y)))).restrict W = _
  rw [Measure.restrict_map_of_aemeasurable hm hW.measurableSet,
    restrict_withDensity', Measure.restrict_restrict'
      (measurableSet_extChartAt_target (I := I) α), hset]

omit [I.Boundaryless] in
/-- The actual raw chart representative of a physical L2 function belongs to local Euclidean L2. -/
private theorem physical_raw_chart_memLp
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) (α : M) {O : Set Eucl}
    (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (Chart.chartPushedRaw I α u) 2 (volume.restrict O) := by
  let U := hu.toLp u
  have h₁ := chartRestrictionLp_coeFn g α hO hOc hOs 2 U
  have h₂ := ae_chartInverse_of_ae g α hO hOc hOs hu.coeFn_toLp
  apply MemLp.ae_eq (hf_Lp := Lp.memLp (chartRestrictionLp g α hO hOc hOs 2 U))
  filter_upwards [h₁, h₂, ae_restrict_mem hO] with z hz₁ hz₂ hz
  rw [hz₁, hz₂, Chart.chartPushedRaw_apply_of_mem α u (hOs (subset_closure hz))]

omit [I.Boundaryless] in
/-- A local upper density bound compares physical L2 with raw chart L2
for functions supported in the chart domain. -/
private theorem exists_physical_scalar_chart_bound
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : M → ℝ),
      MemLp f 2 (riemannianVolumeMeasure I M g) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ ((chartAt H α).source ∩
          (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) → f x = 0) →
      eLpNorm f 2 (riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal C *
        eLpNorm (Chart.chartPushedRaw I α f) 2 (volume.restrict O) := by
  classical
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let D := e.symm '' closure O
  have hD : IsCompact D := hOc.image e.symm.continuous
  have hDs : D ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    obtain ⟨y', hy', he⟩ := hOs (subset_closure hy)
    exact e.injective he ▸ hy'
  have hA : MeasurableSet A := (hO.preimage e.continuous).measurableSet
  have hW : MeasurableSet W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact (hc.isOpen_inter_preimage (chartAt H α).open_source
      (hO.preimage e.continuous)).measurableSet
  obtain ⟨B, hB⟩ := hD.bddAbove_image
    ((chartDensityOnE_contDiffOn g α).continuousOn.mono hDs)
  let L : ℝ := max B 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right B 1)
  let C : ℝ := max 1 (L ^ (1 / 2 : ℝ))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro f hf hfzero
  let ν := ((modelHaar (E := E)).restrict A).withDensity
    (fun y => ENNReal.ofReal (chartDensityOnE g α y))
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      ν.map (extChartAt I α).symm := physical_volume_restrict_chart_domain g α hO hOc hOs
  have hinv : AEMeasurable (extChartAt I α).symm ν :=
    ((aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_measure
      (Measure.restrict_mono hAs le_rfl)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : AEStronglyMeasurable f (ν.map (extChartAt I α).symm) := by
    rw [← hvol]
    exact hf.aestronglyMeasurable.restrict
  have heq : W.indicator f =ᵐ[riemannianVolumeMeasure I M g] f := by
    filter_upwards [hfzero] with x hx
    by_cases hw : x ∈ W
    · exact Set.indicator_of_mem hw f
    · rw [Set.indicator_of_notMem hw, hx hw]
  have hν : ν ≤ ENNReal.ofReal L • (modelHaar (E := E)).restrict A := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with y hy
    apply ENNReal.ofReal_le_ofReal
    exact (hB ⟨y, ⟨e y, subset_closure hy, e.symm_apply_apply y⟩, rfl⟩).trans
      (le_max_left B 1)
  have hraw := physical_raw_chart_memLp hf α hO.measurableSet hOc hOs
  have hcoord : eLpNorm (f ∘ (extChartAt I α).symm) 2
      ((modelHaar (E := E)).restrict A) =
      eLpNorm (Chart.chartPushedRaw I α f) 2 (volume.restrict O) := by
    have heqf : f ∘ (extChartAt I α).symm =ᵐ[(modelHaar (E := E)).restrict A]
        (Chart.chartPushedRaw I α f) ∘ e := by
      filter_upwards [ae_restrict_mem hA] with y hy
      simp only [Function.comp_apply, Chart.chartPushedRaw_apply_of_mem α f
        (hOs (subset_closure hy)), e, ContinuousLinearEquiv.symm_apply_apply]
    rw [eLpNorm_congr_ae heqf]
    exact eLpNorm_comp_measurePreserving hraw.aestronglyMeasurable
      ((show MeasurePreserving e (modelHaar (E := E)) volume from
        ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩).restrict_preimage
          hO.measurableSet)
  calc
    eLpNorm f 2 (riemannianVolumeMeasure I M g) =
        eLpNorm f 2 ((riemannianVolumeMeasure I M g).restrict W) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW, eLpNorm_congr_ae heq]
    _ = eLpNorm (f ∘ (extChartAt I α).symm) 2 ν := by
      rw [hvol, eLpNorm_map_measure hmap hinv]
    _ ≤ (ENNReal.ofReal L) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm (f ∘ (extChartAt I α).symm) 2 ((modelHaar (E := E)).restrict A) :=
      eLpNorm_le_of_measure_le_smul hν
    _ ≤ _ := by
      rw [hcoord]
      apply mul_le_mul_of_nonneg_right ?_ zero_le
      norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_rpow_of_pos hL]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

omit [I.Boundaryless] in
/-- Physical L2 on a compact subset of a chart is controlled by unweighted
Euclidean L2 on its exact coordinate image, without global compactness. -/
private theorem exists_physical_restrict_chart_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) :
    let L := (fun x => toEuclidean (extChartAt I α x)) '' K
    IsCompact L ∧ L ⊆ O ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ f : M → ℝ,
      MemLp f 2 (riemannianVolumeMeasure I M g) →
      eLpNorm f 2 ((riemannianVolumeMeasure I M g).restrict K) ≤
        ENNReal.ofReal C * eLpNorm (Chart.chartPushedRaw I α f) 2 (volume.restrict L) := by
  classical
  let κ : M → Eucl := fun x => toEuclidean (extChartAt I α x)
  let L := κ '' K
  have hκ : ContinuousOn κ K :=
    (toEuclidean (E := E)).continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := I) α).mono (fun x hx => (hKs hx).1))
  have hLc : IsCompact L := hK.image_of_continuousOn hκ
  have hLO : L ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hKs hx).2
  obtain ⟨C, hC, hbound⟩ := exists_physical_scalar_chart_bound g α hO hOc hOs
  refine ⟨hLc, hLO, C, hC, ?_⟩
  intro f hf
  have hzero : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ (chartAt H α).source ∩ κ ⁻¹' O → K.indicator f x = 0 := by
    filter_upwards with x
    intro hx
    apply Set.indicator_of_notMem
    intro hxK
    apply hx
    simpa only [extChartAt_source] using hKs hxK
  have hb := hbound (K.indicator f) (hf.indicator hK.measurableSet) hzero
  have heq : Chart.chartPushedRaw I α (K.indicator f) =ᵐ[volume.restrict O]
      L.indicator (Chart.chartPushedRaw I α f) := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      obtain ⟨z, hz, rfl⟩ := hOs (subset_closure hy)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    have hi : κ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = y := by
      simp only [κ, (extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
    have hm : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ K ↔ y ∈ L := by
      constructor
      · intro hx
        exact ⟨_, hx, hi⟩
      · rintro ⟨x, hx, hxy⟩
        rw [← hxy]
        simpa only [κ, ContinuousLinearEquiv.symm_apply_apply,
          (extChartAt I α).left_inv (hKs hx).1] using hx
    rw [Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hy))]
    by_cases hx : y ∈ L
    · rw [Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx,
        Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hy))]
    · rw [Set.indicator_of_notMem (fun h => hx (hm.mp h)), Set.indicator_of_notMem hx]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet,
    eLpNorm_congr_ae heq, eLpNorm_indicator_eq_eLpNorm_restrict hLc.measurableSet,
    Measure.restrict_restrict_of_subset hLO] at hb
  exact hb

end LocalMeasureComparison

/-- Strong raw L2 convergence implies the two-index raw L2 Cauchy condition. -/
private theorem raw_L2_cauchy_of_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : ℕ → X → ℝ) (v : X → ℝ)
    (ht : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun nm : ℕ × ℕ => eLpNorm (fun x => u nm.1 x - u nm.2 x) 2 μ)
      atTop (𝓝 0) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hs := (ht.comp hfst).add (ht.comp hsnd)
  rw [add_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
  intro nm
  have heq : (fun x => u nm.1 x - u nm.2 x) =
      (fun x => (u nm.1 x - v x) - (u nm.2 x - v x)) := by
    funext x
    ring
  dsimp only [Function.comp_def]
  rw [heq]
  exact eLpNorm_sub_le (by norm_num)

/-- Completeness realizes a raw L2 Cauchy sequence by an actual measurable L2 function. -/
private theorem exists_raw_L2_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : ℕ → X → ℝ) (hu : ∀ n, MemLp (u n) 2 μ)
    (hc : Tendsto (fun nm : ℕ × ℕ => eLpNorm (fun x => u nm.1 x - u nm.2 x) 2 μ)
      atTop (𝓝 0)) :
    ∃ v : X → ℝ, MemLp v 2 μ ∧
      Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 μ) atTop (𝓝 0) := by
  let U (n : ℕ) := (hu n).toLp (u n)
  have hU : CauchySeq U := by
    apply (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm U).mpr
    apply hc.congr'
    exact Eventually.of_forall fun nm =>
      (eLpNorm_congr_ae ((hu nm.1).coeFn_toLp.sub (hu nm.2).coeFn_toLp)).symm
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hU
  refine ⟨V, Lp.memLp V, ?_⟩
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U V).mp hV
  apply hraw.congr'
  exact Eventually.of_forall fun n =>
    eLpNorm_congr_ae ((hu n).coeFn_toLp.sub EventuallyEq.rfl)

/-- Strong compactness in physical L2 on a compact subset of one original chart,
with the exact original scalar restriction as the convergent sequence. -/
private theorem physicalLocalRellich_in_chart (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)
    (a : ℕ → TensorH1Compl g 0 0) {R : ℝ} (ha : ∀ n, ‖a n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (v : M → ℝ), StrictMono σ ∧
      MemLp v 2 ((riemannianVolumeMeasure I M g).restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => scalarH1ToL2 g (a (σ n)) x - v x) 2
        ((riemannianVolumeMeasure I M g).restrict K)) atTop (𝓝 0) := by
  let L := (fun x => toEuclidean (extChartAt I α x)) '' K
  obtain ⟨hLc, hLO, C, _, hb⟩ := exists_physical_restrict_chart_bound g α hO hOc hOs hK hKs
  obtain ⟨σ, v, hσ, _, hv⟩ := scalarChartLocalRellich g α hO hOc hOs hLc hLO a ha
  let u (n : ℕ) : Eucl → ℝ :=
    chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g (a (σ n)))
  have hc := raw_L2_cauchy_of_tendsto u v hv
  have hclim : Tendsto (fun nm : ℕ × ℕ => ENNReal.ofReal C *
      eLpNorm (fun x => u nm.1 x - u nm.2 x) 2 (volume.restrict L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hc (Or.inr ENNReal.ofReal_ne_top)
  let f (n : ℕ) : M → ℝ := scalarH1ToL2 g (a (σ n))
  have hf (n : ℕ) : MemLp (f n) 2 (riemannianVolumeMeasure I M g) := Lp.memLp _
  have hfc : Tendsto (fun nm : ℕ × ℕ => eLpNorm (fun x => f nm.1 x - f nm.2 x) 2
      ((riemannianVolumeMeasure I M g).restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hclim (fun _ => zero_le)
    intro nm
    have hn := hb (fun x => f nm.1 x - f nm.2 x) ((hf nm.1).sub (hf nm.2))
    have hrep (n : ℕ) : u n =ᵐ[volume.restrict L]
        (fun y => f n ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) :=
      (chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
        (scalarH1ToL2 g (a (σ n)))).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hLO))
    have heq : Chart.chartPushedRaw I α (fun x => f nm.1 x - f nm.2 x) =ᵐ[volume.restrict L]
        (fun y => u nm.1 y - u nm.2 y) := by
      filter_upwards [ae_restrict_mem hLc.measurableSet, hrep nm.1, hrep nm.2] with y hy hn hm
      rw [Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure (hLO hy))), hn, hm]
    rwa [eLpNorm_congr_ae heq] at hn
  obtain ⟨w, hw, ht⟩ := exists_raw_L2_limit f
    (fun n => (hf n).mono_measure Measure.restrict_le_self) hfc
  exact ⟨σ, w, hσ, hw, ht⟩

/-- A finite measurable cover bounds the restricted L2 seminorm by the sum
of the seminorms on its members. No disjointness is required. -/
private theorem eLpNorm_two_le_finite_cover {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ι : Type*} [Fintype ι] {S : Set X}
    (hS : MeasurableSet S) (K : ι → Set X) (hK : ∀ i, MeasurableSet (K i))
    (hcover : S ⊆ ⋃ i, K i) (f : X → ℝ) (hf : MemLp f 2 μ) :
    eLpNorm f 2 (μ.restrict S) ≤ ∑ i, eLpNorm f 2 (μ.restrict (K i)) := by
  classical
  let b (i : ι) : X → ℝ := (K i).indicator (fun x => ‖f x‖)
  have hb (i : ι) (x : X) : 0 ≤ b i x := by
    by_cases hx : x ∈ K i <;> simp [b, hx]
  have hpoint : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ ∑ i, b i x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    calc
      ‖f x‖ = b i x := (Set.indicator_of_mem hi (fun x => ‖f x‖)).symm
      _ ≤ ∑ j, b j x := Finset.single_le_sum (fun j _ => hb j x) (Finset.mem_univ i)
  calc
    eLpNorm f 2 (μ.restrict S) ≤ eLpNorm (fun x => ∑ i, b i x) 2 (μ.restrict S) :=
      eLpNorm_mono_ae_real hf.aestronglyMeasurable.restrict hpoint
    _ ≤ ∑ i, eLpNorm (b i) 2 (μ.restrict S) := by
      convert eLpNorm_sum_le (μ := μ.restrict S) (s := Finset.univ) (f := b)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) using 1
      congr 1
      ext x
      simp
    _ ≤ ∑ i, eLpNorm (b i) 2 μ :=
      Finset.sum_le_sum (fun i _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ = ∑ i, eLpNorm f 2 (μ.restrict (K i)) := by
      congr 1
      ext i
      rw [show b i = (K i).indicator (fun x => ‖f x‖) from rfl,
        eLpNorm_indicator_eq_eLpNorm_restrict (hK i),
        eLpNorm_norm f hf.aestronglyMeasurable.restrict]

/-- Finitely many subsequence-stable local L2 compactness statements admit one
common subsequence. This is only the finite extraction step. -/
private theorem finite_local_L2_subsequence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) (K : ι → Set X) (u : ℕ → X → ℝ)
    (hlocal : ∀ i, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (v : X → ℝ), StrictMono τ ∧ MemLp v 2 (μ.restrict (K i)) ∧
        Tendsto (fun n => eLpNorm (fun x => u (σ (τ n)) x - v x) 2
          (μ.restrict (K i))) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s, ∃ v : X → ℝ,
      MemLp v 2 (μ.restrict (K i)) ∧
      Tendsto (fun n => eLpNorm (fun x => u (σ n) x - v x) 2
        (μ.restrict (K i))) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ, hσ, hlim⟩ := ih
    obtain ⟨τ, v, hτ, hv, ht⟩ := hlocal i σ hσ
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨v, hv, ht⟩
    · obtain ⟨w, hw, ht⟩ := hlim j hj
      exact ⟨w, hw, ht.comp hτ.tendsto_atTop⟩

/-- Local Rellich compactness on the original manifold, derived from its finite
chart cover and physical measure, with rank zero included. -/
theorem localRellich (g : SmoothRiemannianMetric I M) : LocalRellich g := by
  classical
  intro K hK a R ha
  obtain ⟨N, α, O, θ, W, _, hKW, _, hdata, hsum⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_compact_chart_partition
      (I := I) hK isOpen_univ (subset_univ K)
  let S (j : Fin N) := tsupport (θ j)
  have hSc (j : Fin N) : IsCompact (S j) := (hdata j).2.2.2.2.2.1
  have hcover : K ⊆ ⋃ j, S j := by
    intro x hx
    by_contra hn
    have hzero : ∀ j : Fin N, θ j x = 0 := by
      intro j
      apply image_eq_zero_of_notMem_tsupport
      intro hj
      exact hn (mem_iUnion.mpr ⟨j, hj⟩)
    have heq := hsum x (hKW hx)
    simp only [hzero, Finset.sum_const_zero] at heq
    exact zero_ne_one heq
  let f (n : ℕ) : M → ℝ := scalarH1ToL2 g (a n)
  have hlocal (j : Fin N) (σ : ℕ → ℕ) (_ : StrictMono σ) :
      ∃ (τ : ℕ → ℕ) (v : M → ℝ), StrictMono τ ∧
        MemLp v 2 ((riemannianVolumeMeasure I M g).restrict (S j)) ∧
        Tendsto (fun n => eLpNorm (fun x => f (σ (τ n)) x - v x) 2
          ((riemannianVolumeMeasure I M g).restrict (S j))) atTop (𝓝 0) := by
    rcases hdata j with ⟨hjO, hjOc, hjOs, _, _, hjc, hjs, _⟩
    exact physicalLocalRellich_in_chart g (α j) hjO hjOc hjOs hjc hjs
      (fun n => a (σ n)) (fun n => ha (σ n))
  obtain ⟨σ, hσ, hlim⟩ := finite_local_L2_subsequence Finset.univ S f hlocal
  have hpair (j : Fin N) : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => f (σ nm.1) x - f (σ nm.2) x) 2
        ((riemannianVolumeMeasure I M g).restrict (S j))) atTop (𝓝 0) := by
    obtain ⟨v, _, ht⟩ := hlim j (Finset.mem_univ j)
    exact raw_L2_cauchy_of_tendsto (fun n => f (σ n)) v ht
  have htotal := tendsto_finsetSum Finset.univ (fun j _ => hpair j)
  simp only [Finset.sum_const_zero] at htotal
  have hc : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => f (σ nm.1) x - f (σ nm.2) x) 2
        ((riemannianVolumeMeasure I M g).restrict K)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal (fun _ => zero_le)
    intro nm
    exact eLpNorm_two_le_finite_cover hK.measurableSet S (fun j => (hSc j).measurableSet)
      hcover _ ((Lp.memLp (scalarH1ToL2 g (a (σ nm.1)))).sub
        (Lp.memLp (scalarH1ToL2 g (a (σ nm.2)))))
  obtain ⟨v, hv, ht⟩ := exists_raw_L2_limit (fun n => f (σ n))
    (fun n => (Lp.memLp (scalarH1ToL2 g (a (σ n)))).mono_measure Measure.restrict_le_self) hc
  exact ⟨σ, v, hσ, hv, ht⟩

/-- Capacity cutoffs realize any globally finite-energy weak pair in the native completion. -/
private theorem realizesPair_of_capacity (g : SmoothRiemannianMetric I M)
    (hcap : CapacityCutoffs g) {f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g f G)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hGn : FiniteGradientEnergy g G) :
    ∃ a : TensorH1Compl g 0 0, RealizesPair g a f G := by
  obtain ⟨χ, hχ, hχb, hχlim, hχenergy⟩ := hcap
  obtain ⟨v, hv, hs, hg⟩ := hG.exists_metricL2_approx_of_vanishing_cutoffs
    hf hGn χ (fun n => (hχ n).1) (fun n => (hχ n).2) hχb hχlim hχenergy
  obtain ⟨a, _, hJa, hGi, hn⟩ :=
    hG.exists_tendsto_tensorH1Compl_of_metricL2_approx hf hGn v hv hs hg
  change scalarH1ToL2 g a = hf.toLp f at hJa
  have hraw : (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] f := by
    rw [hJa]
    exact hf.coeFn_toLp
  have hfield : (fun x => (scalarGlobalGradient g a x : E))
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => (G x : E)) := by
    have hh := (scalarGlobalGradient_hasWeakRiemannianGradLp g a).ae_eq_on_open hG
      (Lp.memLp _) hf (scalarGlobalGradient_energy g a).2.1 hGn isOpen_univ
      (by simpa only [Measure.restrict_univ] using hraw)
    simpa only [Measure.restrict_univ] using hh
  refine ⟨a, hraw, hfield, hGi, ?_⟩
  have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
  rw [hJa] at he
  change scalarMinimalEnergy g a a = ∫ x, g.inner x (G x) (G x)
    ∂riemannianVolumeMeasure I M g
  linarith

/-- Bounded local weak functions become global L² by finite physical volume. -/
theorem boundedWeakRealization (g : SmoothRiemannianMetric I M) :
    BoundedWeakRealization g := by
  intro hvol hcap f G hpair hGn hbound
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) := ⟨hvol.2⟩
  obtain ⟨C, hC⟩ := hbound
  have hf : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    MemLp.of_bound hpair.1 C (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)
  exact ⟨hf, realizesPair_of_capacity g hcap hpair.2.1 hf hGn⟩

/-- Constants lie in the same native minimal domain through the given capacity cutoffs. -/
theorem constantRealization (g : SmoothRiemannianMetric I M) :
    ConstantRealization g := by
  intro hvol hcap c
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) := ⟨hvol.2⟩
  have hc : HasWeakRiemannianGradLp g (fun _ => c) (fun _ => 0) := by
    have hh : HasWeakRiemannianGradLp g (fun _ : M => c) (gradFun g (fun _ : M => c)) :=
      Equivalence.hasWeakRiemannianGradLp_gradFun (I := I) (M := M) g
        (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => c))
    have he : gradFun g (fun _ : M => c) = (fun x => (0 : TangentSpace I x)) :=
      funext (gradFun_const g c)
    rw [he] at hh
    exact hh
  exact realizesPair_of_capacity g hcap hc (memLp_const c)
    (by simp [FiniteGradientEnergy])

/-- A compact scalar lift keeps both its actual scalar representative and full H¹ norm. -/
private theorem scalar_core_identities (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    let a := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
    (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] f ∧
    ‖a‖ ^ 2 = (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) +
      physicalEnergy g (gradFun g f) := by
  dsimp only
  constructor
  · rw [scalarH1ToL2_smoothToTensorH1Compl]
    have h := (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f hf hfc) 2).coeFn_toLp
    simpa only [SmoothCcTensor.scalar0_ofScalar] using h
  · rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
      ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
    simp only [SmoothCcTensor.scalar0_ofScalar, physicalEnergy, pow_two]

/-- Extend the precise compact-core Sobolev constant to the original native completion. -/
theorem nativeSobolevExtension (g : SmoothRiemannianMetric I M) :
    NativeSobolevExtension g := by
  intro q C hcore a
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨b, hb, hba⟩ := mem_closure_iff_seq_limit.mp ((dense_scalar_lifts_tensorH1Compl g) a)
  choose f hf hfc hbf using hb
  have hbound (n : ℕ) :
      eLpNorm (fun x => scalarH1ToL2 g (b n) x) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (Real.sqrt C * ‖b n‖) := by
    obtain ⟨hfn, hineq⟩ := hcore.2.2 (f n) (hf n) (hfc n)
    obtain ⟨hrep, hnorm⟩ := scalar_core_identities g (f n) (hf n) (hfc n)
    rw [← hbf n] at hrep hnorm
    rw [eLpNorm_congr_ae hrep]
    rw [← hnorm] at hineq
    have hs : (Real.sqrt C * ‖b n‖) ^ 2 = C * ‖b n‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcore.2.1.le]
    have hn : 0 ≤ Real.sqrt C * ‖b n‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hl : (eLpNorm (f n) (ENNReal.ofReal q) μ).toReal ≤ Real.sqrt C * ‖b n‖ := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (f n) (ENNReal.ofReal q) μ)]
    rw [← ENNReal.ofReal_toReal hfn.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hl
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.sqrt C * ‖b n‖)) atTop
      (𝓝 (ENNReal.ofReal (Real.sqrt C * ‖a‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hba.norm.const_mul _)
  have hmeasure := tendstoInMeasure_of_tendsto_Lp
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hba)
  have hfinal : eLpNorm (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (Real.sqrt C * ‖a‖) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro B hB
    apply eLpNorm_le_of_tendstoInMeasure _ hmeasure (fun n => Lp.aestronglyMeasurable _)
    exact (hlim.eventually (gt_mem_nhds hB)).mono (fun n hn => (hbound n).trans hn.le)
  have hmem : MemLp (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q) μ :=
    hfinal.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have hbnd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hbnd
  have hs : (Real.sqrt C * ‖a‖) ^ 2 = C * ‖a‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcore.2.1.le]
  nlinarith [ENNReal.toReal_nonneg
    (a := eLpNorm (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q) μ)]

/-- The extended Sobolev bound in extended-norm form, for finite-volume tail estimates. -/
private theorem nativeSobolev_eLpNorm_le (g : SmoothRiemannianMetric I M)
    {q C : ℝ} (hcore : CoreSobolev g q C) (a : TensorH1Compl g 0 0) :
    eLpNorm (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q)
      (riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal (Real.sqrt C * ‖a‖) := by
  obtain ⟨hm, hb⟩ := nativeSobolevExtension g q C hcore a
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  apply ENNReal.ofReal_le_ofReal
  have hs : (Real.sqrt C * ‖a‖) ^ 2 = C * ‖a‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcore.2.1.le]
  nlinarith [mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg a),
    ENNReal.toReal_nonneg (a := eLpNorm (fun x => scalarH1ToL2 g a x)
      (ENNReal.ofReal q) (riemannianVolumeMeasure I M g))]

/-- Finite volume and a Sobolev gain give uniformly small physical L² tails on H¹ balls. -/
private theorem uniform_physical_L2_tails (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g) {q C : ℝ} (hcore : CoreSobolev g q C)
    (R : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ ∀ a : TensorH1Compl g 0 0, ‖a‖ ≤ R →
      eLpNorm (fun x => scalarH1ToL2 g a x) 2
        ((riemannianVolumeMeasure I M g).restrict Kᶜ) < ε := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨K, hK, _, _, ht⟩ := regularCompactExhaustion g hvol
  have hq : 0 < q := lt_trans (by norm_num) hcore.1
  have hd : 0 < (1 / 2 : ℝ) - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hcore.1)
  have ht' : Tendsto (fun n => ENNReal.ofReal (Real.sqrt C * R) *
      (μ (K n)ᶜ) ^ ((1 / 2 : ℝ) - 1 / q)) atTop (𝓝 0) := by
    have hp := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ) - 1 / q)).tendsto 0 |>.comp ht
    have hp' : Tendsto (fun n => (μ (K n)ᶜ) ^ ((1 / 2 : ℝ) - 1 / q)) atTop (𝓝 0) := by
      simpa only [μ, Function.comp_def, ENNReal.zero_rpow_of_pos hd] using hp
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hp' (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  refine ⟨K n, hK n, fun a ha => lt_of_le_of_lt ?_ hn⟩
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (2 : ℝ≥0∞)) (q := ENNReal.ofReal q)
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hcore.1.le)
    ((Lp.aestronglyMeasurable (scalarH1ToL2 g a)).mono_measure
      (Measure.restrict_le_self (s := (K n)ᶜ)))
  have hnorm : eLpNorm (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q)
      (μ.restrict (K n)ᶜ) ≤ ENNReal.ofReal (Real.sqrt C * R) :=
    (eLpNorm_restrict_le _ _ _ _).trans ((nativeSobolev_eLpNorm_le g hcore a).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))))
  have he' : eLpNorm (fun x => scalarH1ToL2 g a x) 2 (μ.restrict (K n)ᶜ) ≤
      eLpNorm (fun x => scalarH1ToL2 g a x) (ENNReal.ofReal q) (μ.restrict (K n)ᶜ) *
        (μ (K n)ᶜ) ^ ((1 / 2 : ℝ) - 1 / q) := by
    simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofNat] using he
  exact he'.trans (mul_le_mul' hnorm le_rfl)

/-- A set is totally bounded if every sequence in it has arbitrarily close distinct terms. -/
private theorem totallyBounded_of_close_pairs {X : Type*} [PseudoEMetricSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ m n : ℕ, m < n ∧ edist (u n) (u m) < ε) : TotallyBounded s := by
  intro V hV
  by_contra hnot
  obtain ⟨u, hu, hsep⟩ : ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧
      ∀ n m, m < n → u m ∉ UniformSpace.ball (u n) V := by
    push Not at hnot
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at hnot
    simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists hnot
  obtain ⟨ε, hε, hεV⟩ := mem_uniformity_edist.mp hV
  obtain ⟨m, n, hmn, hmnε⟩ := h u hu ε hε
  exact hsep n m hmn (hεV hmnε)

/-- Splitting into a measurable set and its complement controls the whole physical norm. -/
private theorem eLpNorm_two_le_restrict_add_compl {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {K : Set X} (hK : MeasurableSet K) :
    eLpNorm f 2 μ ≤ eLpNorm f 2 (μ.restrict K) + eLpNorm f 2 (μ.restrict Kᶜ) := by
  have heq : f = K.indicator f + Kᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  calc
    _ ≤ eLpNorm (K.indicator f) 2 μ + eLpNorm (Kᶜ.indicator f) 2 μ := by
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (by norm_num)
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict hK,
      eLpNorm_indicator_eq_eLpNorm_restrict hK.compl]

/-- Local Rellich plus the derived uniform Sobolev tails gives global physical L² compactness. -/
private theorem globalCompactness_of_volume_sobolev (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g) {q C : ℝ} (hcore : CoreSobolev g q C) :
    GlobalCompactness g := by
  intro a R ha
  let μ := riemannianVolumeMeasure I M g
  let s : Set (Lp ℝ 2 μ) := Set.range (fun n => scalarH1ToL2 g (a n))
  have htb : TotallyBounded s := by
    apply totallyBounded_of_close_pairs
    intro u hu ε hε
    choose k hk using hu
    have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    have hquarter : 0 < ε / 2 / 2 := ENNReal.div_pos hhalf.ne' (by norm_num)
    obtain ⟨K, hK, htail⟩ := uniform_physical_L2_tails g hvol hcore R hquarter
    obtain ⟨σ, v, hσ, _, hv⟩ := localRellich g K hK (fun n => a (k n)) R (fun n => ha _)
    have hc := raw_L2_cauchy_of_tendsto (fun n x => scalarH1ToL2 g (a (k (σ n))) x) v hv
    obtain ⟨p, hp⟩ := eventually_atTop.mp (hc.eventually (gt_mem_nhds hhalf))
    let N := max p.1 p.2
    have hpair := hp (N + 1, N) (show p ≤ (N + 1, N) from
      ⟨(le_max_left _ _).trans (Nat.le_succ N), le_max_right _ _⟩)
    refine ⟨σ N, σ (N + 1), hσ (Nat.lt_succ_self _), ?_⟩
    rw [← hk (σ (N + 1)), ← hk (σ N), Lp.edist_def]
    let f : M → ℝ := fun x => scalarH1ToL2 g (a (k (σ (N + 1)))) x -
      scalarH1ToL2 g (a (k (σ N))) x
    change eLpNorm f 2 μ < ε
    have htaildiff : eLpNorm f 2 (μ.restrict Kᶜ) < ε / 2 := by
      have hb := eLpNorm_sub_le (μ := μ.restrict Kᶜ)
        (f := fun x => scalarH1ToL2 g (a (k (σ (N + 1)))) x)
        (g := fun x => scalarH1ToL2 g (a (k (σ N))) x) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have ht := ENNReal.add_lt_add (htail _ (ha (k (σ (N + 1)))))
        (htail _ (ha (k (σ N))))
      rw [ENNReal.add_halves] at ht
      exact hb.trans_lt ht
    have htotal := (eLpNorm_two_le_restrict_add_compl μ f hK.measurableSet).trans_lt
      (ENNReal.add_lt_add hpair htaildiff)
    simpa only [ENNReal.add_halves] using htotal
  obtain ⟨v, _, σ, hσ, hv⟩ :=
    (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨σ, v, hσ, hv⟩

/-- Global compactness is derived from the original geometric premises. -/
theorem globalCompactness (g : SmoothRiemannianMetric I M) :
    GeometricPremises g → GlobalCompactness g := by
  rintro ⟨_, hvol, ⟨q, C, hcore⟩, _⟩
  exact globalCompactness_of_volume_sobolev g hvol hcore

open DifferentialGeometry.Integral.DivergenceTheorem

omit [I.Boundaryless] in
/-- The stipulated local L² condition implies local integrability on the original measure. -/
private theorem localWeakPair_locallyIntegrable (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x} (hpair : LocalWeakPair g u G) :
    LocallyIntegrable u (riemannianVolumeMeasure I M g) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  rw [locallyIntegrable_iff]
  intro K hK
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M g).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hpair.2.2.1 K hK).1.integrable (by norm_num)

/-- A compact smooth multiplier localizes the original weak identity before global L². -/
private theorem localWeakPair_smooth_mul_weak (g : SmoothRiemannianMetric I M)
    {u φ : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hpair : LocalWeakPair g u G)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    HasWeakRiemannianGradLp g (fun x => φ x * u x)
      (fun x => φ x • G x + u x • gradFun g φ x) := by
  let hG := hpair.2.1
  have hlocal := localWeakPair_locallyIntegrable g hpair
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨φ, hφ⟩
  have hZc : HasCompactSupport (fun x : M => (Z x : E)) :=
    hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc
  have hidentity (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
      g.inner x (φ x • G x + u x • gradFun (I := I) g φ x) (X x) =
        φ x * g.inner x (G x) (X x) + u x * g.inner x (Z x) (X x) := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rfl
  have hZ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      Continuous (fun x => g.inner x (Z x) (X x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z X
  refine ⟨?_, ?_⟩
  · intro X
    have hm := (hφ.continuous.aestronglyMeasurable.mul
        (hG.pairing_aestronglyMeasurable X)).add
      (hpair.1.mul (hZ X).aestronglyMeasurable)
    exact hm.congr (Eventually.of_forall fun x => (hidentity X x).symm)
  · intro X _hX
    let Y := smoothSmul φ hφ X
    have hY : HasCompactSupport (fun x : M => (Y x : E)) := by
      change HasCompactSupport (fun x : M => φ x • (X x : E))
      exact hφc.smul_right
    have hweak := hG.pairing_eq Y hY
    have hleft_eq : (fun x => g.inner x (G x) (Y x)) =
        (fun x => φ x * g.inner x (G x) (X x)) := by
      funext x
      change g.inner x (G x) (φ x • X x) = _
      rw [map_smul, smul_eq_mul]
    have hleft : Integrable (fun x => φ x * g.inner x (G x) (X x))
        (riemannianVolumeMeasure I M g) := by
      rw [← hleft_eq]
      exact (hpair.2.2.2 Y hY).1
    have hZXc : HasCompactSupport (fun x => g.inner x (Z x) (X x)) := by
      refine hZc.mono ?_
      intro x hx hzero
      apply hx
      have hz : Z x = (0 : TangentSpace I x) := hzero
      change g.inner x (Z x) (X x) = 0
      rw [hz, map_zero]
      rfl
    have hright : Integrable (fun x => u x * g.inner x (Z x) (X x))
        (riemannianVolumeMeasure I M g) :=
      hlocal.integrable_smul_right_of_hasCompactSupport (hZ X) hZXc
    have hdiv : Integrable (fun x => φ x * u x * divergenceG g X x)
        (riemannianVolumeMeasure I M g) := by
      have h := hlocal.integrable_smul_right_of_hasCompactSupport
        (hφ.continuous.mul (divergence_g_contMDiff g X).continuous) hφc.mul_right
      simpa only [smul_eq_mul, Pi.mul_apply, mul_left_comm, mul_assoc] using h
    have hact (x : M) : tangentSectionAction X φ x = g.inner x (Z x) (X x) := by
      rw [g.symm x (Z x) (X x)]
      exact tangentSectionAction_eq_inner_grad_g g ⟨φ, hφ⟩ X x
    have hright_eq : (fun x => u x * divergenceG g Y x) =
        (fun x => φ x * u x * divergenceG g X x +
          u x * g.inner x (Z x) (X x)) := by
      funext x
      rw [show divergenceG g Y x =
          φ x * divergenceG g X x + tangentSectionAction X φ x from
        divergence_g_smoothSmul g φ hφ X x, hact x]
      ring
    rw [hleft_eq, hright_eq, integral_add hdiv hright] at hweak
    rw [integral_congr_ae (Eventually.of_forall (hidentity X)), integral_add hleft hright]
    linarith

/-- Recover global membership from a measurable restriction and literal zero outside. -/
private theorem memLp_of_restrict_of_zero_off {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {K : Set X} (hK : MeasurableSet K)
    (hf : MemLp f 2 (μ.restrict K)) (hz : ∀ x ∉ K, f x = 0) : MemLp f 2 μ := by
  have hi := (memLp_indicator_iff_restrict hK).mpr hf
  have he : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx, hz]
  rwa [he] at hi

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma localized_metric_length_compactSupport (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    HasCompactSupport (fun x => Real.sqrt (g.inner x (X x) (X x))) := by
  refine hX.mono ?_
  intro x hx hzero
  apply hx
  have hz : X x = (0 : TangentSpace I x) := hzero
  change Real.sqrt (g.inner x (X x) (X x)) = 0
  rw [hz, map_zero]
  simp only [Real.sqrt_zero]

/-- Compact localization produces global scalar and metric-gradient L² from local data only. -/
private theorem localWeakPair_smooth_mul_finite (g : SmoothRiemannianMetric I M)
    {u φ : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hpair : LocalWeakPair g u G)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (fun x => φ x * u x) 2 (riemannianVolumeMeasure I M g) ∧
    FiniteGradientEnergy g (fun x => φ x • G x + u x • gradFun g φ x) := by
  let μ := riemannianVolumeMeasure I M g
  let ν := μ.restrict (tsupport φ)
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨φ, hφ⟩
  have hu : MemLp u 2 ν := (hpair.2.2.1 (tsupport φ) hφc).1
  have hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2 ν :=
    (hpair.2.2.1 (tsupport φ) hφc).2
  have hφtop : MemLp φ ⊤ ν := hφ.continuous.memLp_top_of_hasCompactSupport hφc ν
  refine ⟨memLp_of_restrict_of_zero_off hφc.measurableSet (hφtop.fun_mul hu)
    (fun x hx => by simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]), ?_⟩
  have hlocal : MemLp (fun x => Real.sqrt
      (g.inner x (φ x • G x + u x • gradFun g φ x)
        (φ x • G x + u x • gradFun g φ x))) 2 ν := by
    change MemLp (fun x => Real.sqrt
      (g.inner x (φ x • G x + u x • Z x) (φ x • G x + u x • Z x))) 2 ν
    have hZ : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
      Real.continuous_sqrt.comp
        (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
    have hZtop : MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) ⊤ ν :=
      hZ.memLp_top_of_hasCompactSupport
        (localized_metric_length_compactSupport g Z (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)) ν
    have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x)) ν := by
      have hmeas := hGn.aestronglyMeasurable.pow 2
      refine hmeas.congr (Eventually.of_forall fun x => ?_)
      apply Real.sq_sqrt
      by_cases hx : G x = 0
      · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
      · exact (g.pos x (G x) hx).le
    have hZself : AEStronglyMeasurable (fun x => g.inner x (Z x) (Z x)) ν :=
      (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z).aestronglyMeasurable
    have hcross : AEStronglyMeasurable (fun x => g.inner x (G x) (Z x)) ν :=
      (hpair.2.1.pairing_aestronglyMeasurable Z).mono_measure Measure.restrict_le_self
    have hφmeas : AEStronglyMeasurable φ ν := hφ.continuous.aestronglyMeasurable
    have humeas : AEStronglyMeasurable u ν := hu.aestronglyMeasurable
    have hself : AEStronglyMeasurable (fun x =>
        g.inner x (φ x • G x + u x • Z x) (φ x • G x + u x • Z x)) ν := by
      have hm := (((hφmeas.pow 2).mul hGself).add
          (((hφmeas.const_mul 2).mul humeas).mul hcross)).add
        ((humeas.pow 2).mul hZself)
      refine hm.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
        map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [g.symm x (Z x) (G x)]
      ring
    have hnorm : AEStronglyMeasurable (fun x =>
        Real.sqrt (g.inner x (φ x • G x + u x • Z x)
          (φ x • G x + u x • Z x))) ν :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hself
    have hdom : MemLp (fun x =>
        ‖φ x‖ * Real.sqrt (g.inner x (G x) (G x)) +
          Real.sqrt (g.inner x (Z x) (Z x)) * ‖u x‖) 2 ν :=
      (hφtop.norm.fun_mul hGn).add (hZtop.fun_mul hu.norm)
    refine hdom.mono hnorm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
      (add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
    have hb := Geometry.Riemannian.sqrt_inner_add_le g x (φ x • G x) (u x • Z x)
    rw [Geometry.Riemannian.sqrt_inner_smul, Geometry.Riemannian.sqrt_inner_smul] at hb
    simpa only [Real.norm_eq_abs, mul_comm] using hb
  apply memLp_of_restrict_of_zero_off hφc.measurableSet hlocal
  intro x hx
  have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hgrad : gradFun g φ x = 0 :=
    Function.notMem_support.mp (fun h => hx (support_gradFun_subset g φ h))
  simp only [hzero, hgrad, zero_smul, smul_zero, add_zero, map_zero, Real.sqrt_zero]

/-- A compactly supported original weak pair has a native realization without capacity data. -/
private theorem compact_pair_realization {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) (hc : HasCompactSupport u) :
    ∃ a : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] u ∧
      (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (G x : E)) := by
  have hv (n : ℕ) := hG.exists_smooth_compactSupport_metricL2_approx hu hGn hc univ isOpen_univ
    (subset_univ _) (1 / ((n : ℝ) + 1)) (by positivity)
  choose v hs hvc _ hscalar hmetric using hv
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun _ => zero_le) hscalar
  have hml := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun _ => zero_le) hmetric
  obtain ⟨a, _, ha, _, _⟩ := hG.exists_tendsto_tensorH1Compl_of_metricL2_approx
    hu hGn v (fun n => ⟨hs n, hvc n⟩) hsl hml
  have hraw : (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] u := by
    change scalarH1ToL2 g a = hu.toLp u at ha
    rw [ha]
    exact hu.coeFn_toLp
  refine ⟨a, hraw, ?_⟩
  have he := (scalarGlobalGradient_hasWeakRiemannianGradLp g a).ae_eq_on_open hG
    (Lp.memLp _) hu (scalarGlobalGradient_energy g a).2.1 hGn isOpen_univ
    (by simpa only [Measure.restrict_univ] using hraw)
  simpa only [Measure.restrict_univ] using he

/-- Smooth compact cutoffs equal one on an open neighborhood of any compact set. -/
private theorem compact_cutoff_near {K : Set M} (hK : IsCompact K) :
    ∃ (χ : M → ℝ) (V : Set M), ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  classical
  obtain ⟨N, _, _, θ, V, hV, hKV, _, hd, hsum⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_compact_chart_partition
      (I := I) hK isOpen_univ (subset_univ _)
  refine ⟨fun x => ∑ j, θ j x, V,
    contMDiff_finsetSum (fun j _ => (hd j).2.2.2.2.1), ?_, hV, hKV, hsum⟩
  convert HasCompactSupport.finset_sum (s := Finset.univ)
    (fun j _ => (hd j).2.2.2.2.2.1) using 1
  ext x
  simp

/-- Every original local weak pair agrees locally with a genuine native H¹ element. -/
private theorem local_native_representative (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x} (hpair : LocalWeakPair g u G)
    {K : Set M} (hK : IsCompact K) :
    ∃ (V : Set M) (a : TensorH1Compl g 0 0), IsOpen V ∧ K ⊆ V ∧
      (fun x => scalarH1ToL2 g a x) =ᵐ[(riemannianVolumeMeasure I M g).restrict V] u ∧
      (fun x => (scalarGlobalGradient g a x : E))
        =ᵐ[(riemannianVolumeMeasure I M g).restrict V] (fun x => (G x : E)) := by
  obtain ⟨χ, V, hχ, hχc, hV, hKV, hχone⟩ := compact_cutoff_near (I := I) hK
  have hw := localWeakPair_smooth_mul_weak g hpair hχ hχc
  obtain ⟨hu, hGn⟩ := localWeakPair_smooth_mul_finite g hpair hχ hχc
  obtain ⟨a, ha, hGa⟩ := compact_pair_realization hw hu hGn hχc.mul_right
  have hz (x : M) (hx : x ∈ V) : gradFun g χ x = 0 := by
    apply gradFun_eq_zero_of_mfderiv_eq_zero
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact hχone y hy
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  refine ⟨V, a, hV, hKV, ?_, ?_⟩
  · filter_upwards [ha.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hV.measurableSet] with x hx hxV
    simpa only [hχone x hxV, one_mul] using hx
  · filter_upwards [hGa.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hV.measurableSet] with x hx hxV
    simpa only [hχone x hxV, hz x hxV, one_smul, smul_zero, add_zero] using hx

/-- Subtracting a constant preserves the actual local weak pair without global L². -/
private theorem localWeakPair_sub_const (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x} (hpair : LocalWeakPair g u G)
    (c : ℝ) : LocalWeakPair g (fun x => u x - c) G := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hc : HasWeakRiemannianGradLp g (fun _ : M => c) (fun _ => 0) := by
    have hh : HasWeakRiemannianGradLp g (fun _ : M => c) (gradFun g (fun _ : M => c)) :=
      Equivalence.hasWeakRiemannianGradLp_gradFun (I := I) (M := M) g
        (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => c))
    have he : gradFun g (fun _ : M => c) = (fun x => (0 : TangentSpace I x)) :=
      funext (gradFun_const g c)
    rw [he] at hh
    exact hh
  have hi (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hX : HasCompactSupport (fun x : M => (X x : E))) :
      Integrable (fun x => c * divergenceG g X x) μ := by
    apply ((divergence_g_contMDiff g X).continuous.const_mul c).integrable_of_hasCompactSupport
    exact (hasCompactSupport_divergence_g g hX).mul_left
  have hsub (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hX : HasCompactSupport (fun x : M => (X x : E))) :
      Integrable (fun x => (u x - c) * divergenceG g X x) μ := by
    have ht : Integrable (fun x => u x * divergenceG g X x - c * divergenceG g X x) μ :=
      (hpair.2.2.2 X hX).2.sub (hi X hX)
    simpa only [sub_mul] using ht
  refine ⟨hpair.1.sub aestronglyMeasurable_const, ⟨hpair.2.1.1, ?_⟩, ?_, ?_⟩
  · intro X hX
    have he := hc.2 X hX
    have hz : (∫ x, g.inner x (0 : TangentSpace I x) (X x) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [g.symm x (0 : TangentSpace I x) (X x)]
      exact map_zero _
    have hezero : (∫ x, c * divergenceG g X x ∂μ) = 0 := by
      change (∫ x, g.inner x (0 : TangentSpace I x) (X x) ∂μ) = _ at he
      rw [hz] at he
      linarith
    have heq : (fun x => (u x - c) * divergenceG g X x) =
        (fun x => u x * divergenceG g X x - c * divergenceG g X x) := by
      funext x
      simp only [sub_mul]
    rw [heq, integral_sub (hpair.2.2.2 X hX).2 (hi X hX)]
    have hu := hpair.2.1.2 X hX
    dsimp only [μ] at *
    linarith
  · intro K hK
    let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ⟨(hpair.2.2.1 K hK).1.sub (memLp_const c), (hpair.2.2.1 K hK).2⟩
  · intro X hX
    exact ⟨(hpair.2.2.2 X hX).1, hsub X hX⟩

/-- Native weak testing transfers across agreement near the actual compact test support. -/
private theorem native_compact_test_of_local_agreement (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) {f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    {V : Set M} (hV : IsOpen V)
    (hs : (fun x => scalarH1ToL2 g a x) =ᵐ[(riemannianVolumeMeasure I M g).restrict V] f)
    (hg : (fun x => (scalarGlobalGradient g a x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict V] (fun x => (G x : E)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E)))
    (hXV : tsupport (fun x : M => (X x : E)) ⊆ V) :
    Integrable (fun x => g.inner x (G x) (X x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * divergenceG g X x) (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (G x) (X x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, f x * divergenceG g X x ∂riemannianVolumeMeasure I M g := by
  have hleft : (fun x => g.inner x (scalarGlobalGradient g a x) (X x))
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => g.inner x (G x) (X x)) := by
    filter_upwards [(ae_restrict_iff' hV.measurableSet).mp hg] with x hx
    by_cases hxK : x ∈ tsupport (fun x : M => (X x : E))
    · rw [hx (hXV hxK)]
    · have hz : X x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp only [hz, map_zero]
  have hright : (fun x => scalarH1ToL2 g a x * divergenceG g X x)
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => f x * divergenceG g X x) := by
    filter_upwards [(ae_restrict_iff' hV.measurableSet).mp hs] with x hx
    by_cases hxK : x ∈ tsupport (fun x : M => (X x : E))
    · rw [hx (hXV hxK)]
    · have hz : divergenceG g X x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hxK (tsupport_divergence_g_subset g X h))
      simp only [hz, mul_zero]
  have ht := scalarGlobalGradient_compact_test g a X hX
  exact ⟨ht.1.congr hleft, ht.2.1.congr hright,
    (integral_congr_ae hleft).symm.trans
      (ht.2.2.trans (congrArg Neg.neg (integral_congr_ae hright)))⟩

/-- The pinned half-at-the-level clipping coefficient is measurable and bounded by one. -/
private theorem scalarClipCoeff_measurable_bound (R : ℝ) :
    Measurable (scalarClipCoeff R) ∧ ∀ t, |scalarClipCoeff R t| ≤ 1 := by
  constructor
  · unfold scalarClipCoeff
    exact Measurable.ite (measurableSet_lt measurable_abs measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_abs)
        measurable_const measurable_const)
  · intro t
    unfold scalarClipCoeff
    split_ifs <;> norm_num

/-- Hard clipping of the original local weak pair, before any global scalar L² assertion. -/
private theorem localWeakPair_clip (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x} (hpair : LocalWeakPair g u G)
    {R : ℝ} (hR : 0 < R) :
    LocalWeakPair g (fun x => scalarClip R (u x))
      (fun x => scalarClipCoeff R (u x) • G x) := by
  let μ := riemannianVolumeMeasure I M g
  have hclipcont : Continuous (scalarClip R) := by unfold scalarClip; fun_prop
  have hclipmeas := hclipcont.comp_aestronglyMeasurable hpair.1
  have hcoeff := ((scalarClipCoeff_measurable_bound R).1.comp_aemeasurable
    hpair.1.aemeasurable).aestronglyMeasurable
  have htest (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hX : HasCompactSupport (fun x : M => (X x : E))) :
      Integrable (fun x => g.inner x (scalarClipCoeff R (u x) • G x) (X x)) μ ∧
      Integrable (fun x => scalarClip R (u x) * divergenceG g X x) μ ∧
      (∫ x, g.inner x (scalarClipCoeff R (u x) • G x) (X x) ∂μ) =
        -∫ x, scalarClip R (u x) * divergenceG g X x ∂μ := by
    obtain ⟨V, a, hV, hXV, hs, hg⟩ := local_native_representative g hpair hX
    let b := scalarH1Truncation g ⟨R, hR⟩ a
    obtain ⟨hClip, _, _, hb, _, _, hchain, _⟩ := scalarH1Truncation_spec g ⟨R, hR⟩ a
    have hsb : (fun x => scalarH1ToL2 g b x) =ᵐ[μ]
        (fun x => scalarClip R (scalarH1ToL2 g a x)) := by
      rw [hb]
      exact hClip.coeFn_toLp
    have hsbV : (fun x => scalarH1ToL2 g b x) =ᵐ[μ.restrict V]
        (fun x => scalarClip R (u x)) := by
      exact (hsb.filter_mono (ae_mono Measure.restrict_le_self)).trans
        (hs.mono (fun x hx => congrArg (scalarClip R) hx))
    have hgbV : (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ.restrict V]
        (fun x => (scalarClipCoeff R (u x) • G x : E)) := by
      filter_upwards [hchain.filter_mono (ae_mono Measure.restrict_le_self), hs, hg]
        with x hx hxs hxg
      rw [hx, hxs, hxg]
    exact native_compact_test_of_local_agreement g b hV hsbV hgbV X hX hXV
  refine ⟨hclipmeas, ⟨?_, fun X hX => (htest X hX).2.2⟩, ?_,
    fun X hX => ⟨(htest X hX).1, (htest X hX).2.1⟩⟩
  · intro X
    have hm : AEStronglyMeasurable
        (fun x => scalarClipCoeff R (u x) * g.inner x (G x) (X x)) μ :=
      hcoeff.mul (hpair.2.1.1 X)
    simpa only [map_smul, smul_apply, smul_eq_mul] using hm
  · intro K hK
    obtain ⟨hu, hGn⟩ := hpair.2.2.1 K hK
    refine ⟨hu.mono (hclipmeas.mono_measure Measure.restrict_le_self) ?_, ?_⟩
    · exact ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using ((scalarClipRegularization_data R hR).1 (u x)).2
    · have hmeas := (hcoeff.mono_measure Measure.restrict_le_self).norm.mul
        hGn.aestronglyMeasurable
      have he : (fun x => Real.sqrt (g.inner x (scalarClipCoeff R (u x) • G x)
          (scalarClipCoeff R (u x) • G x))) =
          (fun x => ‖scalarClipCoeff R (u x)‖ * Real.sqrt (g.inner x (G x) (G x))) := by
        funext x
        simpa only [Real.norm_eq_abs] using
          Geometry.Riemannian.sqrt_inner_smul g x (scalarClipCoeff R (u x)) (G x)
      rw [he]
      apply hGn.mono' hmeas
      filter_upwards with x
      dsimp only [Pi.mul_apply, Function.comp_def]
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (by simpa only [Real.norm_eq_abs] using (scalarClipCoeff_measurable_bound R).2 (u x))

/-- The complete frozen local shift and hard-truncation contract. -/
theorem localWeakTruncation (g : SmoothRiemannianMetric I M) : LocalWeakTruncation g := by
  intro f G hpair
  exact ⟨localWeakPair_sub_const g hpair, fun c R hR =>
    localWeakPair_clip g (localWeakPair_sub_const g hpair c) hR⟩


/-- A finite nonzero measure gives a median to every a.e. measurable real function. -/
private theorem exists_measure_median {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hμ : 0 < μ univ) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∃ m : ℝ, μ univ / 2 ≤ μ {x | f x ≤ m} ∧ μ univ / 2 ≤ μ {x | m ≤ f x} := by
  let F (r : ℝ) := {x | f x ≤ r}
  have hF : Monotone F := fun _ _ hrs _ hx => hx.trans hrs
  have hFm (r : ℝ) : NullMeasurableSet (F r) μ :=
    hf.nullMeasurableSet_le aestronglyMeasurable_const
  have hFu : (⋃ r : ℝ, F r) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨f x, show f x ≤ f x from le_rfl⟩
  have hFi : (⋂ r : ℝ, F r) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hh := hx (f x - 1)
    change f x ≤ f x - 1 at hh
    linarith
  have ht : Tendsto (fun r => μ (F r)) atTop (𝓝 (μ univ)) := by
    simpa only [Function.comp_def, hFu] using tendsto_measure_iUnion_atTop (μ := μ) hF
  have hb : Tendsto (fun r => μ (F r)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, hFi, measure_empty] using
      tendsto_measure_iInter_atBot (μ := μ) hFm hF ⟨0, measure_ne_top _ _⟩
  have hhalfpos : 0 < μ univ / 2 := ENNReal.div_pos hμ.ne' (by norm_num)
  have hhalflt : μ univ / 2 < μ univ := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    have hp := ENNReal.toReal_pos hμ.ne' (measure_ne_top μ univ)
    linarith
  obtain ⟨r, hr⟩ := (ht.eventually (Ioi_mem_nhds hhalflt)).exists
  obtain ⟨l, hl⟩ := (hb.eventually (Iio_mem_nhds hhalfpos)).exists
  let A := {r : ℝ | μ univ / 2 ≤ μ (F r)}
  have hA : A.Nonempty := ⟨r, hr.le⟩
  have hAb : BddBelow A := by
    refine ⟨l, fun t ht => ?_⟩
    by_contra hn
    have hle : μ (F t) ≤ μ (F l) := measure_mono (hF (le_of_lt (lt_of_not_ge hn)))
    exact (not_lt_of_ge (ht.trans hle)) hl
  let m := sInf A
  have hupper (t : ℝ) (ht : m < t) : μ univ / 2 ≤ μ (F t) := by
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hA ht
    exact hr.trans (measure_mono (hF hrt.le))
  have hlower (t : ℝ) (ht : t < m) : μ (F t) < μ univ / 2 :=
    lt_of_not_ge (fun hh => (not_le_of_gt ht) (csInf_le hAb hh))
  have hinter : (⋂ t > m, F t) = F m := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx
      exact le_of_forall_gt_imp_ge_of_dense (fun t ht => hx t ht)
    · intro hx t ht
      exact hF ht.le hx
  have hright : μ univ / 2 ≤ μ (F m) := by
    have ht := tendsto_measure_biInter_gt (μ := μ) (a := m)
      (fun r _ => hFm r) (fun _ _ _ h => hF h)
      ⟨m + 1, by linarith, measure_ne_top _ _⟩
    rw [hinter] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hupper t ht
  let r (n : ℕ) : ℝ := m - 1 / ((n : ℝ) + 1)
  have hrmono : Monotone r := by
    intro i j hij
    dsimp only [r]
    gcongr
  have hrlim : Tendsto r atTop (𝓝 m) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrunion : (⋃ n, F (r n)) = {x | f x < m} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (sub_lt_self m (by positivity))
    · intro hx
      obtain ⟨n, hn⟩ := (hrlim.eventually (Ioi_mem_nhds hx)).exists
      exact ⟨n, hn.le⟩
  have hleft : μ {x | f x < m} ≤ μ univ / 2 := by
    rw [← hrunion]
    calc
      μ (⋃ n, F (r n)) = ⨆ n, μ (F (r n)) := (hF.comp hrmono).measure_iUnion
      _ ≤ μ univ / 2 := iSup_le fun n =>
        (hlower (r n) (sub_lt_self m (by positivity))).le
  refine ⟨m, hright, ?_⟩
  have hsum := measure_add_measure_compl₀
    (hf.nullMeasurableSet_lt (aestronglyMeasurable_const (b := m)))
  have hc : {x | f x < m}ᶜ = {x | m ≤ f x} := by ext x; simp
  rw [hc] at hsum
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  have hs := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hs
  have hl := ENNReal.toReal_mono (by finiteness) hleft
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hl ⊢
  linarith

omit [I.Boundaryless] in
/-- The frozen physical median existence statement, without an L¹ or global L² premise. -/
theorem medianExistence (g : SmoothRiemannianMetric I M) : MedianExistence g := by
  intro hvol f hf
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  exact exists_measure_median μ hvol.1 hf

/-- The exact variance identity for a finite physical measure and its normalized mean. -/
private theorem integral_variance_identity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {u : X → ℝ} (hu : MemLp u 2 μ) (c : ℝ)
    (hc : (∫ x, u x ∂μ) = (μ univ).toReal * c) :
    (∫ x, (u x - c) ^ 2 ∂μ) = (∫ x, u x ^ 2 ∂μ) - (μ univ).toReal * c ^ 2 := by
  have hui : Integrable u μ := hu.integrable (by norm_num)
  have he : (fun x => (u x - c) ^ 2) = (fun x => u x ^ 2 - 2 * c * u x + c ^ 2) := by
    funext x
    ring
  have hi : Integrable (fun x => u x ^ 2 - 2 * c * u x) μ :=
    hu.integrable_sq.sub (hui.const_mul (2 * c))
  rw [he, integral_add hi (integrable_const _),
    integral_sub hu.integrable_sq (hui.const_mul (2 * c)), integral_const_mul, integral_const,
    hc, smul_eq_mul, Measure.real]
  ring

/-- A half-volume one-sided set bounds the square of a proposed mean by the variance. -/
private theorem half_measure_variance_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {u : X → ℝ} (hu : MemLp u 2 μ) (c : ℝ)
    {A : Set X} (hA : NullMeasurableSet A μ) (hmass : μ univ / 2 ≤ μ A)
    (hpoint : ∀ x ∈ A, c ^ 2 ≤ (u x - c) ^ 2) :
    (μ univ).toReal / 2 * c ^ 2 ≤ ∫ x, (u x - c) ^ 2 ∂μ := by
  have hv : Integrable (fun x => (u x - c) ^ 2) μ :=
    (hu.sub (memLp_const c)).integrable_sq
  have hmassr := ENNReal.toReal_mono (measure_ne_top μ A) hmass
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hmassr
  have hi : (μ A).toReal * c ^ 2 ≤ ∫ x in A, (u x - c) ^ 2 ∂μ := by
    have hh := integral_mono_ae (integrable_const (c ^ 2)) hv.restrict
      ((ae_restrict_mem₀ hA).mono fun x hx => hpoint x hx)
    simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real] using hh
  exact (mul_le_mul_of_nonneg_right hmassr (sq_nonneg c)).trans
    (hi.trans (setIntegral_le_integral hv (ae_of_all _ fun x => sq_nonneg (u x - c))))

/-- The factor-three estimate follows from the two literal half-volume inequalities. -/
private theorem median_variance_measure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {u : X → ℝ} (hu : MemLp u 2 μ) (c : ℝ)
    (hc : (∫ x, u x ∂μ) = (μ univ).toReal * c)
    (hm : μ univ / 2 ≤ μ {x | u x ≤ 0} ∧ μ univ / 2 ≤ μ {x | 0 ≤ u x}) :
    (μ univ).toReal / 2 * c ^ 2 ≤ (∫ x, (u x - c) ^ 2 ∂μ) ∧
    (∫ x, u x ^ 2 ∂μ) ≤ 3 * (∫ x, (u x - c) ^ 2 ∂μ) := by
  have hbound : (μ univ).toReal / 2 * c ^ 2 ≤ (∫ x, (u x - c) ^ 2 ∂μ) := by
    by_cases hpos : 0 ≤ c
    · apply half_measure_variance_bound μ hu c
        (hu.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const) hm.1
      intro x hx
      nlinarith [sq_nonneg (u x), mul_nonpos_of_nonpos_of_nonneg hx hpos]
    · apply half_measure_variance_bound μ hu c
        (aestronglyMeasurable_const.nullMeasurableSet_le hu.aestronglyMeasurable) hm.2
      intro x hx
      have hcneg : c ≤ 0 := (lt_of_not_ge hpos).le
      nlinarith [sq_nonneg (u x), mul_nonpos_of_nonneg_of_nonpos hx hcneg]
  refine ⟨hbound, ?_⟩
  have hv := integral_variance_identity μ hu c hc
  linarith

omit [I.Boundaryless] in
/-- The complete physical zero-median variance estimate, with the original factor three. -/
theorem medianVariance (g : SmoothRiemannianMetric I M) : MedianVariance g := by
  intro hvol u hu hm
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  apply median_variance_measure μ hu (physicalAverage g u) _ hm
  unfold physicalAverage
  have hn : (μ univ).toReal ≠ 0 := (ENNReal.toReal_pos hvol.1.ne' hvol.2.ne).ne'
  dsimp only [μ] at hn ⊢
  field_simp

/-- A zero weak Euclidean gradient is constant on each ball, including rank zero. -/
private theorem euclidean_zero_gradient_ball {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball z r))
    (hzero : hu.weakGrad =ᵐ[volume.restrict (Metric.ball z r)] (fun _ => 0)) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (Metric.ball z r)] (fun _ => c) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨u 0, ae_of_all _ fun x => congrArg u (Subsingleton.elim x 0)⟩
  let : NeZero d := ⟨hd⟩
  let ν := volume.restrict (Metric.ball z r)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall z r).measure_lt_top).ne
  let c := ⨍ y in Metric.ball z r, u y
  have hp := Euclidean.integral_sub_average_sq_le_radius_sq_mul_weakGrad hr hu
  have hgrad : (∫ x in Metric.ball z r, ‖hu.weakGrad x‖ ^ 2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    simp only [hx, norm_zero, zero_pow two_ne_zero, Pi.zero_apply]
  rw [hgrad, mul_zero] at hp
  have hi : Integrable (fun x => (u x - c) ^ 2) ν :=
    (hu.memLp.sub (memLp_const c)).integrable_sq
  have hvar : (∫ x, (u x - c) ^ 2 ∂ν) = 0 :=
    le_antisymm hp (integral_nonneg fun x => sq_nonneg (u x - c))
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x - c)) hi).mp hvar
  refine ⟨c, hz.mono fun x hx => ?_⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Local a.e. constants glue on a connected sigma-compact space with positive open measure. -/
private theorem ae_constant_of_local_constants {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [SigmaCompactSpace X] [ConnectedSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {f : X → ℝ}
    (hloc : ∀ x : X, ∃ (V : Set X) (c : ℝ), IsOpen V ∧ x ∈ V ∧
      f =ᵐ[μ.restrict V] (fun _ => c)) :
    ∃ c : ℝ, f =ᵐ[μ] (fun _ => c) := by
  classical
  choose V c hV hxV hc using hloc
  have hsame {x y : X} (hy : y ∈ V x) : c y = c x := by
    let U := V x ∩ V y
    have hU : IsOpen U := (hV x).inter (hV y)
    have hUpos : 0 < μ U := hU.measure_pos μ ⟨y, hy, hxV y⟩
    have hx := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : U ⊆ V x) (hc x)
    have hy := ae_restrict_of_ae_restrict_of_subset (inter_subset_right : U ⊆ V y) (hc y)
    have he : (fun _ : X => c y) =ᵐ[μ.restrict U] (fun _ => c x) := by
      filter_upwards [hy, hx] with z hz hyz
      exact hz.symm.trans hyz
    have : NeZero (μ.restrict U) := ⟨by
      intro hz
      have hm : μ U = 0 := by
        simpa using congrArg (fun ν : Measure X => ν univ) hz
      exact hUpos.ne' hm⟩
    obtain ⟨z, hz⟩ := he.exists
    exact hz
  have hclocal : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).mpr
    intro x
    filter_upwards [(hV x).mem_nhds (hxV x)] with y hy
    exact hsame hy
  obtain ⟨a, ha⟩ := hclocal.exists_eq_const
  obtain ⟨A, hA, hcover⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x => (hV x).mem_nhds (hxV x))
  refine ⟨a, ?_⟩
  have he : f =ᵐ[μ.restrict (⋃ x ∈ A, V x)] (fun _ => a) := by
    apply (ae_eq_restrict_biUnion_iff V hA f (fun _ => a)).mpr
    intro x _
    simpa only [ha, Function.const_apply] using hc x
  simpa only [hcover, Measure.restrict_univ] using he

section ZeroGradientChartTransport

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
open DifferentialGeometry.Tensor.Coordinates

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma ae_map_chartInverse_iff (α : M) (μ : Measure E)
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I α).target) {P : M → Prop} :
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔
      ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
  let T := (extChartAt I α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I α x, (extChartAt I α).map_source hx⟩,
          (extChartAt I α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : Measure T := Measure.comap Subtype.val μ
  have hmap : Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  have hinv : AEMeasurable (extChartAt I α).symm μ := by
    have ht : AEMeasurable (extChartAt I α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm (I := I) α).aemeasurable hT
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsmap : Measure.map s η = μ.map (extChartAt I α).symm := by
    calc
      _ = (Measure.map (Subtype.val : T → E) η).map (extChartAt I α).symm :=
        (AEMeasurable.map_map_of_aemeasurable
          (by simpa only [hmap] using hinv) measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔ ∀ᵐ y ∂η, P (s y) := by
      rw [← hsmap]
      exact hs.ae_map_iff
    _ ↔ ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtype_coe hT).ae_map_iff
        (μ := η) (p := fun y => P ((extChartAt I α).symm y))).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma ae_chartLocalMeasure_of_ae (g : SmoothRiemannianMetric I M) (α : M)
    {P : M → Prop}
    (hP : ∀ᵐ y ∂(modelHaar (E := E)).restrict (extChartAt I α).target,
      P ((extChartAt I α).symm y)) : ∀ᵐ x ∂chartLocalMeasure g α, P x := by
  let ν := (modelHaar (E := E)).restrict (extChartAt I α).target
  let d : E → ℝ≥0∞ := fun y => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  have htarget : ∀ᵐ y ∂ν.withDensity d, y ∈ (extChartAt I α).target :=
    (withDensity_absolutelyContinuous ν d).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target (I := I) α))
  exact (ae_map_chartInverse_iff α (ν.withDensity d) htarget).mpr
    ((withDensity_absolutelyContinuous ν d).ae_le hP)

omit [I.Boundaryless] in
private lemma ae_on_chart_of_ae_inverse (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {W : Set M} (hW : MeasurableSet W) (hWs : W ⊆ (extChartAt I α).source)
    (hWO : ∀ x ∈ W, toEuclidean (extChartAt I α x) ∈ O) {P : M → Prop}
    (hP : ∀ᵐ z ∂volume.restrict O,
      P ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W, P x := by
  have ht : (toEuclidean (E := E)).symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hOs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  let K := (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' closure O)
  have hK : IsCompact K :=
    (hOc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (ht hy)
  have hWK : W ⊆ K := by
    intro x hx
    refine ⟨extChartAt I α x, ?_, (extChartAt I α).left_inv (hWs hx)⟩
    exact ⟨toEuclidean (extChartAt I α x), subset_closure (hWO x hx),
      ContinuousLinearEquiv.symm_apply_apply _ _⟩
  have hEucl := (ae_restrict_iff' hO).mp hP
  have hemb : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← map_toEuclidean_modelHaar_eq_volume (E := E), hemb.ae_map_iff] at hEucl
  have hlocal : ∀ᵐ x ∂chartLocalMeasure g α, x ∈ W → P x := by
    apply ae_chartLocalMeasure_of_ae g α
    filter_upwards [ae_restrict_of_ae hEucl,
      ae_restrict_mem (measurableSet_extChartAt_target (I := I) α)] with y hy hyt hxW
    have hz := hWO _ hxW
    rw [(extChartAt I α).right_inv hyt] at hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy hz
  have hKae : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict K, x ∈ W → P x := by
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs]
    exact ae_restrict_of_ae hlocal
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWK hKae, ae_restrict_mem hW]
    with x hx hxW
  exact hx hxW

/-- A native scalar with zero actual gradient is constant on each controlled coordinate ball. -/
private theorem native_zero_gradient_chart_ball (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (α : M) {z : Eucl} {r : ℝ} (hr : 0 < r)
    (hOc : IsCompact (closure (Metric.ball z r)))
    (hOs : closure (Metric.ball z r) ⊆ Chart.chartTargetEuclid (I := I) α)
    (hW : IsOpen ((chartAt H α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Metric.ball z r))
    (hg : (fun x => (scalarGlobalGradient g a x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict ((chartAt H α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Metric.ball z r)] (fun _ => 0)) :
    ∃ c : ℝ, (fun x => scalarH1ToL2 g a x)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict ((chartAt H α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Metric.ball z r)] (fun _ => c) := by
  let O := Metric.ball z r
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hκ (y : Eucl) (hy : y ∈ O) : κ y ∈ W := by
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      obtain ⟨v, hv, rfl⟩ := hOs (subset_closure hy)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv
    refine ⟨?_, ?_⟩
    · simpa only [κ, extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hyt
    · simpa only [κ, mem_preimage, (extChartAt I α).right_inv hyt,
        ContinuousLinearEquiv.apply_symm_apply] using hy
  have hparts (i : Fin (Module.finrank ℝ E)) :
      (scalarChartPartial g α Metric.isOpen_ball hOc hOs i a : Eucl → ℝ)
        =ᵐ[volume.restrict O] (fun _ => 0) := by
    have hp := (scalarGlobalGradient_coefficients g a α Metric.isOpen_ball hOc hOs).2 i
    have hp0 : (fun x => scalarChartPartial g α Metric.isOpen_ball hOc hOs i a
        (toEuclidean (extChartAt I α x))) =ᵐ[(riemannianVolumeMeasure I M g).restrict W]
        (fun _ => 0) := by
      filter_upwards [hp, hg] with x hx hxg
      have hz : g.inner x (0 : TangentSpace I x) (chartBasisVecFiber (I := I) α i x) = 0 := by
        rw [g.symm]
        exact map_zero _
      calc
        _ = g.inner x (scalarGlobalGradient g a x) (chartBasisVecFiber (I := I) α i x) := hx.symm
        _ = 0 := by rw [hxg]; exact hz
    have hh := ae_chartInverse_of_ae g α Metric.isOpen_ball.measurableSet hOc hOs
      ((ae_restrict_iff' hW.measurableSet).mp hp0)
    filter_upwards [hh, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyO
    have he := hy (hκ y hyO)
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      obtain ⟨v, hv, rfl⟩ := hOs (subset_closure hyO)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv
    simpa only [(extChartAt I α).right_inv hyt,
      ContinuousLinearEquiv.apply_symm_apply] using he
  let hw := scalarChartWeakWitness g α Metric.isOpen_ball hOc hOs a
  have hz : hw.weakGrad =ᵐ[volume.restrict O] (fun _ => 0) := by
    filter_upwards [ae_all_iff.mpr hparts] with y hy
    ext i
    exact hy i
  obtain ⟨c, hc⟩ := euclidean_zero_gradient_ball hr hw hz
  refine ⟨c, ?_⟩
  apply ae_on_chart_of_ae_inverse g α Metric.isOpen_ball.measurableSet hOc hOs
    hW.measurableSet (fun x hx => by simpa only [extChartAt_source_eq_chartAt_source] using hx.1)
    (fun _ hx => hx.2)
  have hraw := chartRestrictionLp_coeFn g α Metric.isOpen_ball.measurableSet hOc hOs 2
    (scalarH1ToL2 g a)
  filter_upwards [hraw, hc, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hc hyO
  exact hy.symm.trans hc

end ZeroGradientChartTransport

/-- Zero actual weak gradient forces an a.e. constant on the original connected manifold. -/
theorem zeroGradientConstant (g : SmoothRiemannianMetric I M) : ZeroGradientConstant g := by
  intro hconn f hpair
  let : ConnectedSpace M := hconn
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨S, _, hcover, hdata⟩ :=
    DifferentialGeometry.Geometry.Coordinates.exists_countable_chartBall_cover (I := I) (M := M)
  apply ae_constant_of_local_constants μ
  intro x
  have hx : x ∈ ⋃ p ∈ S,
      DifferentialGeometry.Geometry.Coordinates.chartBallDomain I p.1 p.2 := by
    rw [hcover]
    trivial
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  obtain ⟨hpS, hxp⟩ := mem_iUnion.mp hp
  obtain ⟨hr, _, hOc, hOs, hW, _, hWc, _⟩ := hdata p hpS
  let W := DifferentialGeometry.Geometry.Coordinates.chartBallDomain I p.1 p.2
  obtain ⟨V, a, _, hWV, hs, hg⟩ := local_native_representative g hpair hWc
  have hsub : W ⊆ V := subset_closure.trans hWV
  have hga : (fun y => (scalarGlobalGradient g a y : E)) =ᵐ[μ.restrict W] (fun _ => 0) :=
    ae_restrict_of_ae_restrict_of_subset hsub hg
  obtain ⟨c, hc⟩ := native_zero_gradient_chart_ball g a p.1
    (z := toEuclidean (extChartAt I p.1 p.1)) (r := p.2) hr hOc hOs hW hga
  refine ⟨W, c, hW, hxp, ?_⟩
  have hsa : (fun y => scalarH1ToL2 g a y) =ᵐ[μ.restrict W] f :=
    ae_restrict_of_ae_restrict_of_subset hsub hs
  exact hsa.symm.trans hc

omit [I.Boundaryless] in
/-- Physical a.e. changes preserve the complete local weak-pair contract. -/
private theorem localWeakPair_congr_ae (g : SmoothRiemannianMetric I M)
    {f f' : M → ℝ} {G G' : ∀ x : M, TangentSpace I x}
    (hp : LocalWeakPair g f G)
    (hf : f =ᵐ[riemannianVolumeMeasure I M g] f')
    (hG : (fun x => (G x : E)) =ᵐ[riemannianVolumeMeasure I M g] (fun x => (G' x : E))) :
    LocalWeakPair g f' G' := by
  have hi (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun x => g.inner x (G x) (X x)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => g.inner x (G' x) (X x)) := by
    filter_upwards [hG] with x hx
    rw [hx]
  have hd (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun x => f x * divergenceG g X x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => f' x * divergenceG g X x) := by
    filter_upwards [hf] with x hx
    rw [hx]
  have hn : (fun x => Real.sqrt (g.inner x (G x) (G x)))
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => Real.sqrt (g.inner x (G' x) (G' x))) := by
    filter_upwards [hG] with x hx
    rw [hx]
  refine ⟨hp.1.congr hf, ⟨fun X => (hp.2.1.1 X).congr (hi X), ?_⟩, ?_, ?_⟩
  · intro X hX
    rw [← integral_congr_ae (hi X), ← integral_congr_ae (hd X)]
    exact hp.2.1.2 X hX
  · intro K hK
    exact ⟨(hp.2.2.1 K hK).1.ae_eq (ae_restrict_of_ae hf),
      (hp.2.2.1 K hK).2.ae_eq (ae_restrict_of_ae hn)⟩
  · intro X hX
    exact ⟨(hp.2.2.2 X hX).1.congr (hi X), (hp.2.2.2 X hX).2.congr (hd X)⟩

/-- Every native scalar element supplies the complete original local weak pair. -/
private theorem native_localWeakPair (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    LocalWeakPair g (fun x => scalarH1ToL2 g a x) (scalarGlobalGradient g a) := by
  refine ⟨(Lp.memLp _).aestronglyMeasurable,
    scalarGlobalGradient_hasWeakRiemannianGradLp g a, ?_, ?_⟩
  · intro K _
    exact ⟨(Lp.memLp _).mono_measure Measure.restrict_le_self,
      (scalarGlobalGradient_energy g a).2.1.mono_measure Measure.restrict_le_self⟩
  · intro X hX
    exact ⟨(scalarGlobalGradient_compact_test g a X hX).1,
      (scalarGlobalGradient_compact_test g a X hX).2.1⟩

/-- The native zero-energy kernel consists of physical a.e. constants on a connected manifold. -/
private theorem native_zero_energy_constant (g : SmoothRiemannianMetric I M)
    (hconn : ConnectedSpace M)
    (a : TensorH1Compl g 0 0) (hzero : scalarMinimalEnergy g a a = 0) :
    ∃ c : ℝ, (fun x => scalarH1ToL2 g a x)
      =ᵐ[riemannianVolumeMeasure I M g] (fun _ => c) := by
  have he := scalarGlobalGradient_energy g a
  have hn := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
  have hi : (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
      ∂riemannianVolumeMeasure I M g) = 0 := by linarith [he.2.2]
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun x => metric_inner_self_nonneg g x (scalarGlobalGradient g a x)) he.1).mp hi
  have hfield : (fun x => (scalarGlobalGradient g a x : E))
      =ᵐ[riemannianVolumeMeasure I M g] (fun _ => 0) := by
    filter_upwards [hz] with x hx
    by_contra hne
    have hp := g.pos x (scalarGlobalGradient g a x) hne
    change g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) = 0 at hx
    linarith
  exact zeroGradientConstant g hconn _
    (localWeakPair_congr_ae g (native_localWeakPair g a) EventuallyEq.rfl hfield)

/-- The physical integral is a continuous linear functional on scalar L² at finite volume. -/
private def scalarIntegralCLM {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ))

/-- The integral functional evaluates to the original Bochner integral. -/
private theorem scalarIntegralCLM_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) : scalarIntegralCLM μ u = ∫ x, u x ∂μ := by
  simpa only [scalarIntegralCLM, innerSL_apply_apply, Measure.restrict_univ] using
    L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ univ) u

/-- The squared scalar L² norm is the integral of the actual representative's square. -/
private theorem scalar_L2_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

/-- Failure of coercivity gives native mean-zero elements of unit scalar norm
and vanishing energy. -/
private theorem normalized_meanZero_sequence (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g)
    (hbad : ∀ C : ℝ, 0 < C → ∃ a : TensorH1Compl g 0 0,
      (∫ x, scalarH1ToL2 g a x ∂riemannianVolumeMeasure I M g) = 0 ∧
        C * scalarMinimalEnergy g a a < ‖scalarH1ToL2 g a‖ ^ 2) :
    ∃ s : ℕ → TensorH1Compl g 0 0, ∀ n,
      (∫ x, scalarH1ToL2 g (s n) x ∂riemannianVolumeMeasure I M g) = 0 ∧
      ‖scalarH1ToL2 g (s n)‖ = 1 ∧
      scalarMinimalEnergy g (s n) (s n) ≤ 1 / ((n : ℝ) + 1) ∧ ‖s n‖ ≤ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  choose a hmean hbad using fun n : ℕ => hbad ((n : ℝ) + 1) (by positivity)
  have hnpos (n : ℕ) : 0 < ‖scalarH1ToL2 g (a n)‖ := by
    have he := scalarMinimalEnergy_nonneg g (a n)
    have hh := hbad n
    have hp : 0 < ‖scalarH1ToL2 g (a n)‖ ^ 2 :=
      (mul_nonneg (by positivity) he).trans_lt hh
    nlinarith [norm_nonneg (scalarH1ToL2 g (a n))]
  let s (n : ℕ) := ‖scalarH1ToL2 g (a n)‖⁻¹ • a n
  refine ⟨s, fun n => ?_⟩
  have hsmean : (∫ x, scalarH1ToL2 g (s n) x ∂μ) = 0 := by
    rw [← scalarIntegralCLM_apply μ, show scalarH1ToL2 g (s n) =
      ‖scalarH1ToL2 g (a n)‖⁻¹ • scalarH1ToL2 g (a n) from map_smul _ _ _,
      map_smul, scalarIntegralCLM_apply, hmean n, smul_zero]
  have hsnorm : ‖scalarH1ToL2 g (s n)‖ = 1 := by
    simp only [s, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hnpos n).ne'
  have hsenergy : scalarMinimalEnergy g (s n) (s n) ≤ 1 / ((n : ℝ) + 1) := by
    have he : scalarMinimalEnergy g (s n) (s n) =
        scalarMinimalEnergy g (a n) (a n) / ‖scalarH1ToL2 g (a n)‖ ^ 2 := by
      simp only [s, map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [he]
    apply (div_le_div_iff₀ (sq_pos_of_pos (hnpos n)) (by positivity : 0 < (n : ℝ) + 1)).mpr
    simpa only [one_mul, mul_comm] using (hbad n).le
  refine ⟨hsmean, hsnorm, hsenergy, ?_⟩
  have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (s n)
  rw [hsnorm] at he
  have hb : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [norm_nonneg (s n)]

/-- Compactness and the actual zero-energy kernel give a uniform native mean-zero estimate. -/
private theorem exists_meanZero_coercivity (g : SmoothRiemannianMetric I M)
    (hconn : ConnectedSpace M) (hvol : FinitePositiveVolume g) (hcompact : GlobalCompactness g) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ a : TensorH1Compl g 0 0,
      (∫ x, scalarH1ToL2 g a x ∂riemannianVolumeMeasure I M g) = 0 →
        ‖scalarH1ToL2 g a‖ ^ 2 ≤ CP * scalarMinimalEnergy g a a := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  by_contra hn
  push Not at hn
  obtain ⟨s, hs⟩ := normalized_meanZero_sequence g hvol hn
  obtain ⟨σ, u, hσ, hu⟩ := hcompact s 2 (fun n => (hs n).2.2.2)
  have hunorm : ‖u‖ = 1 := by
    have ht : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖u‖) :=
      hu.norm.congr' (Eventually.of_forall fun n => (hs (σ n)).2.1)
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have humean : (∫ x, u x ∂μ) = 0 := by
    have ht := ((scalarIntegralCLM μ).continuous.tendsto u).comp hu
    have he : ∀ n, scalarIntegralCLM μ (scalarH1ToL2 g (s (σ n))) = 0 := by
      intro n
      rw [scalarIntegralCLM_apply]
      exact (hs (σ n)).1
    simp only [Function.comp_def, he, scalarIntegralCLM_apply] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hE : Tendsto (fun n => scalarMinimalEnergy g (s n) (s n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => scalarMinimalEnergy_nonneg g (s n))
      (fun n => (hs n).2.2.1) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨a, _, _, hJa, _, _, _, _, hlow⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g (fun n => s (σ n)) u (2 : NNReal)
      (fun n => (hs (σ n)).2.2.2) hu
  have hdefect : (fun n => ‖s (σ n)‖ ^ 2 - ‖scalarH1ToL2 g (s (σ n))‖ ^ 2) =
      (fun n => scalarMinimalEnergy g (s (σ n)) (s (σ n))) := by
    funext n
    linarith [norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (s (σ n))]
  have hElim := (hE.comp hσ.tendsto_atTop).liminf_eq
  dsimp only [Function.comp_def] at hElim
  rw [hdefect, hElim] at hlow
  have haenergy : scalarMinimalEnergy g a a = 0 := by
    have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
    rw [hJa] at he
    have hp := scalarMinimalEnergy_nonneg g a
    linarith
  obtain ⟨c, hc⟩ := native_zero_energy_constant g hconn a haenergy
  rw [hJa] at hc
  have hcint : (∫ x, u x ∂μ) = (μ univ).toReal * c := by
    rw [integral_congr_ae hc, integral_const, smul_eq_mul, Measure.real]
  have hmass : 0 < (μ univ).toReal := ENNReal.toReal_pos hvol.1.ne' hvol.2.ne
  have hc0 : c = 0 := by
    rw [humean] at hcint
    exact (mul_eq_zero.mp hcint.symm).resolve_left hmass.ne'
  have hu0 : u = 0 := by
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_zero ℝ 2 μ] with x hx hz
    rw [hc0] at hx
    exact hx.trans hz.symm
  rw [hu0, norm_zero] at hunorm
  exact zero_ne_one hunorm

/-- Native energy equals the physical integral of the original global gradient. -/
private theorem native_energy_eq_integral (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g a a = ∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
        ∂riemannianVolumeMeasure I M g := by
  have hn := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
  have he := (scalarGlobalGradient_energy g a).2.2
  linarith

/-- Capacity permits centering in the same native completion, with identical physical energy. -/
private theorem native_center (g : SmoothRiemannianMetric I M) (hvol : FinitePositiveVolume g)
    (hcap : CapacityCutoffs g) (a : TensorH1Compl g 0 0) :
    ∃ b : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => scalarH1ToL2 g a x - physicalAverage g (scalarH1ToL2 g a)) ∧
      (∫ x, scalarH1ToL2 g b x ∂riemannianVolumeMeasure I M g) = 0 ∧
      scalarMinimalEnergy g b b = scalarMinimalEnergy g a a := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  let m := physicalAverage g (scalarH1ToL2 g a)
  obtain ⟨c, hc⟩ := constantRealization g hvol hcap (-m)
  let b := a + c
  have hb : (fun x => scalarH1ToL2 g b x) =ᵐ[μ] (fun x => scalarH1ToL2 g a x - m) := by
    change (fun x => scalarH1ToL2 g (a + c) x) =ᵐ[μ] _
    rw [map_add]
    filter_upwards [Lp.coeFn_add (scalarH1ToL2 g a) (scalarH1ToL2 g c), hc.1] with x hx hcx
    rw [hx]
    change scalarH1ToL2 g a x + scalarH1ToL2 g c x = _
    rw [hcx]
    rfl
  have hg : (fun x => (scalarGlobalGradient g b x : E))
      =ᵐ[μ] (fun x => (scalarGlobalGradient g a x : E)) := by
    filter_upwards [scalarGlobalGradient_add g a c, hc.2.1] with x hx hcx
    simpa only [hcx, add_zero] using hx
  refine ⟨b, hb, ?_, ?_⟩
  · rw [integral_congr_ae hb, integral_sub ((Lp.memLp _).integrable (by norm_num))
      (integrable_const m), integral_const, smul_eq_mul, Measure.real]
    have hn : (μ univ).toReal ≠ 0 := (ENNReal.toReal_pos hvol.1.ne' hvol.2.ne).ne'
    dsimp only [m, physicalAverage]
    change (∫ x, scalarH1ToL2 g a x ∂μ) -
      (μ univ).toReal * ((μ univ).toReal⁻¹ * ∫ x, scalarH1ToL2 g a x ∂μ) = 0
    field_simp
    ring
  · rw [native_energy_eq_integral, native_energy_eq_integral]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]

/-- The original geometric premises produce a positive native Poincare constant. -/
private theorem exists_nativePoincare (g : SmoothRiemannianMetric I M) (h : GeometricPremises g) :
    ∃ CP : ℝ, 0 < CP ∧ NativePoincare g CP := by
  obtain ⟨CP, hCP, hb⟩ := exists_meanZero_coercivity g h.1 h.2.1 (globalCompactness g h)
  refine ⟨CP, hCP, fun a => ?_⟩
  obtain ⟨b, hs, hm, he⟩ := native_center g h.2.1 h.2.2.2 a
  have hh := hb b hm
  rw [scalar_L2_norm_sq, he] at hh
  convert hh using 1
  apply integral_congr_ae
  exact hs.symm.mono (fun x hx => congrArg (fun t : ℝ => t ^ 2) hx)

/-- The same native constant controls the original globally L² weak pair. -/
private theorem originalPoincare_of_native (g : SmoothRiemannianMetric I M)
    (hcap : CapacityCutoffs g) {CP : ℝ} (hP : NativePoincare g CP) : OriginalPoincare g CP := by
  intro f G hp hf hG
  obtain ⟨a, ha⟩ := realizesPair_of_capacity g hcap hp.2.1 hf hG
  have hm : physicalAverage g (scalarH1ToL2 g a) = physicalAverage g f := by
    unfold physicalAverage
    rw [integral_congr_ae ha.1]
  have hh := hP a
  rw [hm, ha.2.2.2] at hh
  convert hh using 1
  apply integral_congr_ae
  exact ha.1.symm.mono (fun x hx => congrArg (fun t : ℝ => (t - physicalAverage g f) ^ 2) hx)

/-- One positive constant gives both original and native Poincare inequalities. -/
private theorem exists_native_original_Poincare (g : SmoothRiemannianMetric I M)
    (h : GeometricPremises g) :
    ∃ CP : ℝ, 0 < CP ∧ NativePoincare g CP ∧ OriginalPoincare g CP := by
  obtain ⟨CP, hCP, hP⟩ := exists_nativePoincare g h
  exact ⟨CP, hCP, hP, originalPoincare_of_native g h.2.2.2 hP⟩

omit [I.Boundaryless] in
/-- Finite physical gradient length gives an integrable squared metric length. -/
private theorem finiteGradientEnergy_integrable (g : SmoothRiemannianMetric I M)
    {G : ∀ x : M, TangentSpace I x} (hG : FiniteGradientEnergy g G) :
    Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) := by
  have h := hG.integrable_sq
  simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using h

omit [I.Boundaryless] in
/-- A measurable coefficient bounded by one decreases the original physical energy. -/
private theorem metric_coefficient_energy_le (g : SmoothRiemannianMetric I M)
    {G : ∀ x : M, TangentSpace I x} (hG : FiniteGradientEnergy g G) {k : M → ℝ}
    (hk : AEStronglyMeasurable k (riemannianVolumeMeasure I M g))
    (hb : ∀ x, |k x| ≤ 1) :
    FiniteGradientEnergy g (fun x => k x • G x) ∧
      physicalEnergy g (fun x => k x • G x) ≤ physicalEnergy g G := by
  let μ := riemannianVolumeMeasure I M g
  have hs : (fun x => Real.sqrt (g.inner x (k x • G x) (k x • G x))) =
      (fun x => |k x| * Real.sqrt (g.inner x (G x) (G x))) := by
    funext x
    exact Geometry.Riemannian.sqrt_inner_smul g x (k x) (G x)
  have hm : FiniteGradientEnergy g (fun x => k x • G x) := by
    change MemLp _ 2 μ
    rw [hs]
    apply hG.mono' (hk.norm.mul hG.aestronglyMeasurable)
    filter_upwards [] with x
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (hb x) (Real.sqrt_nonneg _)).trans_eq (one_mul _)
  refine ⟨hm, integral_mono_ae (finiteGradientEnergy_integrable g hm)
    (finiteGradientEnergy_integrable g hG) ?_⟩
  filter_upwards [] with x
  have he : g.inner x (k x • G x) (k x • G x) = k x ^ 2 * g.inner x (G x) (G x) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [he]
  have hk2 : k x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (k x)).mpr (hb x)
  exact (mul_le_mul_of_nonneg_right hk2 (metric_inner_self_nonneg g x (G x))).trans_eq
    (one_mul _)

omit [I.Boundaryless] in
/-- The same two half-volume sets remain on the correct side of every centered clip. -/
private theorem physicalMedian_clip (g : SmoothRiemannianMetric I M) {f : M → ℝ} {m R : ℝ}
    (hm : IsPhysicalMedian g f m) (hR : 0 < R) :
    IsPhysicalMedian g (fun x => scalarClip R (f x - m)) 0 := by
  constructor
  · apply hm.1.trans (measure_mono ?_)
    intro x hx
    change max (-R) (min R (f x - m)) ≤ 0
    exact max_le (by linarith) ((min_le_right _ _).trans (sub_nonpos.mpr hx))
  · apply hm.2.trans (measure_mono ?_)
    intro x hx
    change 0 ≤ max (-R) (min R (f x - m))
    exact (le_min hR.le (sub_nonneg.mpr hx)).trans (le_max_right _ _)

/-- Before global L² of the primitive is known, each clip has the same uniform energy bound. -/
private theorem clipped_primitive_bound (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g) (hcap : CapacityCutoffs g) {CP : ℝ}
    (hCP : 0 < CP) (hP : OriginalPoincare g CP) {f : M → ℝ}
    {G : ∀ x : M, TangentSpace I x} (hp : LocalWeakPair g f G)
    (hG : FiniteGradientEnergy g G) {m R : ℝ} (hm : IsPhysicalMedian g f m) (hR : 0 < R) :
    MemLp (fun x => scalarClip R (f x - m)) 2 (riemannianVolumeMeasure I M g) ∧
    IsPhysicalMedian g (fun x => scalarClip R (f x - m)) 0 ∧
    (∫ x, scalarClip R (f x - m) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      3 * CP * physicalEnergy g G ∧
    ∃ b : TensorH1Compl g 0 0, RealizesPair g b (fun x => scalarClip R (f x - m))
      (fun x => scalarClipCoeff R (f x - m) • G x) := by
  have hpclip := (localWeakTruncation g f G hp).2 m R hR
  have hk : AEStronglyMeasurable (fun x => scalarClipCoeff R (f x - m))
      (riemannianVolumeMeasure I M g) :=
    ((scalarClipCoeff_measurable_bound R).1.comp_aemeasurable
      (hp.1.sub (aestronglyMeasurable_const (b := m))).aemeasurable).aestronglyMeasurable
  obtain ⟨hGc, hEc⟩ := metric_coefficient_energy_le g hG hk
    (fun x => (scalarClipCoeff_measurable_bound R).2 (f x - m))
  obtain ⟨hfc, b, hb⟩ := boundedWeakRealization g hvol hcap _ _ hpclip hGc
    ⟨R, fun x => (scalarClipRegularization_data R hR).1 (f x - m) |>.1⟩
  have hmc := physicalMedian_clip g hm hR
  refine ⟨hfc, hmc, ?_, b, hb⟩
  have hv := (medianVariance g hvol _ hfc hmc).2
  have hvP := hP _ _ hpclip hfc hGc
  have hmul := mul_le_mul_of_nonneg_left hEc hCP.le
  linarith

/-- Symmetric hard clips at radii n+1 eventually equal each fixed real number. -/
private theorem scalarClip_nat_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => scalarClip ((n : ℝ) + 1) t) atTop (𝓝 t) := by
  apply tendsto_const_nhds.congr'
  have hn : ∀ᶠ n : ℕ in atTop, |t| < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |t|)
  filter_upwards [hn] with n hn
  have ht : |t| < (n : ℝ) + 1 := by linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  simp only [scalarClip, min_eq_right hr.le, max_eq_right hl.le]

/-- Fatou produces global scalar L² from a uniform bound on the clipped square integrals. -/
private theorem memLp_of_clip_integral_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n : ℕ, MemLp (fun x => scalarClip ((n : ℝ) + 1) (u x)) 2 μ)
    (hb : ∀ n : ℕ, (∫ x, scalarClip ((n : ℝ) + 1) (u x) ^ 2 ∂μ) ≤ B) :
    MemLp u 2 μ ∧ (∫ x, u x ^ 2 ∂μ) ≤ B := by
  have hs (n : ℕ) : eLpNorm (fun x => scalarClip ((n : ℝ) + 1) (u x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B) := by
    have hh := hb n
    rw [Analysis.Integration.integral_sq_eq_l2 (hc n)] at hh
    have hr : (eLpNorm (fun x => scalarClip ((n : ℝ) + 1) (u x)) 2 μ).toReal ≤
        Real.sqrt B := by
      nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B]
    rw [← ENNReal.ofReal_toReal (hc n).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hr
  have ht := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hs)
    (fun n => (hc n).aestronglyMeasurable) hu (ae_of_all μ fun x => scalarClip_nat_tendsto (u x))
  have hm : MemLp u 2 μ := ht.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, ?_⟩
  rw [Analysis.Integration.integral_sq_eq_l2 hm]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr
  nlinarith [Real.sq_sqrt hB, ENNReal.toReal_nonneg (a := eLpNorm u 2 μ)]

/-- Median centering of an original locally weak finite-energy primitive is globally L². -/
private theorem primitive_center_memLp (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g) (hcap : CapacityCutoffs g) {CP : ℝ}
    (hCP : 0 < CP) (hP : OriginalPoincare g CP) {f : M → ℝ}
    {G : ∀ x : M, TangentSpace I x} (hp : LocalWeakPair g f G)
    (hG : FiniteGradientEnergy g G) {m : ℝ} (hm : IsPhysicalMedian g f m) :
    MemLp (fun x => f x - m) 2 (riemannianVolumeMeasure I M g) ∧
      (∫ x, (f x - m) ^ 2 ∂riemannianVolumeMeasure I M g) ≤ 3 * CP * physicalEnergy g G := by
  have hclip (n : ℕ) := clipped_primitive_bound g hvol hcap hCP hP hp hG hm
    (by positivity : 0 < (n : ℝ) + 1)
  apply memLp_of_clip_integral_bound _ (hp.1.sub (aestronglyMeasurable_const (b := m)))
    (mul_nonneg (by positivity) (integral_nonneg fun x => metric_inner_self_nonneg g x (G x)))
    (fun n => (hclip n).1) (fun n => (hclip n).2.2.1)

/-- Any native realization has a smooth compact approximation to the same physical pair. -/
private theorem realization_smooth_approx (g : SmoothRiemannianMetric I M)
    (hcap : CapacityCutoffs g) {f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hp : HasWeakRiemannianGradLp g f G) (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hG : FiniteGradientEnergy g G) {a : TensorH1Compl g 0 0} (ha : RealizesPair g a f G) :
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n)),
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩) atTop (𝓝 a) ∧
      Tendsto (fun n => eLpNorm (fun x => v n x - f x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x)))
        2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  obtain ⟨χ, hχ, hχb, hχlim, hχenergy⟩ := hcap
  obtain ⟨v, hv, hs, hg⟩ := hp.exists_metricL2_approx_of_vanishing_cutoffs
    hf hG χ (fun n => (hχ n).1) (fun n => (hχ n).2) hχb hχlim hχenergy
  obtain ⟨c, hc, hJc, _, _⟩ :=
    hp.exists_tendsto_tensorH1Compl_of_metricL2_approx hf hG v hv hs hg
  have he : c = a := by
    apply scalarH1ToL2_injective g
    apply Lp.ext
    change scalarH1ToL2 g c = hf.toLp f at hJc
    rw [hJc]
    exact hf.coeFn_toLp.trans ha.1.symm
  subst c
  exact ⟨v, hv, hc, hs, hg⟩

/-- The original finite-energy pair produces the full native primitive and its exact clips. -/
private theorem nativePrimitiveResult (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g) (hcap : CapacityCutoffs g) {CP : ℝ}
    (hCP : 0 < CP) (hP : OriginalPoincare g CP) {f : M → ℝ}
    {G : ∀ x : M, TangentSpace I x} (hp : LocalWeakPair g f G)
    (hG : FiniteGradientEnergy g G) {m : ℝ} (hm : IsPhysicalMedian g f m) :
    NativePrimitiveResult g CP f G m := by
  let μ := riemannianVolumeMeasure I M g
  let fN (n : ℕ) (x : M) := scalarClip ((n : ℝ) + 1) (f x - m)
  let GN (n : ℕ) (x : M) := scalarClipCoeff ((n : ℝ) + 1) (f x - m) • G x
  obtain ⟨hf, hineq⟩ := primitive_center_memLp g hvol hcap hCP hP hp hG hm
  have hshift := localWeakPair_sub_const g hp m
  obtain ⟨a, ha⟩ := realizesPair_of_capacity g hcap hshift.2.1 hf hG
  obtain ⟨v, hv, hva, hvs, hvg⟩ := realization_smooth_approx g hcap hshift.2.1 hf hG ha
  have hcl (n : ℕ) := clipped_primitive_bound g hvol hcap hCP hP hp hG hm
    (by positivity : 0 < (n : ℝ) + 1)
  choose b hb using fun n => (hcl n).2.2.2
  have hbt (n : ℕ) : b n = scalarH1Truncation g ⟨(n : ℝ) + 1, by positivity⟩ a := by
    obtain ⟨hc, _, _, hj, _⟩ := scalarH1Truncation_spec g ⟨(n : ℝ) + 1, by positivity⟩ a
    apply scalarH1ToL2_injective g
    apply Lp.ext
    rw [hj]
    filter_upwards [(hb n).1, hc.coeFn_toLp, ha.1] with x hx hy hz
    rw [hx, hy, hz]
  have hbtend : Tendsto b atTop (𝓝 a) := by
    change Tendsto (fun n => b n) atTop (𝓝 a)
    simpa only [hbt] using (scalarH1Truncation_tendsto g a).2.1
  have hform : Tendsto (fun n => ‖scalarH1ToL2 g (b n - a)‖ ^ 2 +
      scalarMinimalEnergy g (b n - a) (b n - a)) atTop (𝓝 0) := by
    have h := (hbtend.sub (tendsto_const_nhds (x := a))).norm.pow 2
    simpa only [norm_scalarH1ToL2_sq_add_scalarMinimalEnergy, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using h
  refine ⟨⟨hm, hf, hineq, v, hv, hvs, hvg⟩, a, b, ha, hb, ?_, hbtend, hform,
    ⟨v, hv, hva, hvs, hvg⟩, ?_⟩
  · intro n
    have hmn : IsPhysicalMedian g (fN n) 0 := (hcl n).2.1
    have hfn : MemLp (fN n) 2 μ := (hcl n).1
    obtain ⟨hmean, hvar⟩ := medianVariance g hvol (fN n) hfn hmn
    have hlocal : LocalWeakPair g (fN n) (GN n) :=
      (localWeakTruncation g f G hp).2 m ((n : ℝ) + 1) (by positivity)
    have hk : AEStronglyMeasurable
        (fun x => scalarClipCoeff ((n : ℝ) + 1) (f x - m)) μ :=
      ((scalarClipCoeff_measurable_bound ((n : ℝ) + 1)).1.comp_aemeasurable
        (hp.1.sub (aestronglyMeasurable_const (b := m))).aemeasurable).aestronglyMeasurable
    obtain ⟨hGn, hEn⟩ := metric_coefficient_energy_le g hG hk
      (fun x => (scalarClipCoeff_measurable_bound ((n : ℝ) + 1)).2 (f x - m))
    have hpn := hP (fN n) (GN n) hlocal hfn hGn
    rw [← (hb n).2.2.2] at hpn hEn
    exact ⟨hfn, hmn, hmean, hvar, hpn, hEn⟩
  · intro c hc
    exact scalarH1ToL2_injective g (Lp.ext (hc.trans ha.1.symm))

/-- The full native headline follows from the original geometric premises alone. -/
theorem nativeContract (g : SmoothRiemannianMetric I M) : NativeContract g := by
  intro h
  obtain ⟨CP, hCP, hN, hP⟩ := exists_native_original_Poincare g h
  refine ⟨CP, hCP, hN, hP, fun f G hp hG => ?_⟩
  obtain ⟨m, hm⟩ := medianExistence g h.2.1 f hp.1
  exact ⟨m, nativePrimitiveResult g h.2.1 h.2.2.2 hCP hP hp hG hm⟩

/-- The physical headline retains the same constant and actual smooth approximating sequence. -/
theorem originalContract (g : SmoothRiemannianMetric I M) : OriginalContract g := by
  intro h
  obtain ⟨CP, hCP, _, hP, hprim⟩ := nativeContract g h
  refine ⟨CP, hCP, hP, fun f G hp hG => ?_⟩
  obtain ⟨m, hm⟩ := hprim f G hp hG
  exact ⟨m, hm.1⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
/-- The characteristic function of a clopen component is locally constant in native charts. -/
private theorem clopen_indicator_smooth (A : Set M) (hA : IsClopen A) :
    ContMDiff I 𝓘(ℝ) ∞ (A.indicator (fun _ => (1 : ℝ))) ∧
      ∀ x, mfderiv I 𝓘(ℝ) (A.indicator (fun _ => (1 : ℝ))) x = 0 := by
  let u := A.indicator (fun _ => (1 : ℝ))
  have he (x : M) : u =ᶠ[𝓝 x] (fun _ => u x) := by
    by_cases hx : x ∈ A
    · filter_upwards [hA.isOpen.mem_nhds hx] with y hy
      simp only [u, indicator_of_mem hx, indicator_of_mem hy]
    · filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [u, indicator_of_notMem hx, indicator_of_notMem hy]
  refine ⟨fun x => contMDiffAt_const.congr_of_eventuallyEq (he x), fun x => ?_⟩
  rw [(he x).mfderiv_eq, mfderiv_const]
  simp

/-- Two positive-volume clopen pieces prevent a global scalar Poincare inequality. -/
theorem disconnectedBoundary (g : SmoothRiemannianMetric I M) : DisconnectedBoundary g := by
  intro hvol hcap A hA hposA hposAc
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  let u := A.indicator (fun _ => (1 : ℝ))
  obtain ⟨hs, hd⟩ := clopen_indicator_smooth (I := I) A hA
  have hg : gradFun g u = (fun x => (0 : TangentSpace I x)) := by
    funext x
    exact gradFun_eq_zero_of_mfderiv_eq_zero g u (hd x)
  have hp : HasWeakRiemannianGradLp g u (fun _ => 0) := by
    have h := Equivalence.hasWeakRiemannianGradLp_gradFun (I := I) (M := M) g hs
    rw [hg] at h
    exact h
  have hu : MemLp u 2 μ := MemLp.of_bound hs.continuous.aestronglyMeasurable 1
    (ae_of_all μ fun x => by by_cases hx : x ∈ A <;> simp [u, hx])
  have hG : FiniteGradientEnergy g (fun _ => 0) := by simp [FiniteGradientEnergy]
  obtain ⟨a, ha⟩ := realizesPair_of_capacity g hcap hp hu hG
  have he : scalarMinimalEnergy g a a = 0 := by
    rw [ha.2.2.2]
    change (∫ x, g.inner x 0 0 ∂μ) = 0
    have hz (x : M) : g.inner x (0 : TangentSpace I x) 0 = 0 := map_zero _
    simp only [hz, integral_zero]
  have hv (c : ℝ) : 0 < ∫ x, (u x - c) ^ 2 ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((hu.sub (memLp_const c)).integrable_sq)).mp hz.symm
    have hconst : u =ᵐ[μ] (fun _ => c) := by
      filter_upwards [hzero] with x hx
      change (u x - c) ^ 2 = 0 at hx
      nlinarith [sq_nonneg (u x - c)]
    obtain ⟨x, hx, hxc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hposA.ne'
      (ae_restrict_of_ae hconst)
    obtain ⟨y, hy, hyc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hposAc.ne'
      (ae_restrict_of_ae hconst)
    simp only [u, indicator_of_mem hx] at hxc
    simp only [u, indicator_of_notMem hy] at hyc
    linarith
  have hvariance : 0 < ∫ x,
      (scalarH1ToL2 g a x - physicalAverage g (scalarH1ToL2 g a)) ^ 2 ∂μ := by
    have heq : (fun x => (scalarH1ToL2 g a x -
        physicalAverage g (scalarH1ToL2 g a)) ^ 2) =ᵐ[μ]
        (fun x => (u x - physicalAverage g (scalarH1ToL2 g a)) ^ 2) :=
      ha.1.mono (fun x hx => congrArg
        (fun t : ℝ => (t - physicalAverage g (scalarH1ToL2 g a)) ^ 2) hx)
    rw [integral_congr_ae heq]
    exact hv _
  refine ⟨a, ha, hvariance, fun CP hP => ?_⟩
  have h := hP a
  rw [he, mul_zero] at h
  exact (not_le_of_gt hvariance) h

/-- Every member of the frozen native family is produced without additional geometric premises. -/
theorem completeNativeFamily (g : SmoothRiemannianMetric I M) : CompleteNativeFamily g :=
  ⟨regularCompactExhaustion g, localRellich g, zeroGradientConstant g, localWeakTruncation g,
    medianExistence g, medianVariance g, boundedWeakRealization g, constantRealization g,
    nativeSobolevExtension g, globalCompactness g, nativeContract g, originalContract g,
    disconnectedBoundary g⟩

/-- A smooth compact scalar supplies the literal local weak pair and finite physical energy. -/
private theorem smooth_compact_localWeakPair (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    LocalWeakPair g f (gradFun g f) ∧ FiniteGradientEnergy g (gradFun g f) := by
  let S : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
  let a := smoothToTensorH1Compl g 0 0 S
  have hs := (scalar_core_identities g f hf hfc).1
  have hg : (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (gradFun g f x : E)) := by
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using scalarGlobalGradient_apply_core g S
  refine ⟨localWeakPair_congr_ae g (native_localWeakPair g a) hs hg, ?_⟩
  apply (scalarGlobalGradient_energy g a).2.1.ae_eq
  filter_upwards [hg] with x hx
  rw [hx]

omit [I.Boundaryless] in
/-- On a compact manifold the constant cutoff is the required actual capacity family. -/
private theorem compact_capacityCutoffs [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    CapacityCutoffs g := by
  refine ⟨fun _ _ => 1, fun _ => ⟨contMDiff_const, HasCompactSupport.of_compactSpace _⟩,
    fun _ _ => ⟨zero_le_one, le_rfl⟩, ae_of_all _ (fun _ => tendsto_const_nhds), ?_⟩
  have hz : (fun x => Real.sqrt (g.inner x (gradFun g (fun _ => (1 : ℝ)) x)
      (gradFun g (fun _ => (1 : ℝ)) x))) = (fun _ => 0) := by
    funext x
    rw [gradFun_const]
    have h0 : g.inner x (0 : TangentSpace I x) 0 = 0 := map_zero _
    rw [h0, Real.sqrt_zero]
  change Tendsto (fun _ : ℕ => eLpNorm
    (fun x => Real.sqrt (g.inner x (gradFun g (fun _ => (1 : ℝ)) x)
      (gradFun g (fun _ => (1 : ℝ)) x))) 2
    (riemannianVolumeMeasure I M g)) atTop (𝓝 0)
  rw [hz]
  simpa only [eLpNorm_fun_zero] using
    (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := (atTop : Filter ℕ)))

omit [I.Boundaryless] in
/-- The physical volume of an inhabited compact manifold is finite and strictly positive. -/
private theorem compact_finitePositiveVolume [CompactSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric I M) : FinitePositiveVolume g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact ⟨isOpen_univ.measure_pos μ univ_nonempty, measure_lt_top μ univ⟩

/-- The existing compact-manifold Sobolev theorem supplies the literal core gain
in rank at least two. -/
private theorem compact_coreSobolev [CompactSpace M] (g : SmoothRiemannianMetric I M)
    (hdim : 2 ≤ Module.finrank ℝ E) : ∃ q C : ℝ, CoreSobolev g q C := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨q, hq, B, hB, hb⟩ := exists_eLpNorm_gt_two_bound_smooth g hdim
  let C := 2 * B.toReal ^ 2 + 1
  refine ⟨q, C, hq, by dsimp [C]; positivity, fun f hf hfc => ?_⟩
  have hscalar : MemLp f 2 μ := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    exact hf.continuous.memLp_of_hasCompactSupport hfc
  have hgradient := (smooth_compact_localWeakPair g hf hfc).2
  have hbound := hb hf
  have hfinite : B * (eLpNorm f 2 μ +
      eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr
      ⟨hscalar.eLpNorm_ne_top, hgradient.eLpNorm_ne_top⟩)
  have hmem : MemLp f (ENNReal.ofReal q) μ := hbound.trans_lt (lt_top_iff_ne_top.mpr hfinite)
  refine ⟨hmem, ?_⟩
  have hr := ENNReal.toReal_mono hfinite hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hscalar.eLpNorm_ne_top
    hgradient.eLpNorm_ne_top] at hr
  let s := (eLpNorm f 2 μ).toReal
  let t := (eLpNorm (fun x => Real.sqrt
    (g.inner x (gradFun g f x) (gradFun g f x))) 2 μ).toReal
  have hs : (∫ x, f x ^ 2 ∂μ) = s ^ 2 := Analysis.Integration.integral_sq_eq_l2 hscalar
  have ht : physicalEnergy g (gradFun g f) = t ^ 2 := by
    have hh := Analysis.Integration.integral_sq_eq_l2 hgradient
    change (∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂μ) = t ^ 2
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hh
  rw [hs, ht]
  have hsq : (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      (B.toReal * (s + t)) ^ 2 :=
    (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).mpr hr
  have hsum : (s + t) ^ 2 ≤ 2 * (s ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (s - t)]
  have hm := mul_le_mul_of_nonneg_left hsum (sq_nonneg B.toReal)
  dsimp only [C]
  rw [mul_pow] at hsq
  nlinarith [sq_nonneg s, sq_nonneg t]

/-- A nonconstant smooth compact scalar on a connected manifold has positive physical energy. -/
private theorem smooth_compact_energy_pos (g : SmoothRiemannianMetric I M)
    (hconn : ConnectedSpace M) (hcap : CapacityCutoffs g) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hne : ∃ x y, f x ≠ f y) : 0 < physicalEnergy g (gradFun g f) := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨hp, hG⟩ := smooth_compact_localWeakPair g hf hfc
  have hL : MemLp f 2 μ := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    exact hf.continuous.memLp_of_hasCompactSupport hfc
  obtain ⟨a, ha⟩ := realizesPair_of_capacity g hcap hp.2.1 hL hG
  apply lt_of_le_of_ne (integral_nonneg fun x => metric_inner_self_nonneg g x _)
  intro hz
  have he : scalarMinimalEnergy g a a = 0 := ha.2.2.2.trans hz.symm
  obtain ⟨c, hc⟩ := native_zero_energy_constant g hconn a he
  have heq : f = fun _ => c := Measure.eq_of_ae_eq
    (ha.1.symm.trans hc) hf.continuous continuous_const
  obtain ⟨x, y, hxy⟩ := hne
  exact hxy (by rw [heq])

section SphereWitness
/-- The actual ambient rank used to instantiate the round sphere metric. -/
local instance : Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp⟩

/-- The round sphere and its actual nonconstant height satisfy the complete consumer contract. -/
theorem sphereConsumer : SphereConsumer := by
  let : CompactSpace SphereModel := Metric.sphere.compactSpace _ _
  let : ConnectedSpace SphereModel :=
    Subtype.connectedSpace (isConnected_sphere (E := SphereAmbient)
      (by simp [← Module.finrank_eq_rank]) 0 (by norm_num : (0 : ℝ) ≤ 1))
  have hcap := compact_capacityCutoffs sphereMetric
  have hgeo : GeometricPremises sphereMetric :=
    ⟨inferInstance, compact_finitePositiveVolume sphereMetric,
      compact_coreSobolev sphereMetric (by simp), hcap⟩
  have hheight : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ sphereHeight :=
    (EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hne : ∃ x y : SphereModel, sphereHeight x ≠ sphereHeight y := by
    let x : SphereModel := ⟨EuclideanSpace.single 0 1, by simp⟩
    let y : SphereModel := ⟨EuclideanSpace.single 0 (-1), by simp⟩
    refine ⟨x, y, ?_⟩
    norm_num [sphereHeight, x, y]
  have hcs : HasCompactSupport sphereHeight := HasCompactSupport.of_compactSpace _
  obtain ⟨hp, hG⟩ := smooth_compact_localWeakPair sphereMetric hheight hcs
  have he := smooth_compact_energy_pos sphereMetric inferInstance hcap hheight hcs hne
  refine ⟨inferInstance, inferInstance, hgeo, hheight, hne, hp, hG, he, fun hN => ?_⟩
  obtain ⟨CP, hCP, hP, _, hprim⟩ := hN hgeo
  exact ⟨CP, hCP, hP, hprim sphereHeight (gradFun sphereMetric sphereHeight) hp hG⟩

end SphereWitness

section PointWitness
private local instance : MeasurableSpace PointModel := borel PointModel
private local instance : BorelSpace PointModel := ⟨rfl⟩

/-- The original rank-zero Euclidean physical measure is the unit Dirac measure. -/
private theorem point_volume :
    riemannianVolumeMeasure 𝓘(ℝ, PointModel) PointModel pointMetric = Measure.dirac 0 := by
  rw [pointMetric, riemannianVolumeMeasure_euclideanMetric]
  have hv : (volume : Measure PointModel) univ = 1 := by
    have he : parallelepiped (EuclideanSpace.basisFun (Fin 0) ℝ) = (univ : Set PointModel) := by
      ext x
      rw [Subsingleton.elim x 0]
      simp [mem_parallelepiped_iff]
    simpa only [he] using (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped
  ext s hs
  by_cases h : (0 : PointModel) ∈ s
  · rw [Subsingleton.eq_univ_of_nonempty ⟨0, h⟩, hv]
    simp
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      h (Subsingleton.elim x 0 ▸ hx))
    simp [he]

/-- The inhabited point satisfies the full consumer, with Poincare constant exactly one. -/
theorem pointConsumer : PointConsumer := by
  have hconst (f : PointModel → ℝ) : f = fun _ => f 0 :=
    funext (fun x => congrArg f (Subsingleton.elim x 0))
  have hmass : riemannianVolumeMeasure 𝓘(ℝ, PointModel) PointModel pointMetric univ = 1 := by
    rw [point_volume]
    simp
  have hcap := compact_capacityCutoffs pointMetric
  have hcore : CoreSobolev pointMetric 4 1 := by
    refine ⟨by norm_num, by norm_num, fun f _ _ => ?_⟩
    rw [hconst f]
    constructor
    · rw [point_volume]
      exact memLp_const _
    · have hzero (x : PointModel) :
          pointMetric.inner x (gradFun pointMetric (fun _ => f 0) x)
            (gradFun pointMetric (fun _ => f 0) x) = 0 := by
        rw [gradFun_const]
        exact map_zero _
      change _ ≤ 1 * ((∫ x, f 0 ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, PointModel) PointModel pointMetric) +
        ∫ x, pointMetric.inner x (gradFun pointMetric (fun _ => f 0) x)
          (gradFun pointMetric (fun _ => f 0) x)
          ∂riemannianVolumeMeasure 𝓘(ℝ, PointModel) PointModel pointMetric)
      simp only [hzero, integral_zero, add_zero, one_mul, point_volume]
      simp
  have hgeo : GeometricPremises pointMetric :=
    ⟨inferInstance, by rw [FinitePositiveVolume, hmass]; norm_num, ⟨4, 1, hcore⟩, hcap⟩
  have hP : NativePoincare pointMetric 1 := by
    intro a
    have hm : physicalAverage pointMetric (scalarH1ToL2 pointMetric a) =
        scalarH1ToL2 pointMetric a 0 := by
      simp [physicalAverage, point_volume]
    have hz : (fun x => (scalarH1ToL2 pointMetric a x -
        physicalAverage pointMetric (scalarH1ToL2 pointMetric a)) ^ 2) = (fun _ => 0) := by
      funext x
      rw [hm, Subsingleton.elim x 0, sub_self, zero_pow (by decide : 2 ≠ 0)]
    rw [hz, integral_zero, one_mul]
    exact scalarMinimalEnergy_nonneg _ _
  have hp (c : ℝ) : LocalWeakPair pointMetric (fun _ => c) (fun _ => 0) ∧
      FiniteGradientEnergy pointMetric (fun _ => 0) := by
    have h := smooth_compact_localWeakPair pointMetric
      (contMDiff_const (c := c)) (HasCompactSupport.of_compactSpace _)
    have he : gradFun pointMetric (fun _ => c) = (fun _ => 0) := funext (gradFun_const _ c)
    rw [he] at h
    exact h
  refine ⟨inferInstance, inferInstance, inferInstance, hmass, hgeo, hP, hp, fun hN c => ?_⟩
  obtain ⟨CP, hCP, _, hPo, _⟩ := hN hgeo
  have hm : IsPhysicalMedian pointMetric (fun _ => c) c := by
    simp [IsPhysicalMedian, point_volume]
  exact ⟨CP, hCP, nativePrimitiveResult pointMetric hgeo.2.1 hcap hCP hPo (hp c).1 (hp c).2 hm⟩

end PointWitness

section FormWitness
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The native one-slot covector evaluates the original form on that same tangent vector. -/
private theorem formCovector_apply (β : DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    formCovector β x v = β x (fun _ => v) := rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The original covector norm is exactly the metric length of its metric dual. -/
private theorem covectorLength_eq_sharp (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : covectorLength g x α =
    Real.sqrt (g.inner x (metricSharp g x α.toLinearMap) (metricSharp g x α.toLinearMap)) := by
  unfold covectorLength
  rw [inner_metricSharp]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Metric flattening preserves the exact physical length. -/
private theorem covectorLength_flat (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : covectorLength g x (g.inner x v) =
      Real.sqrt (g.inner x v v) := by
  have he : metricSharp g x (g.inner x v).toLinearMap = v :=
    (metricFlatMap g x).symm_apply_apply v
  simp only [covectorLength, he]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The covector triangle inequality uses the original metric on the same tangent fiber. -/
private theorem covectorLength_add_le (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorLength g x (α + β) ≤ covectorLength g x α + covectorLength g x β := by
  have he : metricSharp g x (α + β).toLinearMap =
      metricSharp g x α.toLinearMap + metricSharp g x β.toLinearMap :=
    map_add (metricFlatMap g x).symm _ _
  rw [covectorLength_eq_sharp, covectorLength_eq_sharp, covectorLength_eq_sharp, he]
  exact Geometry.Riemannian.sqrt_inner_add_le g x _ _

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Passing from a smooth one-form to its one-slot continuous covector is smooth in charts. -/
private theorem formCovector_contMDiff (β : DifferentialForm I M 1) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (formCovector β x)) := by
  intro x₀
  let ec := trivializationAt (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀
  let ea := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  rw [Bundle.Trivialization.contMDiffAt_section_iff ec
    (mem_baseSet_trivializationAt (E →L[ℝ] ℝ) _ x₀)]
  have hb : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) ∞
      (fun x => (ea ⟨x, β x⟩).2) x₀ :=
    (Bundle.Trivialization.contMDiffAt_section_iff ea
      (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ) _ x₀)).mp (β.contMDiff_toFun x₀)
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply (L.contDiff.contMDiff.contMDiffAt.comp x₀ hb).congr_of_eventuallyEq
  filter_upwards [] with x
  dsimp only [Function.comp_def, ea]
  rw [hom_trivializationAt_apply, continuousAlternatingMap_trivializationAt_apply]
  ext v
  simp [L, formCovector, ContinuousLinearMap.inCoordinates]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The metric dual of the original smooth one-form is a smooth tangent section. -/
private theorem formMetricDual_contMDiff (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 1) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x
      (metricSharp g x (formCovector β x).toLinearMap)) := by
  apply metricSharp_contMDiff_total g
  intro α j
  have h := (formCovector_contMDiff β).contMDiffOn.clm_bundle_apply
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j)
  intro x hx
  have hx' : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
  have hh := h x hx'
  rw [contMDiffWithinAt_totalSpace] at hh
  exact hh.2

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The norm of the original smooth covector field is continuous. -/
private theorem formCovectorLength_continuous (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 1) : Continuous (fun x => covectorLength g x (formCovector β x)) := by
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => metricSharp g x (formCovector β x).toLinearMap, formMetricDual_contMDiff g β⟩
  have hc := (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z).sqrt
  change Continuous (fun x => Real.sqrt (g.inner x
    (metricSharp g x (formCovector β x).toLinearMap)
    (metricSharp g x (formCovector β x).toLinearMap))) at hc
  simpa only [covectorLength_eq_sharp] using hc

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The native one-slot identification preserves addition of forms. -/
private theorem formCovector_add (α β : DifferentialForm I M 1) (x : M) :
    formCovector (α + β) x = formCovector α x + formCovector β x := by
  ext v
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The exterior derivative of a scalar evaluates as the original metric-flattened gradient. -/
private theorem formCovector_differential [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (v : C^∞⟮I, M; ℝ⟯) (x : M) :
    formCovector (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap v)) x =
      g.inner x (gradFun g v x) := by
  ext w
  rw [formCovector_apply]
  change (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction v v.contMDiff) x)
    (fun _ => w) = _
  exact (DifferentialForm.exteriorDerivative_ofFunction_apply v v.contMDiff x w).trans
    (inner_gradFun g v x w).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- Compact smooth scalars have bounded physical gradient length. -/
private theorem smooth_compact_gradient_bound (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ C := by
  have hc := Equivalence.continuous_g_norm_gradFun g hf
  obtain ⟨C, hC⟩ := (hfc.image hc).bddAbove
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have hz : gradFun g f x = 0 := by
      by_contra hn
      exact hx (support_gradFun_subset g f hn)
    rw [hz]
    have h0 : g.inner x (0 : TangentSpace I x) 0 = 0 := map_zero _
    rw [h0, Real.sqrt_zero]
    exact le_max_right _ _

omit [I.Boundaryless] in
/-- A bounded smooth background covector plus the given weak gradient has physical L² length. -/
private theorem background_plus_weak_memLp (g : SmoothRiemannianMetric I M)
    (hvol : FinitePositiveVolume g) {f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hp : LocalWeakPair g f G) (hG : FiniteGradientEnergy g G)
    (β : DifferentialForm I M 1) {C : ℝ}
    (hC : ∀ x, covectorLength g x (formCovector β x) ≤ C) :
    MemLp (fun x => covectorLength g x (formCovector β x + g.inner x (G x)))
      2 (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := ⟨hvol.2⟩
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => metricSharp g x (formCovector β x).toLinearMap, formMetricDual_contMDiff g β⟩
  have hGG : AEStronglyMeasurable (fun x => g.inner x (G x) (G x)) μ :=
    (finiteGradientEnergy_integrable g hG).aestronglyMeasurable
  have hZZ : AEStronglyMeasurable (fun x => g.inner x (Z x) (Z x)) μ :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z).aestronglyMeasurable
  have hGZ : AEStronglyMeasurable (fun x => g.inner x (G x) (Z x)) μ := hp.2.1.1 Z
  have he (x : M) : covectorLength g x (formCovector β x + g.inner x (G x)) =
      Real.sqrt (g.inner x (Z x) (Z x) + g.inner x (G x) (G x) +
        2 * g.inner x (G x) (Z x)) := by
    rw [covectorLength_eq_sharp]
    have hsharp : metricSharp g x (formCovector β x + g.inner x (G x)).toLinearMap =
        Z x + G x := by
      change (metricFlatMap g x).symm ((formCovector β x).toLinearMap +
        metricFlatMap g x (G x)) = _
      rw [map_add, LinearEquiv.symm_apply_apply]
      rfl
    rw [hsharp]
    congr 1
    simp only [map_add, add_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  have hm : AEStronglyMeasurable
      (fun x => covectorLength g x (formCovector β x + g.inner x (G x))) μ := by
    simp only [he]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hZZ.add hGG).add (hGZ.const_mul 2))
  apply ((memLp_const C).add hG).mono' hm
  filter_upwards [] with x
  change ‖covectorLength g x (formCovector β x + g.inner x (G x))‖ ≤
    C + Real.sqrt (g.inner x (G x) (G x))
  rw [Real.norm_of_nonneg (show 0 ≤ covectorLength g x
    (formCovector β x + g.inner x (G x)) from Real.sqrt_nonneg _)]
  exact (covectorLength_add_le g x _ _).trans
    (by rw [covectorLength_flat]; exact add_le_add (hC x) le_rfl)

/-- A supplied global finite-energy primitive yields the original closed-form approximation. -/
theorem closedFormApproximation [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) : ClosedFormApproximation g := by
  intro hN hgeo f G hp hG β hclosed hbounded
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨CP, _, _, _, hprimitive⟩ := hN hgeo
  obtain ⟨m, hm⟩ := hprimitive f G hp hG
  obtain ⟨v, hv, _, hvg⟩ := hm.1.2.2.2
  let V (n : ℕ) : C^∞⟮I, M; ℝ⟯ := ⟨v n, (hv n).1⟩
  let αn (n : ℕ) := β + DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap (V n))
  refine ⟨background_plus_weak_memLp g hgeo.2.1 hp hG β hC,
    V, αn, fun n => (hv n).2, fun _ => rfl, ?_, ?_, ?_⟩
  · intro n
    dsimp only [αn]
    rw [DifferentialForm.exteriorDerivative_add, hclosed,
      DifferentialForm.exteriorDerivative_sq, zero_add]
  · intro n
    obtain ⟨B, hB⟩ := smooth_compact_gradient_bound g (hv n).1 (hv n).2
    refine ⟨C + B, fun x => ?_⟩
    dsimp only [αn]
    rw [formCovector_add, formCovector_differential]
    exact (covectorLength_add_le g x _ _).trans
      (by rw [covectorLength_flat]; exact add_le_add (hC x) (hB x))
  · have he (n : ℕ) (x : M) :
        formCovector (αn n) x - (formCovector β x + g.inner x (G x)) =
          g.inner x (gradFun g (v n) x - G x) := by
      dsimp only [αn]
      rw [formCovector_add, formCovector_differential, map_sub]
      change formCovector β x + g.inner x (gradFun g (v n) x) -
        (formCovector β x + g.inner x (G x)) = _
      abel
    simpa only [he, covectorLength_flat] using hvg

/-- The complete original native family and every required genuine consumer are proved together. -/
theorem completeWithConsumers [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) : CompleteWithConsumers g :=
  ⟨completeNativeFamily g, closedFormApproximation g, emptyBoundary g,
    sphereConsumer, pointConsumer⟩

end FormWitness

end PengPhysicalPoincarePrimitive

end Proofs
