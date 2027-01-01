/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.RicciFlow
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import RicciFlow.Analysis.Sobolev.ScalarRelativeCompactCoreLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conditional physical moving-volume and adjoint pairings

The fixed-reference domination and spatial Green conditions below are local
analytic interfaces. They have to be discharged on the same constructed
trajectories before these candidates can identify an evolving adjoint.
-/

noncomputable section

open Bundle Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Yuan.AdjointLower.Original

section Pairing

variable {M : Type*} [MeasurableSpace M]

/-- The adjoint has the actual source Hilbert measure; the forward map has the
actual target Hilbert measure. -/
def physicalAdjointPairStatement : Prop :=
  ∀ {μs μb : Measure M}
    (P : Lp ℝ 2 μs →L[ℝ] Lp ℝ 2 μb) (f : Lp ℝ 2 μs) (φ : Lp ℝ 2 μb),
    (∫ x, (P f) x * φ x ∂μb) = ∫ x, f x * (P.adjoint φ) x ∂μs

/-- Differentiation with the full volume derivative on the actual product.
The hypotheses name an integrable local majorant of the differentiated
weighted integrand, with the original fields inside that integrand. -/
def differentiatedProductIntegralStatement : Prop :=
  ∀ {μ : Measure M}
    {w u v wr ur vr : ℝ → M → ℝ} {t : ℝ} {J : Set ℝ} {bound : M → ℝ}
    (_hJ : J ∈ 𝓝 t)
    (_hm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => w r x * (u r x * v r x)) μ)
    (_hi : Integrable (fun x => w t x * (u t x * v t x)) μ)
    (_hdm : AEStronglyMeasurable
      (fun x => wr t x * (u t x * v t x) +
        w t x * (ur t x * v t x + u t x * vr t x)) μ)
    (_hdB : ∀ᵐ x ∂μ, ∀ r ∈ J,
      ‖wr r x * (u r x * v r x) + w r x * (ur r x * v r x + u r x * vr r x)‖ ≤ bound x)
    (_hB : Integrable bound μ)
    (_hjets : ∀ᵐ x ∂μ, ∀ r ∈ J,
      HasDerivAt (w · x) (wr r x) r ∧
      HasDerivAt (u · x) (ur r x) r ∧ HasDerivAt (v · x) (vr r x) r),
    Integrable (fun x => wr t x * (u t x * v t x) +
      w t x * (ur t x * v t x + u t x * vr t x)) μ ∧
    HasDerivAt (fun r => ∫ x, w r x * (u r x * v r x) ∂μ)
      (∫ x, wr t x * (u t x * v t x) +
        w t x * (ur t x * v t x + u t x * vr t x) ∂μ) t

/-- The forward heat, backward heat with reaction, and actual forward-clock
volume derivative yield just the skew difference of the Laplace pairings. -/
def movingProductIntegrandStatement : Prop :=
  ∀ {w u v Δu Δv R : ℝ},
    (-R * w) * (u * v) + w * (Δu * v + u * (-Δv + R * v)) =
      w * (Δu * v) - w * (u * Δv)

/-- Apply the physical Green equality at the current time to remove the
actual skew Laplace difference. Each integral is defined by its own
integrability witness. -/
def constOfGreenStatement : Prop :=
  ∀ {μ : Measure M}
    {p : ℝ → ℝ} {A B : M → ℝ} {t : ℝ}
    (_hA : Integrable A μ) (_hB : Integrable B μ)
    (_hGreen : (∫ x, A x ∂μ) = ∫ x, B x ∂μ)
    (_hp : HasDerivAt p (∫ x, (A x - B x) ∂μ) t),
    HasDerivAt p 0 t

/-- One-variable passage from proper times to two genuine endpoint values. -/
def equalTracesFromZeroDerivativeStatement : Prop :=
  ∀ {s b : ℝ} {p : ℝ → ℝ}
    (_hsb : s ≤ b) (_hc : ContinuousOn p (Icc s b))
    (_hd : ∀ r ∈ Ioo s b, HasDerivAt p 0 r),
    p b = p s

/-- The backward equation and the moving volume cancel the reaction against
an actual differentiable physical test in the forward clock. -/
def backwardTestIntegrandStatement : Prop :=
  ∀ {w v vTest vTestTime lapv R : ℝ},
    (-R * w) * (v * vTest) + w * ((-lapv + R * v) * vTest + v * vTestTime) =
      w * (v * vTestTime) - w * (lapv * vTest)

/-- The local spatial Green step followed by the time primitive yields the
distributional backward law, with its genuine endpoint terms. -/
def weakAdjointBoundaryStatement : Prop :=
  ∀ {μ : ℝ → Measure M} {s b : ℝ} {p : ℝ → ℝ}
    {testTime lapAdjoint : ℝ → M → ℝ} {energy : ℝ → ℝ}
    (_hsb : s ≤ b) (_hc : ContinuousOn p (Icc s b))
    (_hd : ∀ r ∈ Ioo s b, HasDerivAt p
      (∫ x, (testTime r x - lapAdjoint r x) ∂(μ r)) r)
    (_hT : ∀ r ∈ Ioo s b, Integrable (testTime r) (μ r))
    (_hL : ∀ r ∈ Ioo s b, Integrable (lapAdjoint r) (μ r))
    (_hG : ∀ r ∈ Ioo s b, -(∫ x, lapAdjoint r x ∂(μ r)) = energy r)
    (_hi : IntervalIntegrable (fun r => (∫ x, testTime r x ∂(μ r)) + energy r) volume s b),
    (∫ r in s..b, (∫ x, testTime r x ∂(μ r)) + energy r) = p b - p s

/-- Time reversal is a pullback along the original affine clock. -/
def reverseClockDerivativeStatement : Prop :=
  ∀ {v : ℝ → ℝ} {τ b d : ℝ}
    (_h : HasDerivAt v d (b - τ)),
    HasDerivAt (fun σ => v (b - σ)) (-d) τ

/-- The hypotheses describe a supplied moving physical product and its
actual derivative, including the reaction and the evolving measure.
They do not state constancy or an adjoint endpoint relation. -/
def IndependentHeatProductOn (μ : ℝ → Measure M) (s b : ℝ)
    (U W ΔU ΔW R : ℝ → M → ℝ) : Prop :=
  ContinuousOn (fun r => ∫ x, U r x * W r x ∂(μ r)) (Icc s b) ∧
  ∀ r ∈ Ioo s b,
    Integrable (fun x => ΔU r x * W r x) (μ r) ∧
    Integrable (fun x => U r x * ΔW r x) (μ r) ∧
    (∫ x, ΔU r x * W r x ∂(μ r)) = (∫ x, U r x * ΔW r x ∂(μ r)) ∧
    HasDerivAt (fun t => ∫ x, U t x * W t x ∂(μ t))
      (∫ x, (-R r x) * (U r x * W r x) +
        (ΔU r x * W r x + U r x * (-ΔW r x + R r x * W r x)) ∂(μ r)) r

/-- With the same upstream volume variation and Green on the actual
independent trajectories, both physical endpoint products agree. -/
def independentHeatPairEndpointsStatement : Prop :=
  ∀ {μ : ℝ → Measure M} {s b : ℝ}
    {U W ΔU ΔW R : ℝ → M → ℝ}
    (_hsb : s ≤ b) (_hPair : IndependentHeatProductOn μ s b U W ΔU ΔW R),
    (∫ x, U b x * W b x ∂(μ b)) = ∫ x, U s x * W s x ∂(μ s)

/-- Match a single independently constructed backward path to the actual
adjoint. U starts from every genuine source test, W starts from the same
specified terminal datum, each respects the physical clock, and no
adjoint equation or equality between output classes is assumed. -/
def identifyIndependentAdjointStatement : Prop :=
  ∀ {μ : ℝ → Measure M} {s b : ℝ}
    (P : Lp ℝ 2 (μ s) →L[ℝ] Lp ℝ 2 (μ b))
    (φ : Lp ℝ 2 (μ b)) (g : Lp ℝ 2 (μ s)) (_hsb : s ≤ b)
    (U ΔU : Lp ℝ 2 (μ s) → ℝ → M → ℝ) (W ΔW R : ℝ → M → ℝ)
    (_huₛ : ∀ f, U f s =ᵐ[μ s] ⇑f) (_huᵦ : ∀ f, U f b =ᵐ[μ b] ⇑(P f))
    (_hwₛ : W s =ᵐ[μ s] ⇑g) (_hwᵦ : W b =ᵐ[μ b] ⇑φ)
    (_hdata : ∀ f, IndependentHeatProductOn μ s b (U f) W (ΔU f) ΔW R),
    g = P.adjoint φ

/-- Comparison of two independently produced backward paths with the
same terminal data. Apply on the actual shortened slab to identify its
source slice. The result is only a.e. equality of that physical slice. -/
def independentAdjointUniquenessStatement : Prop :=
  ∀ {μ : ℝ → Measure M} {s b : ℝ}
    (P : Lp ℝ 2 (μ s) →L[ℝ] Lp ℝ 2 (μ b))
    (φ : Lp ℝ 2 (μ b)) (g₁ g₂ : Lp ℝ 2 (μ s)) (_hsb : s ≤ b)
    (U ΔU : Lp ℝ 2 (μ s) → ℝ → M → ℝ) (R : ℝ → M → ℝ)
    (_huₛ : ∀ f, U f s =ᵐ[μ s] ⇑f) (_huᵦ : ∀ f, U f b =ᵐ[μ b] ⇑(P f))
    {W₁ W₂ ΔW₁ ΔW₂ : ℝ → M → ℝ}
    (_h₁ₛ : W₁ s =ᵐ[μ s] ⇑g₁) (_h₂ₛ : W₂ s =ᵐ[μ s] ⇑g₂)
    (_h₁ᵦ : W₁ b =ᵐ[μ b] ⇑φ) (_h₂ᵦ : W₂ b =ᵐ[μ b] ⇑φ)
    (_h₁ : ∀ f, IndependentHeatProductOn μ s b (U f) W₁ (ΔU f) ΔW₁ R)
    (_h₂ : ∀ f, IndependentHeatProductOn μ s b (U f) W₂ (ΔU f) ΔW₂ R),
    W₁ s =ᵐ[μ s] W₂ s

/-- Raw cotangent evaluation uses only the actual field derivatives. A
moving metric is not used to identify the two fibers before pairing. -/
def rawDualTimeDerivativeStatement : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : ℝ → F →L[ℝ] ℝ} {V : ℝ → F} {β' : F →L[ℝ] ℝ} {V' : F} {t : ℝ}
    (_hβ : HasDerivAt β β' t) (_hV : HasDerivAt V V' t),
    HasDerivAt (fun r => β r (V r)) (β' (V t) + β t V') t

/-- The actual pointwise covector mass correction when the moving cometric
derivative has been supplied. Forward and backward covectors are paired
with the metric, so both the cometric and the volume variations occur. -/
def covectorMassCancellationStatement : Prop :=
  ∀ (forward adjoint pair Ric R : ℝ),
    forward + (-adjoint - 2 * Ric + R * pair) + (2 * Ric - R * pair) =
      forward - adjoint

/-- A raw covector/vector evaluation only needs the volume derivative.
There is no additional varying-cometric term in this pairing. -/
def rawDualMassCancellationStatement : Prop :=
  ∀ (forward adjoint pair R : ℝ),
    forward + (-adjoint + R * pair) - R * pair = forward - adjoint

end Pairing

section Metric

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual volume differentiation from the existing solution API. The chosen
reference supplies coordinates for integration, and disappears from the
physical density derivative. -/
def actualRicciDensityProductStatement : Prop :=
  ∀ {S : SolutionOn (I := I) (M := M) D}
    (_hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    {t : ℝ} (_ht : t ∈ D.regular) (x : M) {u v : ℝ → ℝ} {du dv : ℝ}
    (_hu : HasDerivAt u du t) (_hv : HasDerivAt v dv t),
    HasDerivAt (fun r => riemannianVolumeDensity q (S.base.metric r) x * (u r * v r))
      ((-S.scalar t x * riemannianVolumeDensity q (S.base.metric t) x) * (u t * v t) +
       riemannianVolumeDensity q (S.base.metric t) x * (du * v t + u t * dv)) t

/-- Same fields, same solution, and actual measures throughout. A local
domination proof for these fields is the only analytic integration input. -/
def actualRicciMovingIntegralStatement : Prop :=
  ∀ {S : SolutionOn (I := I) (M := M) D}
    (_hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    {t : ℝ} {J : Set ℝ} (_hJ : J ∈ 𝓝 t) (_hreg : J ⊆ D.regular)
    {u v ur vr : ℝ → M → ℝ} {B : M → ℝ},
    let μ := riemannianVolumeMeasure I M q
    let ρ := fun r x => riemannianVolumeDensity q (S.base.metric r) x
    let F := fun r x => u r x * v r x
    let G := fun r x => ur r x * v r x + u r x * vr r x - S.scalar r x * F r x
    (∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => ρ r x * F r x) μ) →
    Integrable (fun x => ρ t x * F t x) μ →
    AEStronglyMeasurable (fun x => ρ t x * G t x) μ →
    (∀ᵐ x ∂μ, ∀ r ∈ J, ‖ρ r x * G r x‖ ≤ B x) →
    Integrable B μ →
    (∀ᵐ x ∂μ, ∀ r ∈ J, HasDerivAt (u · x) (ur r x) r ∧
      HasDerivAt (v · x) (vr r x) r) →
    HasDerivAt
      (fun r => ∫ x, F r x ∂riemannianVolumeMeasure I M (S.base.metric r))
      (∫ x, G t x ∂riemannianVolumeMeasure I M (S.base.metric t)) t

/-- One fixed actual compact support suffices for the physical first
variation on a noncompact manifold. The Ricci solution supplies the chart
Gram regularity and the metric derivative. No global domination or
compact-space assumption occurs here. -/
def actualCompactRicciDerivativeStatement : Prop :=
  ∀ {S : SolutionOn (I := I) (M := M) D}
    (_hS : IsSolutionOn S) {J : Set ℝ} (_hJ : IsOpen J) (_hJreg : J ⊆ D.regular)
    {t : ℝ} (_ht : t ∈ J) {F : ℝ → M → ℝ}
    (_hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ (univ : Set M)))
    {K : Set M} (_hK : IsCompact K) (_h0 : ∀ r ∈ J, ∀ x ∉ K, F r x = 0),
    HasDerivAt (fun r => ∫ x, F r x ∂riemannianVolumeMeasure I M (S.base.metric r))
      (∫ x, deriv (fun r => F r x) t - S.scalar t x * F t x
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t

/-- The local test is the product of a single actual backward path and
an actual compactly supported time-space test. Apply the compact physical
variation to that product, then cancel exactly one scalar reaction. -/
def compactBackwardTestDerivativeStatement : Prop :=
  ∀ {S : SolutionOn (I := I) (M := M) D}
    (_hS : IsSolutionOn S) {J : Set ℝ} (_hJ : IsOpen J) (_hJreg : J ⊆ D.regular)
    {t : ℝ} (_ht : t ∈ J) {W η : ℝ → M → ℝ}
    (_hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => W p.1 p.2 * η p.1 p.2) (J ×ˢ (univ : Set M)))
    {K : Set M} (_hK : IsCompact K) (_hη0 : ∀ r ∈ J, ∀ x ∉ K, η r x = 0)
    (_hη : ∀ x, DifferentiableAt ℝ (η · x) t)
    (_hW : ∀ x, HasDerivAt (W · x)
      (-laplacianAt (flowG S) t (W t) x + S.scalar t x * W t x) t),
    HasDerivAt (fun r => ∫ x, W r x * η r x ∂riemannianVolumeMeasure I M (S.base.metric r))
      (∫ x, W t x * deriv (η · x) t - laplacianAt (flowG S) t (W t) x * η t x
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t

section CompactTest

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2

variable [I.Boundaryless]

/-- This lower geometry join starts with the actual completed H¹ slice and
the same scalar L² representative. Green applies with no smoothness
assumption on the solution slice. -/
def compactTestPhysicalEnergyStatement : Prop :=
  ∀ (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ))
    (U : TensorH1Compl g 0 0) (u : M → ℝ)
    (_hu : (scalarH1ToL2 g U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] u),
    let η := smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g φ φ.contMDiff hc⟩ : SmoothCcTensorH1 g 0 0)
    scalarMinimalEnergy g η U = -(∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g)

end CompactTest

/-- The actual moving-volume product rule supplies the unsimplified
derivative used by IndependentHeatProductOn. Domination here concerns
the independent constructed fields on a real neighborhood. Spatial
Green and endpoint traces are separate conditions in that definition. -/
def independentPhysicalDerivativeStatement : Prop :=
  ∀ {S : SolutionOn (I := I) (M := M) D}
    (_hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    {t : ℝ} {J : Set ℝ} (_hJ : J ∈ 𝓝 t) (_hreg : J ⊆ D.regular)
    {U W ΔU ΔW : ℝ → M → ℝ} {B : M → ℝ},
    let μ := riemannianVolumeMeasure I M q
    let ρ := fun r x => riemannianVolumeDensity q (S.base.metric r) x
    let Q := fun r x => U r x * W r x
    let F := fun r x => ΔU r x * W r x - U r x * ΔW r x
    (∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => ρ r x * Q r x) μ) →
    Integrable (fun x => ρ t x * Q t x) μ →
    AEStronglyMeasurable (fun x => ρ t x * F t x) μ →
    (∀ᵐ x ∂μ, ∀ r ∈ J, ‖ρ r x * F r x‖ ≤ B x) → Integrable B μ →
    (∀ᵐ x ∂μ, ∀ r ∈ J,
      HasDerivAt (U · x) (ΔU r x) r ∧
        HasDerivAt (W · x) (-ΔW r x + S.scalar r x * W r x) r) →
    HasDerivAt (fun r => ∫ x, Q r x ∂riemannianVolumeMeasure I M (S.base.metric r))
      (∫ x, F t x ∂riemannianVolumeMeasure I M (S.base.metric t)) t

/-- Spatial and interior spacetime regularity of one actual vector path
on the original tangent bundle. A separate construction must produce
this predicate; totalized covariant derivatives do not imply it. -/
def ActualInteriorVectorSmoothness (s c : ℝ) (V : ℝ → (x : M) → TangentSpace I x) :
    Prop :=
  (∀ r ∈ Ico s c,
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V r x⟩ : TangentBundle I M))) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle I M))
    (Ioo s c ×ˢ (univ : Set M))

/-- Explicit output interface for a single reconstructed vector path over
its actual later-pole weight. It records smoothness, both terminal limits
and the genuine terminal data separately. This makes no claim that such
a path exists on an arbitrary solution or for an arbitrary k. -/
def WeightedVectorTraceOutputs (S : SolutionOn (I := I) (M := M) D)
    (s c : ℝ) (k : ℝ → M → ℝ) (terminal : (x : M) → TangentSpace I x)
    (V : ℝ → (x : M) → TangentSpace I x) : Prop :=
  let ν : ℝ → Measure M := fun r => (riemannianVolumeMeasure I M (S.base.metric r)).withDensity
    (fun x => ENNReal.ofReal (k r x))
  ActualInteriorVectorSmoothness (I := I) s c V ∧
  (V c =ᵐ[ν c] terminal) ∧
  Integrable (fun x => (S.base.metric c).inner x (terminal x) (terminal x)) (ν c) ∧
  (∀ r ∈ Ico s c, Integrable
    (fun x => (S.base.metric r).inner x (V r x) (V r x)) (ν r)) ∧
  (∀ β : (x : M) → TangentSpace I x →L[ℝ] ℝ,
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, β x⟩ : TotalSpace (E →L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] ℝ))) →
    (∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, β x = 0) →
    Integrable (fun x => β x (terminal x)) (ν c) ∧
    (∀ r ∈ Ico s c, Integrable (fun x => β x (V r x)) (ν r)) ∧
    Tendsto (fun r => ∫ x, β x (V r x) ∂(ν r))
      (𝓝[<] c ⊓ 𝓟 (Ici s)) (𝓝 (∫ x, β x (terminal x) ∂(ν c)))) ∧
  Tendsto (fun r => ∫ x, (S.base.metric r).inner x (V r x) (V r x) ∂(ν r))
    (𝓝[<] c ⊓ 𝓟 (Ici s))
    (𝓝 (∫ x, (S.base.metric c).inner x (terminal x) (terminal x) ∂(ν c)))

end Metric
end Yuan.AdjointLower.Original
