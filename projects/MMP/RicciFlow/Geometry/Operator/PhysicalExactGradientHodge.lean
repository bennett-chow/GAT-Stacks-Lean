/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeRealization
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2
import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.HeatFlow
import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
import Mathlib.Analysis.Normed.Operator.Extend
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Analysis.Calculus.FiniteDimension
import DifferentialGeometry.Analysis.Heat.Semigroup.Solution.Duhamel

/-! # Physical exact-gradient Hodge graph and evolution

The original smooth identities, minimal physical graph, compact scalar heat,
and conditional moving comparisons use the same differential and fibers.
-/

noncomputable section

section OriginalStatement

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar Laplacian as a smooth function with the div-grad sign. -/
def laplacianFunction (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨ΔG g f, Δ_g_contMDiff g f⟩

/-- The physical first- and second-derivative integrals of a smooth scalar. -/
def ScalarDerivativeIntegrals (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g) ∧
  Integrable (chartHessFrobeniusSq g (f : M → ℝ)) (riemannianVolumeMeasure I M g)

/-- The gradient bound is on the actual inverse-metric square. -/
def BoundedGradient (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, normGradSqFun g f x ≤ C ^ 2

/-- The Laplacian's differentiated square is integrable in the original volume. -/
def LaplacianDifferentialL2 (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  Integrable (normGradSqFun g (laplacianFunction g f)) (riemannianVolumeMeasure I M g)

/-- Local identities, the physical joint graph density, and compact Green pairing. -/
def OriginalContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ f : C^∞⟮I, M; ℝ⟯,
    DifferentialForm.exteriorDerivative (dFunction f) = 0 ∧
    (∀ x, deltaOne g (dFunction f) x = -ΔG g f x) ∧
    (∀ x, hodgeHeat g (dFunction f) x = asCovector (dFunction (laplacianFunction g f)) x) ∧
    (∀ x, formGraphSq g (dFunction f) x = normGradSqFun g f x + (ΔG g f x) ^ 2) ∧
    (ScalarDerivativeIntegrals g f →
      Integrable (formGraphSq g (dFunction f)) (riemannianVolumeMeasure I M g)) ∧
    ∀ β : compactForms (I := I) (M := M) 1,
      coreEnergy g (dFunction f) β.val =
        ∫ x, covectorPair g x (-(asCovector (dFunction (laplacianFunction g f)) x))
          (asCovector β.val x) ∂(riemannianVolumeMeasure I M g)

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end OriginalStatement

section GraphStatement

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

/-- Exact physical pairing against the dense compact one-form core. -/
def IsCovectorClass (B : CoreMaps g) (x : CovectorL2 g)
    (α : DifferentialForm I M 1) : Prop :=
  ∀ β : compactForms (I := I) (M := M) 1,
    ⟪x, oneL2 B β⟫_ℝ =
      ∫ y, covectorPair g y (asCovector α y) (asCovector β.val y)
        ∂(riemannianVolumeMeasure I M g)

/-- Membership and tested output of the realized operator with its actual sign. -/
def ExactOperatorValue (B : CoreMaps g) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (u : graphDomain B) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ h : CovectorL2 g, IsCovectorClass B h (dFunction (laplacianFunction g f)) ∧
    (realize B u, -h) ∈ A.graph ∧
    ∀ d : A.domain, d.val = realize B u → A d = -h

/-- The exact smooth scalar's literal original cutoff witnesses and native graph. -/
def SameCutoffExactGradient {a b : ℝ} (G : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (B : ∀ t, CoreMaps (G t))
    (A : ∀ t, CovectorL2 (G t) →ₗ.[ℝ] CovectorL2 (G t)) : Prop :=
  UniformSublevelCutoffBounds G L → ∀ t (f : C^∞⟮I, M; ℝ⟯),
    ScalarDerivativeIntegrals (G t) f → BoundedGradient (G t) f →
    ∃ (u : graphDomain (B t)) (α : ℕ → compactForms (I := I) (M := M) 1),
      (∀ n, (α n).val = multiply (sublevelCutoff L ((n : ℝ) + 1)) (dFunction f)) ∧
      Tendsto (fun n => coreInclusion (B t) (α n)) atTop (𝓝 u) ∧
      Represents (B t) u (dFunction f) ∧ (derivatives (B t) u).fst = 0 ∧
      (∀ n, ‖coreInclusion (B t) (α n) - u‖ ^ 2 =
        ∫ y, formGraphSq (G t) ((α n).val - dFunction f) y
          ∂(riemannianVolumeMeasure I M (G t))) ∧
      (LaplacianDifferentialL2 (G t) f → ExactOperatorValue (B t) (A t) u f)

/-- Compact exact data directly use the same physical form and realized operator. -/
def CompactExactGradient (B : CoreMaps g) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) : Prop :=
  ∀ f : C^∞⟮I, M; ℝ⟯, HasCompactSupport (f : M → ℝ) →
    ∃ (α γ : compactForms (I := I) (M := M) 1),
      α.val = dFunction f ∧ γ.val = dFunction (laplacianFunction g f) ∧
      Represents B (coreInclusion B α) (dFunction f) ∧
      (derivatives B (coreInclusion B α)).fst = 0 ∧
      (oneL2 B α, -oneL2 B γ) ∈ A.graph

/-- The lower form and every output use one family of dictionaries and operators. -/
def NativeContract {a b : ℝ} (G : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ (B : ∀ t, CoreMaps (G t)) (W : ∀ t, Realization.FormResolvents (B t))
    (A : ∀ t, CovectorL2 (G t) →ₗ.[ℝ] CovectorL2 (G t))
    (S : ∀ t, DifferentialGeometry.Analysis.Parabolic.QuasiLinear.BoundedC0Semigroup
      (CovectorL2 (G t))) (U : ∀ t, ℝ → CovectorL2 (G t) →L[ℝ] graphDomain (B t)),
    (∀ t, CoreMapIdentities (B t) ∧ ClosedFormContract (B t) ∧ NativeGreen (B t) ∧
      Realization.OperatorContract (B t) (W t) (A t) ∧
      Realization.ResolventContract (B t) (W t) (A t) ∧
      Realization.HeatContract (B t) (W t) (A t) (S t) (U t) ∧
      Realization.PhysicalCalculus (B t) (W t) (S t) (U t) ∧
      CompactExactGradient (B t) (A t)) ∧
    SameCutoffExactGradient G L B A

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end GraphStatement

section EvolutionStatement

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

section General

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The existing physical scalar L² carrier, using its actual measure. -/
abbrev ScalarL2 (g : SmoothRiemannianMetric I M) := Lp ℝ 2 (riemannianVolumeMeasure I M g)

variable {g : SmoothRiemannianMetric I M}

/-- Compatibility on the positive half-line for a supplied global smooth scalar orbit.
The scalar orbit, physical trace, and mixed derivative are hypotheses. -/
def FixedExactOrbitData (B : CoreMaps g) (f : C^∞⟮I, M; ℝ⟯)
    (v : ℝ → C^∞⟮I, M; ℝ⟯) (q : ℝ → graphDomain B) (k : ℝ → CovectorL2 g) : Prop :=
  v 0 = f ∧
  (∀ t, 0 ≤ t → Represents B (q t) (dFunction (v t))) ∧
  ContinuousOn (fun t => q t) (Ici 0) ∧
  (∀ t, 0 < t → LaplacianDifferentialL2 g (v t)) ∧
  (∀ t, 0 < t → IsCovectorClass B (k t) (dFunction (laplacianFunction g (v t)))) ∧
  ∀ t, 0 < t → HasDerivAt (fun r => realize B (q r)) (k t) t

/-- Identification for the fixed realization once the scalar orbit supplies its physical jets. -/
def FixedExactOrbitResult (B : CoreMaps g) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (q : ℝ → graphDomain B) : Prop :=
  (∀ t, 0 ≤ t → S t (realize B (q 0)) = realize B (q t)) ∧
  (∀ t, 0 < t → U t (realize B (q 0)) = q t) ∧
  Tendsto (fun t => U t (realize B (q 0))) (𝓝[Ioi 0] 0) (𝓝 (q 0))

/-- Scalar form data come with the canonical degree-one completion derivative.
The general moving construction must produce this extension of the compact derivative. -/
structure ScalarFormDifferential (B : CoreMaps g) where
  /-- The scalar form-domain carrier. -/
  ScalarForm : Type (max uE uH uM)
  /-- The form norm and underlying additive group. -/
  [addNorm : NormedAddCommGroup ScalarForm]
  /-- The real normed scalar action. -/
  [moduleNorm : NormedSpace ℝ ScalarForm]
  /-- Realization in the actual scalar L² space. -/
  embed : ScalarForm →L[ℝ] ScalarL2 g
  /-- The physical covector derivative on the scalar form domain. -/
  d : ScalarForm →L[ℝ] CovectorL2 g
  /-- The inclusion of original compact smooth scalar functions. -/
  compactLift : compactScalars (I := I) (M := M) →ₗ[ℝ] ScalarForm
  /-- Compact smooth scalars are dense in the form norm. -/
  denseCompact : DenseRange compactLift
  /-- The scalar L² realization determines the form element. -/
  embed_injective : Function.Injective embed
  /-- The compact form lift realizes the original scalar quotient class. -/
  compact_scalar : ∀ f,
    embed (compactLift f) =
      (SmoothCcTensor.memLp_scalar0 g (B.scalar f) 2).toLp
        (TensorRSField.scalar0 (B.scalar f).toSection)
  /-- The compact smooth differential is represented by the same covector core map. -/
  compact_d : ∀ f (α : compactForms (I := I) (M := M) 1),
    α.val = dFunction f.val → d (compactLift f) = oneL2 B α

attribute [local instance] ScalarFormDifferential.addNorm ScalarFormDifferential.moduleNorm

/-- Local smooth trace of sections on the fixed bundle, including every spatial derivative.
The chart coefficients are obtained by evaluating on the coordinate tangent basis. -/
def LocalSmoothCovectorTrace (s : ℝ) (α : ℝ → DifferentialForm I M 1)
    (α₀ : DifferentialForm I M 1) : Prop :=
  ∀ (p : M) (i : Fin (Module.finrank ℝ E)) (k : ℕ)
      (K : Set E), IsCompact K → K ⊆ (extChartAt I p).target →
    let coefficient := fun (η : DifferentialForm I M 1) (y : E) =>
      asCovector η ((extChartAt I p).symm y)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y (chartModelBasis E i))
    TendstoUniformlyOn
      (fun t y => iteratedFDeriv ℝ k (coefficient (α t)) y)
      (fun y => iteratedFDeriv ℝ k (coefficient α₀) y)
      (𝓝[Ioi s] s) K

/-- A fixed time interval with compatible scalar heat, physical H¹ actions and source traces.
This is the explicit still-needed global producer interface for the evolving scalar problem. -/
structure MovingScalarHeatSupply (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (B : ∀ t, CoreMaps (G.metric t)) (F : ∀ t, ScalarFormDifferential (B t)) where
  /-- Scalar heat between the actual physical L² spaces at source and target. -/
  heat : ∀ s t, ScalarL2 (G.metric s) →L[ℝ] ScalarL2 (G.metric t)
  /-- The action of scalar heat on the original form domains. -/
  onForm : ∀ s t, (F s).ScalarForm →L[ℝ] (F t).ScalarForm
  /-- Both operators have the same scalar realization. -/
  acts_on_same_scalar : ∀ s t, s ≤ t → s ∈ D.carrier → t ∈ D.carrier →
    (F t).embed.comp (onForm s t) = (heat s t).comp (F s).embed
  /-- The diagonal scalar action is the identity. -/
  identity : ∀ s ∈ D.carrier, heat s s = ContinuousLinearMap.id ℝ _
  /-- The scalar actions compose over successive time intervals. -/
  evolution : ∀ s r t, s ≤ r → r ≤ t → s ∈ D.carrier → t ∈ D.carrier →
    heat s t = (heat r t).comp (heat s r)
  /-- Original smooth scalar representatives for the form action. -/
  smoothOrbit : ∀ s, s ∈ D.carrier → (F s).ScalarForm →
    ℝ → C^∞⟮I, M; ℝ⟯
  /-- At positive time the representative has the prescribed scalar L² class. -/
  scalarClass : ∀ (s : ℝ) (hs : s ∈ D.carrier) (f : (F s).ScalarForm)
    (t : ℝ), s < t → t ∈ D.carrier →
    ∃ h : MemLp (smoothOrbit s hs f t : M → ℝ) 2
      (riemannianVolumeMeasure I M (G.metric t)),
      h.toLp _ = heat s t ((F s).embed f)
  /-- At positive time its physical differential is the derivative of the form action. -/
  gradientClass : ∀ (s : ℝ) (hs : s ∈ D.carrier) (f : (F s).ScalarForm)
    (t : ℝ), s < t → t ∈ D.carrier →
    IsCovectorClass (B t) ((F t).d (onForm s t f)) (dFunction (smoothOrbit s hs f t))

/-- The exact moved scalar orbit has a smooth initial lift and satisfies the scalar equation
on the proper interior, with the original bounded-gradient uniqueness class. -/
def BoundedSmoothScalarOrbit
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (s b : ℝ) (hsb : s ≤ b) (f : C^∞⟮I, M; ℝ⟯)
    (v : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  v s = f ∧
  IsHeatOn (RealTimeInterval.closed s b hsb) G (fun t x => v t x) ∧
  (∀ C : ℝ, 0 ≤ C → (∀ x, normGradSqFun (G.metric s) f x ≤ C ^ 2) →
    ∀ t ∈ Icc s b, ∀ x, normGradSqFun (G.metric t) (v t) x ≤ C ^ 2) ∧
  LocalSmoothCovectorTrace s (fun t => dFunction (v t)) (dFunction f)

/-- Differentiating the scalar equation on the fixed smooth bundle.
This field is the mixed-derivative step to be obtained from local chart smoothness. -/
def SpatialTimeCommutation (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (s b : ℝ) (v : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ t ∈ Ioo s b, ∀ x,
    HasDerivAt (fun r => asCovector (dFunction (v r)) x)
      (asCovector (dFunction (laplacianFunction (G.metric t) (v t))) x) t

/-- The future global moving one-form producer has its own bounded uniqueness
class and physical L² evolution. Slice operators do not define this evolution. -/
structure MovingOneFormHeatSupply (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (B : ∀ t, CoreMaps (G.metric t)) where
  /-- The one-form heat map between the two physical covector L² spaces. -/
  heat : ∀ s t, CovectorL2 (G.metric s) →L[ℝ] CovectorL2 (G.metric t)
  /-- The diagonal one-form action is the identity. -/
  identity : ∀ s ∈ D.carrier, heat s s = ContinuousLinearMap.id ℝ _
  /-- Successive one-form maps satisfy the two-parameter evolution law. -/
  evolution : ∀ s r t, s ≤ r → r ≤ t → s ∈ D.carrier → t ∈ D.carrier →
    heat s t = (heat r t).comp (heat s r)
  /-- The smooth one-form orbit of bounded original data. -/
  boundedOrbit : ℝ → DifferentialForm I M 1 → ℝ → DifferentialForm I M 1
  /-- The bounded smooth orbit represents the physical heat output. -/
  physical_class : ∀ s t, s < t → s ∈ D.carrier → t ∈ D.carrier →
    ∀ α x, IsCovectorClass (B s) x α →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ y, normSq (G.metric s) α y ≤ C ^ 2) →
    IsCovectorClass (B t) (heat s t x) (boundedOrbit s α t)
  /-- Its equation, local initial trace and uniform physical bound. -/
  solves_bounded : ∀ s b, s < b → Icc s b ⊆ D.carrier →
    ∀ α : DifferentialForm I M 1,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, normSq (G.metric s) α y ≤ C ^ 2) →
      boundedOrbit s α s = α ∧
      (∀ t ∈ Ioo s b, SolvesCovectorHeatAt G.metric (boundedOrbit s α) t) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s b, ∀ y,
        normSq (G.metric t) (boundedOrbit s α t) y ≤ C ^ 2) ∧
      LocalSmoothCovectorTrace s (boundedOrbit s α) α
  /-- Bounded original solutions with the same local trace agree on proper times. -/
  bounded_unique : ∀ s b, s < b → Icc s b ⊆ D.carrier →
    ∀ α (u : ℝ → DifferentialForm I M 1),
      u s = α →
      (∀ t ∈ Ioo s b, SolvesCovectorHeatAt G.metric u t) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s b, ∀ x, normSq (G.metric t) (u t) x ≤ C ^ 2) →
      LocalSmoothCovectorTrace s u α →
      EqOn u (boundedOrbit s α) (Ioo s b)

/-- Original smooth bounded differential and its actual scalar-form lift. -/
structure BoundedExactInitial (B : CoreMaps g) (F : ScalarFormDifferential B) where
  /-- The original smooth initial scalar. -/
  f : C^∞⟮I, M; ℝ⟯
  /-- Its element of the actual scalar form domain. -/
  lift : F.ScalarForm
  /-- The scalar is square-integrable in the original metric volume. -/
  scalar_mem : MemLp (f : M → ℝ) 2 (riemannianVolumeMeasure I M g)
  /-- The lift realizes the original scalar quotient class. -/
  scalar_class : F.embed lift = scalar_mem.toLp _
  /-- The completed derivative represents the original smooth differential. -/
  derivative_class : IsCovectorClass B (F.d lift) (dFunction f)
  /-- The original gradient is uniformly bounded in the physical metric. -/
  gradient_bound : BoundedGradient g f

/-- Regularity of the actual moving scalar orbit for bounded smooth exact initial data. -/
def MovingBoundedExactOrbitRegularity {D : RealTimeInterval}
    {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {B : ∀ t, CoreMaps (G.metric t)} {F : ∀ t, ScalarFormDifferential (B t)}
    (P : MovingScalarHeatSupply D G B F) : Prop :=
  ∀ s b (hsb : s < b) (hs : s ∈ D.carrier), Icc s b ⊆ D.carrier →
    ∀ f : BoundedExactInitial (B s) (F s),
      let v := P.smoothOrbit s hs f.lift
      BoundedSmoothScalarOrbit G s b hsb.le f.f v ∧ SpatialTimeCommutation G s b v

/-- Compact initial data for the actual global scalar orbit. The derivative law is
at proper interior times. The first-boundary trace is local on the fixed smooth bundle. -/
def MovingCompactOrbitRegularity {D : RealTimeInterval}
    {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {B : ∀ t, CoreMaps (G.metric t)} {F : ∀ t, ScalarFormDifferential (B t)}
    (P : MovingScalarHeatSupply D G B F) : Prop :=
  ∀ s b (hsb : s < b) (hs : s ∈ D.carrier), Icc s b ⊆ D.carrier →
    ∀ f : compactScalars (I := I) (M := M),
      let v := P.smoothOrbit s hs ((F s).compactLift f)
      BoundedGradient (G.metric s) f.val ∧
      BoundedSmoothScalarOrbit G s b hsb.le f.val v ∧ SpatialTimeCommutation G s b v

/-- The missing global producer on the exact Ricci family. Downstream arguments
consume both actual evolutions and their agreement with their smooth representatives. -/
def MovingExactSupplies (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (B : ∀ t, CoreMaps (G.metric t)) (F : ∀ t, ScalarFormDifferential (B t)) : Prop :=
  ∃ P : MovingScalarHeatSupply D G B F,
    Nonempty (MovingOneFormHeatSupply D G B) ∧
      MovingBoundedExactOrbitRegularity P ∧ MovingCompactOrbitRegularity P

/-- Smooth Ricci slab data for the still-missing global moving construction. -/
def MovingRicciSlabData {a b : ℝ} (hab : a ≤ b)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  MetricFamilySmoothOn (RealTimeInterval.closed a b hab) G.metric ∧
  (∀ t ∈ Icc a b, G.connection t = LeviCivita (G.metric t)) ∧
  (∀ t ∈ Ioo a b, ActualRicciVariation G.metric t) ∧
  UniformSublevelCutoffBounds (fun t : Icc a b => G.metric t) L

/-- Full form-domain intertwining at the initial time and in each proper time window.
A terminal extension, if needed, uses a separate continuity theorem in a common realization. -/
def MovingExactIdentification {D : RealTimeInterval}
    {G : MetricConnectionFamily (I := I) (M := M) ℝ} {B : ∀ t, CoreMaps (G.metric t)}
    {F : ∀ t, ScalarFormDifferential (B t)}
    (P : MovingScalarHeatSupply D G B F) (Q : MovingOneFormHeatSupply D G B) : Prop :=
  (∀ s ∈ D.carrier, (Q.heat s s).comp (F s).d = (F s).d.comp (P.onForm s s)) ∧
  ∀ s b t, t ∈ Ioo s b → s ∈ D.carrier → Icc s b ⊆ D.carrier →
    (Q.heat s t).comp (F s).d = (F t).d.comp (P.onForm s t)

end General

section Compact

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [NeZero (Module.finrank ℝ E)] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

/-- The pinned smooth initial scalar heat slice, extended by its initial function
to negative times outside the asserted evolution. -/
noncomputable def compactScalarOrbit (f : DifferentialGeometry.Analysis.Laplacian.SmoothScalar g)
    (t : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  if ht : 0 ≤ t then
    (HeatEquation.scalarHeatFlowSmoothInitialSlice (I := I) (M := M) g f
      (T := t + 1) ⟨ht, by linarith⟩).toContMDiffMap
  else f.toContMDiffMap

/-- The still-needed compact time and graph regularity for the actual pinned scalar orbit.
It supplies the native H¹ trace and strong derivative of its covector realization. -/
def CompactScalarOrbitSupply (B : CoreMaps g) : Prop :=
  ∀ f : DifferentialGeometry.Analysis.Laplacian.SmoothScalar g,
    ∃ (q : ℝ → graphDomain B) (k : ℝ → CovectorL2 g)
      (z : ℝ → TensorH1Compl g 0 0),
      (∀ (t : ℝ), 0 ≤ t → scalarH1ToL2 (I := I) (M := M) g (z t) =
        HeatEquation.heatSemigroup (I := I) (M := M) g t
          (Laplacian.smoothToLp (I := I) (M := M) g f)) ∧
      (∀ t, 0 ≤ t →
        tensorCovGradL2Compl g 0 0 (z t) = realize B (q t)) ∧
      FixedExactOrbitData B f.toContMDiffMap (compactScalarOrbit f) q k

/-- The compact evolution comparison on the same operators and physical H¹ derivative. -/
def CompactScalarHeatExact (B : CoreMaps g) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B) : Prop :=
  ∀ f : DifferentialGeometry.Analysis.Laplacian.SmoothScalar g,
    ∃ (q : ℝ → graphDomain B) (k : ℝ → CovectorL2 g)
      (z : ℝ → TensorH1Compl g 0 0),
      (∀ (t : ℝ), 0 ≤ t → scalarH1ToL2 (I := I) (M := M) g (z t) =
        HeatEquation.heatSemigroup (I := I) (M := M) g t
          (Laplacian.smoothToLp (I := I) (M := M) g f)) ∧
      (∀ t, 0 ≤ t →
        tensorCovGradL2Compl g 0 0 (z t) = realize B (q t)) ∧
      FixedExactOrbitData B f.toContMDiffMap (compactScalarOrbit f) q k ∧
      FixedExactOrbitResult B S U q

end Compact

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end EvolutionStatement

section AnalyticStatement

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

section Compact

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- The actual compact scalar orbit produces the strong graph and covector time jets
for every physical minimal form dictionary. -/
def CompactScalarOrbitProducer (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ B : CoreMaps g, CoreMapIdentities B → ClosedFormContract B → CompactScalarOrbitSupply B

/-- The checked compact comparison conclusion, with the graph and heat from the
same realization and no scalar orbit supply premise. -/
def CompactScalarHeatIdentification (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (B : CoreMaps g), CoreMapIdentities B → ClosedFormContract B →
    ∀ (W : Realization.FormResolvents B)
      (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
      (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B),
      Realization.OperatorContract B W A → Realization.HeatContract B W A S U →
      CompactScalarHeatExact B S U

end Compact

/-- The compact specialization with its own inner-product model and original manifold. -/
def WholeCompactExactGradientStatement : Prop :=
  ∀ {V : Type uE} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Type uH} [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
    {N : Type uM} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N] [J.Boundaryless] [BoundarylessManifold J N]
    [NeZero (Module.finrank ℝ V)] [CompactSpace N] (g : SmoothRiemannianMetric J N),
    CompactScalarOrbitProducer g ∧ CompactScalarHeatIdentification g

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

/-- On the proper interior, the genuine scalar heat equation with the actual Levi–Civita
connection produces the cotangent-valued time derivative. -/
def SpatialTimeCommutationProducer
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) : Prop :=
  ∀ (s b : ℝ) (hsb : s ≤ b) (v : ℝ → C^∞⟮I, M; ℝ⟯),
    IsHeatOn (RealTimeInterval.closed s b hsb) G (fun t x => v t x) →
    (∀ t ∈ Ioo s b, G.connection t = LeviCivita (G.metric t)) →
    SpatialTimeCommutation G s b v

attribute [local instance] ScalarFormDifferential.addNorm ScalarFormDifferential.moduleNorm

/-- Both moving comparison results for the paired supplied maps on the actual time fibers. -/
def MovingComparisonContract (G : MetricConnectionFamily (I := I) (M := M) ℝ) : Prop :=
  ∀ (D : RealTimeInterval) (B : ∀ t, CoreMaps (G.metric t))
    (F : ∀ t, ScalarFormDifferential (B t)),
    (∀ t, CoreMapIdentities (B t)) →
    ∀ (P : MovingScalarHeatSupply D G B F) (Q : MovingOneFormHeatSupply D G B),
      (MovingBoundedExactOrbitRegularity P →
        ∀ (s b t : ℝ), t ∈ Ioo s b → s ∈ D.carrier → Icc s b ⊆ D.carrier →
          ∀ f : BoundedExactInitial (B s) (F s),
            Q.heat s t ((F s).d f.lift) = (F t).d (P.onForm s t f.lift)) ∧
      (MovingCompactOrbitRegularity P → MovingExactIdentification P Q)

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end AnalyticStatement

section OriginalAndGraphProof

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The exterior differential of a smooth scalar has zero exterior derivative. -/
theorem exteriorDerivative_dFunction (f : C^∞⟮I, M; ℝ⟯) :
    DifferentialForm.exteriorDerivative (dFunction f) = 0 :=
  DifferentialForm.exteriorDerivative_sq (DifferentialForm.ofFunctionMap f)

omit [SigmaCompactSpace M] in
/-- Hodge heat on an exact form equals the differential of the scalar Laplacian. -/
theorem hodgeHeat_dFunction (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    hodgeHeat g (dFunction f) x = asCovector (dFunction (laplacianFunction g f)) x := by
  rw [exactCompatibility g f x, asCovector_dFunction]
  rfl

omit [SigmaCompactSpace M] in
/-- The physical graph density of a smooth differential has the gradient and Laplacian squares. -/
theorem formGraphSq_dFunction (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    formGraphSq g (dFunction f) x = normGradSqFun g f x + (ΔG g f x) ^ 2 := by
  simp [formGraphSq, exteriorDerivative_dFunction, normSq_dFunction, deltaOne_dFunction,
    twoFormPair]

omit [BoundarylessManifold I M] in
/-- A square-integrable covariant Hessian gives a square-integrable scalar Laplacian. -/
theorem laplacian_sq_integrable (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (h : ScalarDerivativeIntegrals g f) :
    Integrable (fun x => (ΔG g f x) ^ 2) (riemannianVolumeMeasure I M g) := by
  apply (h.2.const_mul (Module.finrank ℝ E : ℝ)).mono'
    ((Δ_g_contMDiff g f).continuous.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖(ΔG g f x) ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g f.contMDiff x

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem tsupport_raiseForm_compact (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) :
    HasCompactSupport (raiseForm g β.val) := by
  apply HasCompactSupport.of_support_subset_isCompact β.property
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change metricSharp g x (asCovector β.val x).toLinearMap = 0
  have hc : asCovector β.val x = 0 := by
    ext v
    simp [asCovector_apply, hz]
  rw [hc]
  simp [metricSharp_def]

/-- The energy of an exact form pairs with the negative Laplacian differential. -/
theorem exactGreen (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (β : compactForms (I := I) (M := M) 1) :
    coreEnergy g (dFunction f) β.val =
      ∫ x, covectorPair g x (-(asCovector (dFunction (laplacianFunction g f)) x))
        (asCovector β.val x) ∂(riemannianVolumeMeasure I M g) := by
  let q := laplacianFunction g f
  let X := raiseForm g β.val
  have hi := integral_tangentSectionAction_eq_neg_integral_smul_divergence
    g q.contMDiff X (tsupport_raiseForm_compact g β)
  have hact (x : M) : tangentSectionAction (I := I) X q x =
      covectorPair g x (asCovector (dFunction q) x) (asCovector β.val x) := by
    rw [covectorPair, asCovector_dFunction]
    rfl
  have hdiv (x : M) : divergenceG g X x = -deltaOne g β.val x := by
    rw [deltaOne_eq_neg_divergence, neg_neg]
  simp_rw [hact, hdiv, mul_neg, integral_neg, neg_neg] at hi
  have henergy (x : M) : derivativePair g (dFunction f) β.val x =
      deltaOne g (dFunction f) x * deltaOne g β.val x := by
    simp [derivativePair, exteriorDerivative_dFunction, twoFormPair]
  unfold coreEnergy
  simp_rw [henergy, deltaOne_dFunction, neg_mul, integral_neg]
  have hneg (x : M) :
      covectorPair g x (-(asCovector (dFunction q) x)) (asCovector β.val x) =
        -covectorPair g x (asCovector (dFunction q) x) (asCovector β.val x) := by
    simp [covectorPair]
  change -(∫ x, q x * deltaOne g β.val x ∂(riemannianVolumeMeasure I M g)) =
    ∫ x, covectorPair g x (-(asCovector (dFunction q) x)) (asCovector β.val x)
      ∂(riemannianVolumeMeasure I M g)
  simp_rw [hneg, integral_neg]
  exact congrArg Neg.neg hi.symm

/-- The original pointwise, integrability, and Green assertions for smooth exact forms. -/
theorem originalExactGradient (g : SmoothRiemannianMetric I M) : OriginalContract g := by
  intro f
  refine ⟨exteriorDerivative_dFunction f, deltaOne_dFunction g f, hodgeHeat_dFunction g f,
    formGraphSq_dFunction g f, ?_, exactGreen g f⟩
  intro h
  rw [show formGraphSq g (dFunction f) = fun x => normGradSqFun g f x + (ΔG g f x) ^ 2
    from funext (formGraphSq_dFunction g f)]
  exact h.1.add (laplacian_sq_integrable g f h)

omit [I.Boundaryless] in
private theorem denseOneL2 (B : CoreMaps g) (hB : CoreMapIdentities B) :
    DenseRange (oneL2 B) :=
  SmoothCcTensor.denseRange_toL2.comp hB.2.2.2.2.2.1.surjective.denseRange
    SmoothCcTensor.toL2.continuous

omit [I.Boundaryless] in
/-- Pairing with all compact smooth one-forms determines the physical class. -/
theorem covectorClass_unique (B : CoreMaps g) (hB : CoreMapIdentities B)
    {α : DifferentialForm I M 1} {x y : CovectorL2 g}
    (hx : IsCovectorClass B x α) (hy : IsCovectorClass B y α) : x = y :=
  (denseOneL2 B hB).eq_of_inner_left (𝕜 := ℝ) fun β => (hx β).trans (hy β).symm

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem covectorRoot_memLp (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1)
    (h : Integrable (normSq g α) (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => Real.sqrt (normSq g α x)) 2 (riemannianVolumeMeasure I M g) := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (normSq g α x))
      (riemannianVolumeMeasure I M g) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have he : (fun x => Real.sqrt (normSq g α x) ^ (2 : ℕ)) = normSq g α :=
    funext fun x => Real.sq_sqrt (covectorPair_self_nonneg g x _)
  rw [he]
  exact h

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem covectorPair_abs_le (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    |covectorPair g x (asCovector α x) (asCovector β x)| ≤
      Real.sqrt (normSq g α x) * Real.sqrt (normSq g β x) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  simp only [sq_abs, mul_pow, normSq, Real.sq_sqrt (covectorPair_self_nonneg g x _)]
  simp_rw [covectorPair_eq_sum, ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem compactCovectorSquare_integrable (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) :
    Integrable (normSq g β.val) (riemannianVolumeMeasure I M g) := by
  have hc : Continuous (normSq g β.val) :=
    (cotangentCov_pairing_contMDiff (asCovector_contMDiff β.val)
      (raiseForm g β.val).contMDiff).continuous
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc
  apply HasCompactSupport.of_support_subset_isCompact β.property
  intro x hx
  apply subset_closure
  intro hz
  exact hx (by simp [normSq, covectorPair, asCovector_apply, hz])

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem pairing_integrable (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : compactForms (I := I) (M := M) 1) :
    Integrable (fun x => covectorPair g x (asCovector α x) (asCovector β.val x))
      (riemannianVolumeMeasure I M g) := by
  have hc : Continuous (fun x => covectorPair g x (asCovector α x) (asCovector β.val x)) :=
    (cotangentCov_pairing_contMDiff (asCovector_contMDiff α)
      (raiseForm g β.val).contMDiff).continuous
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc
  apply HasCompactSupport.of_support_subset_isCompact β.property
  intro x hx
  apply subset_closure
  intro hz
  have hc : asCovector β.val x = 0 := by
    ext v
    simp [asCovector_apply, hz]
  exact hx (by simp [hc, covectorPair, metricSharp_def])

private def covectorTestIntegral (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] ℝ where
  toFun β := ∫ x, covectorPair g x (asCovector α x) (asCovector β.val x)
    ∂(riemannianVolumeMeasure I M g)
  map_add' β γ := by
    have hp (x : M) : asCovector (β + γ).val x = asCovector β.val x + asCovector γ.val x := by
      ext v
      simp [asCovector_apply, DifferentialForm.add_apply]
    change (∫ x, covectorPair g x (asCovector α x) (asCovector (β + γ).val x)
      ∂(riemannianVolumeMeasure I M g)) = _
    simp_rw [hp, covectorPair_eq_sum, add_apply, mul_add, Finset.sum_add_distrib]
    simpa only [covectorPair_eq_sum] using integral_add (pairing_integrable g α β)
      (pairing_integrable g α γ)
  map_smul' c β := by
    have hp (x : M) : asCovector (c • β).val x = c • asCovector β.val x := by
      ext v
      simp [asCovector_apply, DifferentialForm.smul_apply]
    change (∫ x, covectorPair g x (asCovector α x) (asCovector (c • β).val x)
      ∂(riemannianVolumeMeasure I M g)) = _
    have he (x : M) : covectorPair g x (asCovector α x) (asCovector (c • β).val x) =
        c * covectorPair g x (asCovector α x) (asCovector β.val x) := by
      simp only [hp, covectorPair_eq_sum, smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [he, integral_const_mul]
    rfl

omit [I.Boundaryless] in
private theorem covectorTestIntegral_bound (B : CoreMaps g) (hB : CoreMapIdentities B)
    (α : DifferentialForm I M 1)
    (hα : Integrable (normSq g α) (riemannianVolumeMeasure I M g))
    (β : compactForms (I := I) (M := M) 1) :
    ‖covectorTestIntegral g α β‖ ≤
      Real.sqrt (∫ x, normSq g α x ∂(riemannianVolumeMeasure I M g)) * ‖oneL2 B β‖ := by
  let μ := riemannianVolumeMeasure I M g
  have hβ := compactCovectorSquare_integrable g β
  have hp := covectorRoot_memLp g α hα
  have hq := covectorRoot_memLp g β.val hβ
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two (Eventually.of_forall fun x => Real.sqrt_nonneg (normSq g α x))
    (Eventually.of_forall fun x => Real.sqrt_nonneg (normSq g β.val x))
    (by simpa using hp) (by simpa using hq)
  have sqr (γ : DifferentialForm I M 1) (x : M) :
      Real.sqrt (normSq g γ x) ^ (2 : ℝ) = normSq g γ x := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, normSq,
      Real.sq_sqrt (covectorPair_self_nonneg g x _)]
  simp_rw [sqr] at holder
  have hn : (∫ x, normSq g β.val x ∂μ) = ‖oneL2 B β‖ ^ 2 := by
    change (∫ x, covectorPair g x (asCovector β.val x) (asCovector β.val x)
      ∂(riemannianVolumeMeasure I M g)) = _
    rw [← hB.2.2.2.2.2.2.2.1 β β, real_inner_self_eq_norm_sq]
  rw [hn] at holder
  norm_num [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] at holder
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.integrable_mul hq)
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using (covectorPair_abs_le g α β.val x))).trans holder)

omit [I.Boundaryless] in
/-- A smooth covector of finite physical energy has a unique L² class. -/
theorem exists_covectorClass (B : CoreMaps g) (hB : CoreMapIdentities B)
    (α : DifferentialForm I M 1)
    (h : Integrable (normSq g α) (riemannianVolumeMeasure I M g)) :
    ∃! x : CovectorL2 g, IsCovectorClass B x α := by
  let F := (covectorTestIntegral g α).extendOfNorm (oneL2 B)
  let z := (InnerProductSpace.toDual ℝ (CovectorL2 g)).symm F
  have hz : IsCovectorClass B z α := by
    intro β
    change ⟪(InnerProductSpace.toDual ℝ (CovectorL2 g)).symm F, oneL2 B β⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq (denseOneL2 B hB)
      ⟨_, covectorTestIntegral_bound B hB α h⟩ β
  exact ⟨z, hz, fun y hy => covectorClass_unique B hB hy hz⟩

omit [I.Boundaryless] in
/-- A graph element representing a smooth differential has zero degree-two component. -/
theorem represented_dFunction_closed (B : CoreMaps g) (hc : ClosedFormContract B)
    {f : C^∞⟮I, M; ℝ⟯} {u : graphDomain B} (hu : Represents B u (dFunction f)) :
    (derivatives B u).fst = 0 := by
  let v := (derivatives B u).fst
  have htest : ∀ β, ⟪v, twoL2 B β⟫_ℝ = 0 := by
    intro β
    simpa [exteriorDerivative_dFunction, twoFormPair] using hu.2.1 β
  have hclosed : IsClosed {y | ⟪v, y⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hv : v ∈ {y | ⟪v, y⟫_ℝ = 0} :=
    closure_minimal (by rintro _ ⟨β, rfl⟩; exact htest β) hclosed (hc.2.2.2.2.1 u)
  exact inner_self_eq_zero.mp hv

/-- A represented differential with finite Laplacian energy lies in the physical operator graph. -/
theorem represented_exact_operator (B : CoreMaps g) (hB : CoreMapIdentities B)
    (hc : ClosedFormContract B) (W : Realization.FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) (ho : Realization.OperatorContract B W A)
    {f : C^∞⟮I, M; ℝ⟯} (u : graphDomain B) (hu : Represents B u (dFunction f))
    (hf : LaplacianDifferentialL2 g f) : ExactOperatorValue B A u f := by
  obtain ⟨h, hh, _⟩ := exists_covectorClass B hB (dFunction (laplacianFunction g f)) (by
    rw [funext (normSq_dFunction g (laplacianFunction g f))]
    exact hf)
  have hgraph : (realize B u, -h) ∈ A.graph := by
    apply (ho.2.2.2.2.2.2.2.1 _ _).2
    refine ⟨u, rfl, fun β => ?_⟩
    have hclosed := represented_dFunction_closed B hc hu
    change ⟪derivatives B u, derivatives B (coreInclusion B β)⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    change ⟪(derivatives B u).fst, (derivatives B (coreInclusion B β)).fst⟫_ℝ +
      ⟪(derivatives B u).snd, (derivatives B (coreInclusion B β)).snd⟫_ℝ = _
    rw [hclosed, inner_zero_left, zero_add]
    change ⟪(derivatives B u).snd, scalarL2 B (B.delta β)⟫_ℝ = _
    rw [hu.2.2 (B.delta β), inner_neg_left, hh β]
    simp_rw [hB.2.2.2.2.1]
    have hg := exactGreen g f β
    have henergy (x : M) : derivativePair g (dFunction f) β.val x =
        deltaOne g (dFunction f) x * deltaOne g β.val x := by
      simp [derivativePair, exteriorDerivative_dFunction, twoFormPair]
    have hneg (x : M) :
        covectorPair g x (-asCovector (dFunction (laplacianFunction g f)) x)
          (asCovector β.val x) =
        -covectorPair g x (asCovector (dFunction (laplacianFunction g f)) x)
          (asCovector β.val x) := by
      simp [covectorPair]
    unfold coreEnergy at hg
    simp_rw [henergy, hneg, integral_neg] at hg
    exact hg
  exact ⟨h, hh, hgraph, fun d hd => A.mem_graph_snd_inj (A.mem_graph d) hgraph hd⟩

/-- Apply the same physical sublevel cutoffs to a scalar differential and its graph data. -/
theorem sameCutoff_exact {a b : ℝ} (G : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (B : ∀ t, CoreMaps (G t))
    (W : ∀ t, Realization.FormResolvents (B t))
    (A : ∀ t, CovectorL2 (G t) →ₗ.[ℝ] CovectorL2 (G t))
    (hB : ∀ t, CoreMapIdentities (B t) ∧ ClosedFormContract (B t) ∧
      Realization.OperatorContract (B t) (W t) (A t))
    (hcut : SameCutoffInclusion G B L) : SameCutoffExactGradient G L B A := by
  intro h t f hf hbound
  obtain ⟨C, hC, hgrad⟩ := hbound
  obtain ⟨u, α, hα, ht, hu, hn⟩ := hcut h t (dFunction f) C hC
    (fun x => (normSq_dFunction (G t) f x).trans_le (hgrad x))
    ((originalExactGradient (G t) f).2.2.2.2.1 hf)
  exact ⟨u, α, hα, ht, hu, represented_dFunction_closed (B t) (hB t).2.1 hu, hn,
    fun hl => represented_exact_operator (B t) (hB t).1 (hB t).2.1 (W t) (A t)
      (hB t).2.2 u hu hl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- Taking the differential preserves compact support of smooth scalars. -/
theorem dFunction_compact (f : C^∞⟮I, M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    CompactForm 1 (dFunction f) := by
  apply hf.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have he : (f : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport (f : M → ℝ)).isOpen_compl.mem_nhds h] with y hy
    by_contra! hn
    exact hy (subset_tsupport _ hn)
  apply hx
  apply (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm.injective
  change asCovector (dFunction f) x = _
  rw [asCovector_dFunction]
  ext v
  simp [mvfderiv, he.mfderiv_eq]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Applying the scalar Laplacian preserves compact support of smooth scalars. -/
theorem laplacianFunction_compact (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    HasCompactSupport (laplacianFunction g f : M → ℝ) := by
  change HasCompactSupport (ΔG g f)
  rw [funext (Δ_g_def g f)]
  exact hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g f hf)

/-- Compact smooth differentials realize the signed operator graph in the same completion. -/
theorem compact_exact (B : CoreMaps g) (hc : ClosedFormContract B)
    (S : DifferentialGeometry.Analysis.Parabolic.QuasiLinear.BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (ho : Realization.OriginalContract B A S.toFun U) : CompactExactGradient B A := by
  intro f hf
  let α : compactForms (I := I) (M := M) 1 := ⟨dFunction f, dFunction_compact f hf⟩
  let γ : compactForms (I := I) (M := M) 1 :=
    ⟨dFunction (laplacianFunction g f),
      dFunction_compact _ (laplacianFunction_compact g f hf)⟩
  have hu := (hc.2.2.2.2.2.1 α).2
  obtain ⟨η, hη, hgraph, _⟩ := ho.2.1 α
  have he : η = -γ := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    ext v
    have hv : (fun _ : Fin 1 => v 0) = v := by
      funext i
      exact congrArg v (Subsingleton.elim (0 : Fin 1) i)
    have hx := congrArg (fun z : Covector (I := I) x => z (v 0)) (hη x)
    change asCovector η.val x (v 0) = -(hodgeHeat g (dFunction f) x) (v 0) at hx
    rw [hodgeHeat_dFunction g f] at hx
    rw [Submodule.coe_neg, DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
      neg_one_smul]
    simpa [γ, asCovector_apply, neg_apply, hv] using hx
  rw [he, map_neg] at hgraph
  exact ⟨α, γ, rfl, rfl, hu, represented_dFunction_closed B hc hu, hgraph⟩

/-- The native minimal form, operator, resolvents and heat realize the same-cutoff exact graph. -/
theorem nativeExactGradient {a b : ℝ} (G : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : NativeContract G L := by
  obtain ⟨_, B, hB, hcut⟩ := physicalMinimalHodgeForm_sameCutoffs G L
  have hreal t := Realization.physicalNativeContractWithCalculus (B t)
    (hB t).1 (hB t).2.2.1 (hB t).2.2.2
  classical
  choose W A S U hOp hR hH hC using hreal
  refine ⟨B, W, A, S, U, ?_, ?_⟩
  · intro t
    have hc := (hB t).2.2.1
    exact ⟨(hB t).1, hc, (hB t).2.2.2, hOp t, hR t, hH t, hC t,
      compact_exact (B t) hc (S t) (U t) (A t)
        (hH t).2.2.2.2.2.2.2.2.2⟩
  · exact sameCutoff_exact G L B W A
      (fun t => ⟨(hB t).1, (hB t).2.2.1, hOp t⟩) hcut

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end OriginalAndGraphProof

section EvolutionProof

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

section General

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

attribute [local instance] ScalarFormDifferential.addNorm ScalarFormDifferential.moduleNorm

/-- On the original compact core the pinned tensor connection is the actual d. -/
theorem compactScalarCovGrad (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : compactScalars (I := I) (M := M)) (α : compactForms (I := I) (M := M) 1)
    (hα : α.val = dFunction f.val) :
    covGrad g 0 0 (B.scalar f) = B.one α := by
  apply SmoothCcTensor.ext
  let L := (covGrad g 0 0 (B.scalar f)).toSection
  let R := (B.one α).toSection
  change L = R
  calc
    L = (TensorRSField.rs0 L).toTensorRSField ∞ := (TensorRSField.toRS0_rs0 L).symm
    _ = (TensorRSField.rs0 R).toTensorRSField ∞ := ?_
    _ = R := TensorRSField.toRS0_rs0 R
  congr 1
  apply ContMDiffSection.ext
  intro x
  apply (tensor0SSpaceContinuousLinearEquiv 1 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
  have hscalar : TensorRSField.scalar0 (B.scalar f).toSection = (f.val : M → ℝ) :=
    funext (hB.2.2.1 f)
  have hL := DifferentialGeometry.Analysis.Spectral.covGrad_scalar0_apply g (B.scalar f) x (v 0)
  rw [hv, hscalar] at hL
  have hR := hB.1 α x v
  rw [hα, asCovector_dFunction] at hR
  change covariantValue (L x) v = covariantValue (R x) v
  exact hL.trans hR.symm

/-- The native scalar H¹ derivative extends the exact compact physical covector map. -/
theorem compactScalarH1_d (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : compactScalars (I := I) (M := M)) (α : compactForms (I := I) (M := M) 1)
    (hα : α.val = dFunction f.val) :
    tensorCovGradL2Compl g 0 0
      (smoothToTensorH1Compl g 0 0 ⟨B.scalar f⟩) = oneL2 B α := by
  rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, compactScalarCovGrad B hB f α hα]
  rfl

/-- Uniqueness of physical heat identifies the supplied exact orbit and its graph lift. -/
theorem identify_fixed_exact_orbit (B : CoreMaps g) (hB : CoreMapIdentities B)
    (hc : ClosedFormContract B) (W : Realization.FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) (hA : Realization.OperatorContract B W A)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hS : Realization.OriginalContract B A S.toFun U)
    {f : C^∞⟮I, M; ℝ⟯} {v : ℝ → C^∞⟮I, M; ℝ⟯}
    {q : ℝ → graphDomain B} {k : ℝ → CovectorL2 g}
    (h : FixedExactOrbitData B f v q k) :
    FixedExactOrbitResult B S U q := by
  let w : ℝ → CovectorL2 g := fun r => realize B (q r)
  have hw : Realization.IsPhysicalHeatSolution A (w 0) w := by
    refine ⟨rfl, (realize B).continuous.comp_continuousOn h.2.2.1, ?_⟩
    intro t ht
    obtain ⟨z, hz, hg, _⟩ := represented_exact_operator B hB hc W A hA (q t)
      (h.2.1 t ht.le) (h.2.2.2.1 t ht)
    have he : z = k t := covectorClass_unique B hB hz (h.2.2.2.2.1 t ht)
    rw [he] at hg
    obtain ⟨d, hd, hd'⟩ := A.mem_graph_iff.mp hg
    refine ⟨d, hd, ?_⟩
    change A d = -k t at hd'
    rw [hd', neg_neg]
    exact h.2.2.2.2.2 t ht
  have hEq (t : ℝ) (ht : 0 ≤ t) : S t (w 0) = w t :=
    (hS.2.2.2.2.2 (w 0) w hw (mem_Ici.mpr ht)).symm
  have hU (t : ℝ) (ht : 0 < t) : U t (w 0) = q t := by
    apply hc.2.2.1
    exact (hS.2.2.2.1 (w 0) t ht).trans (hEq t ht.le)
  refine ⟨hEq, hU, ?_⟩
  have ht := (h.2.2.1 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hU t ht).symm

omit [SigmaCompactSpace M] in
/-- A scalar heat orbit with the mixed derivative solves the covector heat equation. -/
theorem exact_orbit_solves_moving_covector_heat
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (s b : ℝ)
    (v : ℝ → C^∞⟮I, M; ℝ⟯) (h : SpatialTimeCommutation G s b v) :
    ∀ t ∈ Ioo s b, SolvesCovectorHeatAt G.metric (fun r => dFunction (v r)) t := by
  intro t ht x
  have hh := h t ht x
  rw [← hodgeHeat_dFunction (G.metric t) (v t) x,
    hodgeHeat_eq_roughHeat (G.metric t) (dFunction (v t)) x] at hh
  exact hh

/-- Bounded exact data identify the two smooth orbits before passing to the native completion. -/
theorem identify_bounded_smooth_moving_orbits
    {D : RealTimeInterval} {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {B : ∀ t, CoreMaps (G.metric t)} (Q : MovingOneFormHeatSupply D G B)
    (s b : ℝ) (hsb : s < b) (hsub : Icc s b ⊆ D.carrier)
    (f : C^∞⟮I, M; ℝ⟯) (v : ℝ → C^∞⟮I, M; ℝ⟯)
    (hv : BoundedSmoothScalarOrbit G s b hsb.le f v)
    (hj : SpatialTimeCommutation G s b v) (hf : BoundedGradient (G.metric s) f) :
    EqOn (fun t => dFunction (v t)) (Q.boundedOrbit s (dFunction f)) (Ioo s b) := by
  refine Q.bounded_unique s b hsb hsub (dFunction f) (fun t => dFunction (v t))
    (congrArg dFunction hv.1) (exact_orbit_solves_moving_covector_heat G s b v hj) ?_ hv.2.2.2
  obtain ⟨C, hC, hbound⟩ := hf
  exact ⟨C, hC, fun t ht x => (normSq_dFunction (G.metric t) (v t) x).trans_le
    (hv.2.2.1 C hC hbound t ht x)⟩

/-- Identify both physical classes for the supplied bounded exact orbit. -/
theorem identify_bounded_moving_exact
    {D : RealTimeInterval} {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {B : ∀ t, CoreMaps (G.metric t)} {F : ∀ t, ScalarFormDifferential (B t)}
    (hB : ∀ t, CoreMapIdentities (B t))
    (P : MovingScalarHeatSupply D G B F) (Q : MovingOneFormHeatSupply D G B)
    (hP : MovingBoundedExactOrbitRegularity P)
    (s b t : ℝ) (ht : t ∈ Ioo s b) (hs : s ∈ D.carrier) (hsub : Icc s b ⊆ D.carrier)
    (f : BoundedExactInitial (B s) (F s)) :
    Q.heat s t ((F s).d f.lift) = (F t).d (P.onForm s t f.lift) := by
  have hsb := ht.1.trans ht.2
  have htD := hsub (Ioo_subset_Icc_self ht)
  obtain ⟨hv, hj⟩ := hP s b hsb hs hsub f
  have horb := identify_bounded_smooth_moving_orbits Q s b hsb hsub f.f
    (P.smoothOrbit s hs f.lift) hv hj f.gradient_bound ht
  obtain ⟨C, hC, h⟩ := f.gradient_bound
  have hQ := Q.physical_class s t ht.1 hs htD (dFunction f.f) ((F s).d f.lift)
    f.derivative_class ⟨C, hC, fun x => (normSq_dFunction (G.metric s) f.f x).trans_le (h x)⟩
  rw [← horb] at hQ
  exact covectorClass_unique (B t) (hB t) hQ (P.gradientClass s hs f.lift t ht.1 htD)

/-- Compare the two actual classes on each compact smooth input, then use the
density of those inputs in the physical scalar form domain. -/
theorem identify_moving_exact
    {D : RealTimeInterval} {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {B : ∀ t, CoreMaps (G.metric t)} {F : ∀ t, ScalarFormDifferential (B t)}
    (hB : ∀ t, CoreMapIdentities (B t))
    (P : MovingScalarHeatSupply D G B F) (Q : MovingOneFormHeatSupply D G B)
    (hP : MovingCompactOrbitRegularity P) : MovingExactIdentification P Q := by
  constructor
  · intro s hs
    rw [Q.identity s hs]
    apply ContinuousLinearMap.ext
    intro f
    have hf : P.onForm s s f = f := by
      apply (F s).embed_injective
      have he := congrArg (fun T : (F s).ScalarForm →L[ℝ] ScalarL2 (G.metric s) => T f)
        (P.acts_on_same_scalar s s le_rfl hs hs)
      simpa [P.identity s hs] using he
    simp [hf]
  · intro s b t ht hs hsub
    have hsb : s < b := ht.1.trans ht.2
    have htD := hsub (Ioo_subset_Icc_self ht)
    apply ContinuousLinearMap.ext
    intro f
    exact (F s).denseCompact.induction_on f
      (isClosed_eq ((Q.heat s t).continuous.comp (F s).d.continuous)
        ((F t).d.continuous.comp (P.onForm s t).continuous)) (by
      intro φ
      let v := P.smoothOrbit s hs ((F s).compactLift φ)
      obtain ⟨hf, hv, hj⟩ := hP s b hsb hs hsub φ
      have horb := identify_bounded_smooth_moving_orbits Q s b hsb hsub φ.val v hv hj hf ht
      let α : compactForms (I := I) (M := M) 1 :=
        ⟨dFunction φ.val, dFunction_compact φ.val φ.property⟩
      have hα : α.val = dFunction φ.val := rfl
      have hinput : IsCovectorClass (B s) ((F s).d ((F s).compactLift φ))
          (dFunction φ.val) := by
        intro β
        rw [(F s).compact_d φ α hα, (hB s).2.2.2.2.2.2.2.1, hα]
      have hbound : ∃ C : ℝ, 0 ≤ C ∧
          ∀ y, normSq (G.metric s) (dFunction φ.val) y ≤ C ^ 2 := by
        obtain ⟨C, hC, h⟩ := hf
        exact ⟨C, hC, fun x => (normSq_dFunction (G.metric s) φ.val x).trans_le (h x)⟩
      have hQ := Q.physical_class s t ht.1 hs htD (dFunction φ.val)
        ((F s).d ((F s).compactLift φ)) hinput hbound
      rw [← horb] at hQ
      exact covectorClass_unique (B t) (hB t) hQ
        (P.gradientClass s hs ((F s).compactLift φ) t ht.1 htD))

end General

section Compact

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [NeZero (Module.finrank ℝ E)] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

omit [BoundarylessManifold I M] in
/-- The original smooth compact orbit evaluates to the pinned scalar heat flow. -/
theorem compactScalarOrbit_apply (f : Laplacian.SmoothScalar g) {t : ℝ} (ht : 0 ≤ t) (x : M) :
    compactScalarOrbit f t x = HeatEquation.scalarHeatFlow g (Laplacian.smoothToLp g f) t x := by
  simp [compactScalarOrbit, ht, HeatEquation.scalarHeatFlowSmoothInitialSlice,
    Laplacian.SmoothScalar.toContMDiffMap]

omit [BoundarylessManifold I M] in
/-- The smooth compact scalar orbit has the prescribed initial scalar. -/
theorem compactScalarOrbit_zero (f : Laplacian.SmoothScalar g) :
    compactScalarOrbit f 0 = f.toContMDiffMap := by
  ext x
  rw [compactScalarOrbit_apply f le_rfl]
  exact HeatEquation.scalarHeatFlow_smoothInitial_zero_apply g f x

omit [BoundarylessManifold I M] in
/-- Each smooth compact slice realizes the actual scalar semigroup in L². -/
theorem compactScalarOrbit_class (f : Laplacian.SmoothScalar g) {t : ℝ} (ht : 0 ≤ t) :
    Laplacian.smoothToLp g ⟨compactScalarOrbit f t, (compactScalarOrbit f t).contMDiff⟩ =
      HeatEquation.heatSemigroup g t (Laplacian.smoothToLp g f) := by
  let q := HeatEquation.scalarHeatFlowSmoothInitialSlice g f (T := t + 1)
    (show t ∈ Icc 0 (t + 1) from ⟨ht, by linarith⟩)
  have hq : (⟨compactScalarOrbit f t, (compactScalarOrbit f t).contMDiff⟩ :
      Laplacian.SmoothScalar g) = q := by
    apply Laplacian.SmoothScalar.ext
    funext x
    exact compactScalarOrbit_apply f ht x
  rw [hq]
  exact HeatEquation.scalarHeatFlowSmoothInitialSlice_toL2_eq_heatSemigroup g f _

/-- Identify compact scalar heat with the given physical Hodge heat and graph lift. -/
theorem identify_compact_scalar_heat (B : CoreMaps g) (hB : CoreMapIdentities B)
    (hc : ClosedFormContract B)
    (W : Realization.FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (hA : Realization.OperatorContract B W A) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B)
    (hS : Realization.OriginalContract B A S.toFun U)
    (h : CompactScalarOrbitSupply B) : CompactScalarHeatExact B S U := by
  intro f
  obtain ⟨q, k, z, hscalar, hgrad, hdata⟩ := h f
  exact ⟨q, k, z, hscalar, hgrad, hdata,
    identify_fixed_exact_orbit B hB hc W A hA S U hS hdata⟩

end Compact

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end EvolutionProof

section MixedTimeProof

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]

/-- The scalar heat equation on the proper interior yields a strong time
derivative in each fixed cotangent fiber. -/
theorem produceSpatialTimeCommutation (G : MetricConnectionFamily (I := I) (M := M) ℝ) :
    SpatialTimeCommutationProducer G := by
  intro s b hsb v hv hG
  have hnh {t : ℝ} (ht : t ∈ Ioo s b) : Icc s b ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have htime (t : ℝ) (ht : t ∈ Ioo s b) (x : M) :
      HasDerivWithinAt (fun r => v r x) (laplacianFunction (G.metric t) (v t) x)
        (Icc s b) t := by
    have h := hv.equation t ht x
    simp only [laplacianAt, hG t ht, zero_mul, add_zero] at h
    rw [laplacian_levi_eq (G.metric t) (v t).contMDiff x] at h
    exact h.hasDerivWithinAt
  have hfixed := fixedBaseOnRegularity_of_timeDerivWithin
    (I := I) (regularSet := Ioo s b) (u := univ)
    (F := fun t x => v t x) (Ft := fun t x => laplacianFunction (G.metric t) (v t) x)
    Ioo_subset_Icc_self hnh
    (fun t ht x hx =>
      (hv.jointSmooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, hx⟩)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun t _ x _ => (v t).contMDiff.mdifferentiableAt (by simp))
    (fun t _ x _ => (laplacianFunction (G.metric t) (v t)).contMDiff.mdifferentiableAt (by simp))
    htime
  intro t ht x
  simp only [asCovector_dFunction]
  apply hasDerivAt_clm_apply.mpr
  intro V
  exact (hfixed t ht x (mem_univ x) V).hasDerivAt (hnh ht)

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end MixedTimeProof

section ScalarSpectralProof

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {g : SmoothRiemannianMetric I M}

private theorem laplacian_spectral_coeff (f : SmoothScalar g)
    (i : HeatEquation.EigenIdx g) :
    ⟪resolventHilbertEigenbasisSigma g i, smoothToLp g f.laplacian⟫_ℝ =
      -(HeatEquation.EigenIdx.lambda i) *
        ⟪resolventHilbertEigenbasisSigma g i, smoothToLp g f⟫_ℝ := by
  let w : laplacianDomain g :=
    ⟨smoothToH1Compl g f, smoothToH1Compl_mem_laplacianDomain f⟩
  have hw : H1ComplToLp g (w : H1Compl g) = smoothToLp g f :=
    H1ComplToLp_smoothToH1Compl g f
  have hΔ : laplacianOp g w = smoothToLp g f.laplacian :=
    laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian f
  rw [← hΔ, laplacianOp_inner_eigenbasis, hw]

private theorem scalar_heat_spectral_coeff {t : ℝ} (ht : 0 < t)
    (u : ScalarL2 g) (i : HeatEquation.EigenIdx g) :
    ⟪resolventHilbertEigenbasisSigma g i, heatSemigroup g t u⟫_ℝ =
      Real.exp (-(HeatEquation.EigenIdx.lambda i) * t) *
        ⟪resolventHilbertEigenbasisSigma g i, u⟫_ℝ := by
  simpa only [heatPower_zero, pow_zero, one_mul] using
    (heatPower_inner_eigenbasis g 0 ht i u)

/-- The smooth scalar heat slice and its smooth Laplacian are represented by
the same scalar semigroup applied to the corresponding initial data. -/
theorem scalarHeat_laplacian_class (f v : SmoothScalar g) {t : ℝ}
    (ht : 0 < t) (hv : smoothToLp g v = heatSemigroup g t (smoothToLp g f)) :
    smoothToLp g v.laplacian = heatSemigroup g t (smoothToLp g f.laplacian) := by
  let b := resolventHilbertEigenbasisSigma g
  apply b.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply]
  rw [laplacian_spectral_coeff, hv, scalar_heat_spectral_coeff ht,
    scalar_heat_spectral_coeff ht, laplacian_spectral_coeff]
  ring

/-- Strong positive-time differentiation of the scalar heat orbit takes
the smooth initial Laplacian through the same semigroup. -/
theorem hasDerivAt_scalarHeat_smooth (f : SmoothScalar g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => heatSemigroup g r (smoothToLp g f))
      (heatSemigroup g t (smoothToLp g f.laplacian)) t := by
  have h := (hasDerivAt_heatSemigroup g ht).clm_apply
    (hasDerivAt_const t (smoothToLp g f))
  simp only [neg_apply, map_zero, add_zero] at h
  convert h using 1
  let b := resolventHilbertEigenbasisSigma g
  apply b.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply, inner_neg_right]
  rw [scalar_heat_spectral_coeff ht, laplacian_spectral_coeff,
    heatPower_inner_eigenbasis g 1 ht]
  ring

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end ScalarSpectralProof

section CompactProducerProof

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [NeZero (Module.finrank ℝ E)] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

private def compactSmoothScalar (f : C^∞⟮I, M; ℝ⟯) : compactScalars (I := I) (M := M) :=
  ⟨f, HasCompactSupport.of_compactSpace _⟩

private def compactExactForm (f : C^∞⟮I, M; ℝ⟯) : compactForms (I := I) (M := M) 1 :=
  ⟨dFunction f, dFunction_compact f (HasCompactSupport.of_compactSpace _)⟩

private def compactTensorLift (B : CoreMaps g) (f : SmoothScalar g) : TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0 ⟨B.scalar (compactSmoothScalar f.toContMDiffMap)⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem compactScalarL2_realization (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : compactScalars (I := I) (M := M)) :
    tensor00ScalarL2Isometry g (scalarL2 B f) = smoothToLp g ⟨f.val, f.val.contMDiff⟩ := by
  change tensor00ScalarL2Isometry g (SmoothCcTensor.toL2 (B.scalar f)) = _
  rw [tensor00ScalarL2Isometry_toL2, smoothToLp_apply]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (B.scalar f) 2),
    MemLp.coeFn_toLp (show SmoothScalar g from ⟨f.val, f.val.contMDiff⟩).memLp_two] with x hx hy
  rw [hx, hy]
  exact hB.2.2.1 f x

omit [NeZero (Module.finrank ℝ E)] in
private theorem compactTensorLift_realization (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : SmoothScalar g) :
    scalarH1ToL2 g (compactTensorLift B f) = smoothToLp g f := by
  change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0
    ⟨B.scalar (compactSmoothScalar f.toContMDiffMap)⟩) = _
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  exact (tensor00ScalarL2Isometry_toL2 g _).symm.trans
    (compactScalarL2_realization B hB (compactSmoothScalar f.toContMDiffMap))

omit [NeZero (Module.finrank ℝ E)] in
private theorem compactTensorLift_d (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : SmoothScalar g) :
    tensorCovGradL2Compl g 0 0 (compactTensorLift B f) =
      oneL2 B (compactExactForm f.toContMDiffMap) :=
  compactScalarH1_d B hB (compactSmoothScalar f.toContMDiffMap)
    (compactExactForm f.toContMDiffMap) rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- The compact smooth lift is recovered from its physical scalar class and its
physical Laplacian through the bounded adjoint of the scalar embedding. -/
private theorem compactTensorLift_eq_adjoint (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : SmoothScalar g) :
    compactTensorLift B f =
      (scalarH1ToL2 g).adjoint (smoothToLp g f - smoothToLp g f.laplacian) := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_id.inner continuous_const)
      ((scalarH1ToL2 g).continuous.inner continuous_const)) ?_
  intro T
  let h : SmoothScalar g :=
    ⟨TensorRSField.scalar0 T.toCcTensor.toSection, TensorRSField.scalar0_smooth _⟩
  have hT : scalarH1ToL2 g (T : TensorH1Compl g 0 0) = smoothToLp g h :=
    scalarH1ToL2_smoothToTensorH1Compl g T
  let S : SmoothCcTensorH1 g 0 0 := ⟨B.scalar (compactSmoothScalar f.toContMDiffMap)⟩
  have hS : TensorRSField.scalar0 S.toCcTensor.toSection = f.toFun :=
    funext (hB.2.2.1 (compactSmoothScalar f.toContMDiffMap))
  change ⟪(T : TensorH1Compl g 0 0), (S : TensorH1Compl g 0 0)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_eq_scalar0_energy, hS, hT,
    inner_sub_right, smoothToLp_inner_eq_integral_mul, smoothToLp_inner_eq_integral_mul]
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g h.smooth f.smooth (HasCompactSupport.of_compactSpace f.toFun)
  change (∫ x, g.inner x (gradFun g h.toFun x) (gradFun g f.toFun x)
    ∂(riemannianVolumeMeasure I M g)) = _ at hgreen
  rw [show TensorRSField.scalar0 T.toCcTensor.toSection = h.toFun from rfl, hgreen]
  simp only [SmoothScalar.laplacian_toFun, sub_eq_add_neg]

omit [NeZero (Module.finrank ℝ E)] in
private theorem compactExactGraph_scalar (B : CoreMaps g) (hB : CoreMapIdentities B)
    (f : SmoothScalar g) :
    tensor00ScalarL2Isometry g
      (derivatives B (coreInclusion B (compactExactForm f.toContMDiffMap))).snd =
      -(smoothToLp g f.laplacian) := by
  let α := compactExactForm f.toContMDiffMap
  let h := compactSmoothScalar f.laplacian.toContMDiffMap
  have he : B.delta α = -h := by
    apply Subtype.ext
    ext x
    rw [hB.2.2.2.2.1 α x]
    change deltaOne g (dFunction f.toContMDiffMap) x = -f.laplacian.toFun x
    rw [deltaOne_dFunction, SmoothScalar.laplacian_toFun]
    rfl
  change tensor00ScalarL2Isometry g (scalarL2 B (B.delta α)) = _
  rw [he, map_neg (scalarL2 B), map_neg (tensor00ScalarL2Isometry g),
    compactScalarL2_realization B hB]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem compactExactGraph_continuous (B : CoreMaps g) (hB : CoreMapIdentities B)
    (hc : ClosedFormContract B) (v : ℝ → SmoothScalar g)
    (h₀ : ContinuousOn (fun t => smoothToLp g (v t)) (Ici 0))
    (h₁ : ContinuousOn (fun t => smoothToLp g (v t).laplacian) (Ici 0)) :
    ContinuousOn (fun t => coreInclusion B (compactExactForm (v t).toContMDiffMap)) (Ici 0) := by
  let α := fun t => compactExactForm (v t).toContMDiffMap
  let q := fun t => coreInclusion B (α t)
  have hd : ContinuousOn (fun t => realize B (q t)) (Ici 0) := by
    have hz := (scalarH1ToL2 g).adjoint.continuous.comp_continuousOn (h₀.sub h₁)
    refine ((tensorCovGradL2Compl g 0 0).continuous.comp_continuousOn hz).congr ?_
    intro t _
    change realize B (q t) = tensorCovGradL2Compl g 0 0 ((scalarH1ToL2 g).adjoint
      (smoothToLp g (v t) - smoothToLp g (v t).laplacian))
    rw [← compactTensorLift_eq_adjoint B hB, compactTensorLift_d B hB]
    exact (hc.2.2.2.2.2.1 (α t)).1
  have hzero (t : ℝ) : (derivatives B (q t)).fst = 0 :=
    represented_dFunction_closed B hc ((hc.2.2.2.2.2.1 (α t)).2)
  have hscalar : ContinuousOn (fun t => (derivatives B (q t)).snd) (Ici 0) := by
    apply (tensor00ScalarL2Isometry g).isometry.isEmbedding.continuousOn_iff.mpr
    exact h₁.neg.congr fun t _ => compactExactGraph_scalar B hB (v t)
  have hderiv : ContinuousOn (fun t => derivatives B (q t)) (Ici 0) := by
    have hc₀ : ContinuousOn (fun _ : ℝ => (0 : TensorL2 0 2 g)) (Ici 0) :=
      continuousOn_const
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_continuousOn
      (hc₀.prodMk hscalar)).congr ?_
    intro t _
    change derivatives B (q t) = WithLp.toLp 2 (0, (derivatives B (q t)).snd)
    rw [← hzero t]
    rfl
  have hamb : ContinuousOn (fun t => (q t : GraphSpace g)) (Ici 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_continuousOn
      (hd.prodMk hderiv)
  exact Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hamb

/-- The pinned compact scalar heat produces the strong graph orbit and its
physical covector derivative, including continuity in the graph norm at zero. -/
theorem produceCompactScalarOrbit : CompactScalarOrbitProducer g := by
  intro B hB hc f
  let v := compactScalarOrbit f
  let w : ℝ → SmoothScalar g := fun t => ⟨v t, (v t).contMDiff⟩
  let q := fun t => coreInclusion B (compactExactForm (v t))
  let k := fun t => oneL2 B (compactExactForm (w t).laplacian.toContMDiffMap)
  let z := fun t => compactTensorLift B (w t)
  have h₀ (t : ℝ) (ht : 0 ≤ t) :
      smoothToLp g (w t) = heatSemigroup g t (smoothToLp g f) :=
    compactScalarOrbit_class f ht
  have h₁ (t : ℝ) (ht : 0 ≤ t) :
      smoothToLp g (w t).laplacian = heatSemigroup g t (smoothToLp g f.laplacian) := by
    rcases ht.eq_or_lt with rfl | ht
    · have hw : w 0 = f := by
        apply SmoothScalar.ext
        exact congrArg (fun a : C^∞⟮I, M; ℝ⟯ => (a : M → ℝ)) (compactScalarOrbit_zero f)
      rw [hw, heatSemigroup_zero]
      rfl
    · exact scalarHeat_laplacian_class f (w t) ht (h₀ t ht.le)
  have hlap (t : ℝ) : (w t).laplacian.toContMDiffMap = laplacianFunction g (v t) := by
    ext x
    exact congrFun (SmoothScalar.laplacian_toFun (w t)) x
  refine ⟨q, k, z, ?_, ?_, compactScalarOrbit_zero f, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (compactTensorLift_realization B hB (w t)).trans (h₀ t ht)
  · intro t _
    exact (compactTensorLift_d B hB (w t)).trans ((hc.2.2.2.2.2.1 _).1.symm)
  · intro t _
    exact (hc.2.2.2.2.2.1 _).2
  · exact compactExactGraph_continuous B hB hc w
      ((heatSemigroup_continuous_on_nonneg g _).congr fun t ht => h₀ t ht)
      ((heatSemigroup_continuous_on_nonneg g _).congr fun t ht => h₁ t ht)
  · intro t _
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (normGradSqFun_continuous g (laplacianFunction g (v t)).contMDiff)
      (HasCompactSupport.of_compactSpace _)
  · intro t _ β
    change ⟪oneL2 B (compactExactForm (w t).laplacian.toContMDiffMap), oneL2 B β⟫_ℝ = _
    rw [hB.2.2.2.2.2.2.2.1]
    simp only [compactExactForm, hlap]
    rfl
  · intro t ht
    have hd₀ := hasDerivAt_scalarHeat_smooth f ht
    have hd₁ := hasDerivAt_scalarHeat_smooth f.laplacian ht
    have hdz := (scalarH1ToL2 g).adjoint.hasFDerivAt.comp_hasDerivAt t (hd₀.sub hd₁)
    rw [← h₁ t ht.le] at hdz
    have h₂ := scalarHeat_laplacian_class f.laplacian (w t).laplacian ht (h₁ t ht.le)
    rw [← h₂, ← compactTensorLift_eq_adjoint B hB] at hdz
    have hdk := (tensorCovGradL2Compl g 0 0).hasFDerivAt.comp_hasDerivAt t hdz
    rw [compactTensorLift_d B hB] at hdk
    refine hdk.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    change realize B (q r) = tensorCovGradL2Compl g 0 0
      ((scalarH1ToL2 g).adjoint
        (heatSemigroup g r (smoothToLp g f) - heatSemigroup g r (smoothToLp g f.laplacian)))
    rw [← h₀ r hr.le, ← h₁ r hr.le, ← compactTensorLift_eq_adjoint B hB,
      compactTensorLift_d B hB]
    exact (hc.2.2.2.2.2.1 _).1

/-- The compact comparison with the actual minimal Hodge heat requires only
the physical operator and heat contracts, with the scalar orbit constructed above. -/
theorem identifyCompactScalarHeat : CompactScalarHeatIdentification g := by
  intro B hB hc W A S U hA hS
  exact identify_compact_scalar_heat B hB hc W A hA S U
    hS.2.2.2.2.2.2.2.2.2 (produceCompactScalarOrbit B hB hc)

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

end CompactProducerProof

open Bundle Manifold Set
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient

universe uE uH uM

/-- The genuine compact scalar producer and its comparison with the minimal Hodge heat. -/
theorem wholeCompactExactGradient : WholeCompactExactGradientStatement.{uE, uH, uM} := by
  intro V vng vip vfd K ktop J N ntop nchart nim nt2 nsigma jb nb vpos ncompact g
  exact ⟨produceCompactScalarOrbit, identifyCompactScalarHeat⟩

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

/-- The bounded and compact conditional moving comparisons for the supplied physical maps. -/
theorem movingComparison (G : MetricConnectionFamily (I := I) (M := M) ℝ) :
    MovingComparisonContract G := by
  intro D B F hB P Q
  exact ⟨identify_bounded_moving_exact hB P Q, identify_moving_exact hB P Q⟩

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.ExactGradient
