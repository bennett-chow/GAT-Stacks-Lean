/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Tensor.Exterior.Leibniz
import DifferentialGeometry.Geometry.Hodge.Codifferential
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating
import DifferentialGeometry.Geometry.Connection.Laplacian.ConnectionLaplacian
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Volume
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import RicciFlow.Analysis.Sobolev.ScalarSublevelCutoffErrors
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Geometry.Connection.ExteriorDerivative
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTwoTensor.Basic
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceFrame
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import Mathlib.Algebra.Order.Chebyshev
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Analysis.Calculus.MatrixRiccati
import DifferentialGeometry.Bundle.Hom
import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.RegularSublevel
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Actual cotangent Hodge identification and physical energy on a regular locus

The contractions use the Levi-Civita derivative and the physical Riemannian volume.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Interval Manifold Matrix Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Riemannian.Forms

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- This is the continuous dual of the actual tangent fiber. -/
abbrev Covector (x : M) := TangentSpace I x →L[ℝ] ℝ

/-- Evaluate a one-form as a covector using the canonical one-slot equivalence. -/
def asCovector (α : DifferentialForm I M 1) (x : M) : Covector (I := I) x :=
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)
  e.symm (α x)

/-- Ordinary degree-zero exterior derivative, in the same native form carrier. -/
def dFunction (f : C^∞⟮I, M; ℝ⟯) : DifferentialForm I M 1 :=
  DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f)

/-- The actual inverse metric evaluated on continuous covectors. -/
def covectorPair (g : SmoothRiemannianMetric I M) (x : M)
    (α β : Covector (I := I) x) : ℝ :=
  α (metricSharp g x β.toLinearMap)

/-- The actual Ricci endomorphism acts on a covector by precomposition. -/
def ricciAction (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    Covector (I := I) x :=
  (asCovector α x).comp (ricciSharp g x)

/-- The degree-one codifferential, before packaging smoothness. -/
def deltaOne (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) : ℝ :=
  -∑ i : Fin (Module.finrank ℝ E),
    (cotangentCov (LeviCivita g)).toFun (asCovector α) x (smoothOrthoFrame g x i x)
      (smoothOrthoFrame g x i x)

/-- The degree-two codifferential, obtained by the same negative trace. -/
def deltaTwo (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2) (x : M) :
    Covector (I := I) x :=
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)
  let D := alternatingCovariantDerivative 2 (LeviCivita g)
  let value (i : Fin (Module.finrank ℝ E)) : Covector (I := I) x :=
    let v := smoothOrthoFrame g x i x
    e.symm ((D.toFun (fun y => β y) x v).curryLeft v)
  Neg.neg (∑ i, value i)

/-- Alternating forms carry the exterior norm with the factor 1/2 in degree two. -/
def twoFormPair (g : SmoothRiemannianMetric I M) (x : M) (β γ : DifferentialForm I M 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    β x (![smoothOrthoFrame g x i x, smoothOrthoFrame g x j x]) *
      γ x (![smoothOrthoFrame g x i x, smoothOrthoFrame g x j x])

/-- Negative of the local nonnegative Hodge expression. Its degree-one term is
the intrinsic spatial derivative of the actual scalar contraction. -/
def hodgeHeat (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    Covector (I := I) x :=
  -(mvfderiv I (deltaOne g α) x + deltaTwo g (DifferentialForm.exteriorDerivative α) x)

/-- Trace of the second Levi-Civita derivative with the actual Ricci action. -/
def roughHeat (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    Covector (I := I) x :=
  connLaplacianOneForm g (asCovector α) x - ricciAction g α x

/-- The pointwise physical squared norm. -/
def normSq (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) : ℝ :=
  covectorPair g x (asCovector α x) (asCovector α x)

/-- The covariant derivative has the tensor norm from two inverse-metric factors. -/
def connectionEnergy (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    let a := (cotangentCov (LeviCivita g)).toFun (asCovector α) x (smoothOrthoFrame g x i x)
    covectorPair g x a a

/-- The literal first producer. The same trace yields global smooth forms in
degrees zero and one, and is the formal adjoint for compactly supported tests
under the physical volume. The Hodge identity uses these exact outputs. -/
def CovectorIdentification (g : SmoothRiemannianMetric I M) : Prop :=
  (∀ α : DifferentialForm I M 1,
    ∃ f : C^∞⟮I, M; ℝ⟯, (∀ x, f x = deltaOne g α x) ∧
      (∀ x, hodgeHeat g α x =
        -(asCovector (dFunction f) x + deltaTwo g (DifferentialForm.exteriorDerivative α) x))) ∧
  (∀ β : DifferentialForm I M 2,
    ∃ γ : DifferentialForm I M 1, ∀ x, asCovector γ x = deltaTwo g β x) ∧
  (∀ (α : DifferentialForm I M 1) (x : M) (v w : TangentSpace I x),
    DifferentialForm.exteriorDerivative α x ![v, w] =
      (cotangentCov (LeviCivita g)).toFun (asCovector α) x v w -
        (cotangentCov (LeviCivita g)).toFun (asCovector α) x w v) ∧
  (∀ (α : DifferentialForm I M 1) (x : M),
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∀ y, X y = metricSharp g y (asCovector α y).toLinearMap) ∧
      deltaOne g α x =
        DifferentialGeometry.Geometry.Riemannian.Forms.codifferentialOfVectorField g X x) ∧
  (∀ (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1), HasCompactSupport (f : M → ℝ) →
    (∫ x, covectorPair g x (asCovector (dFunction f) x) (asCovector α x)
      ∂(riemannianVolumeMeasure I M g)) =
      ∫ x, f x * deltaOne g α x ∂(riemannianVolumeMeasure I M g)) ∧
  (∀ (α : DifferentialForm I M 1) (β : DifferentialForm I M 2),
    IsCompact (closure {x : M | asCovector α x ≠ 0}) →
    (∫ x, twoFormPair g x (DifferentialForm.exteriorDerivative α) β
      ∂(riemannianVolumeMeasure I M g)) =
      ∫ x, covectorPair g x (asCovector α x) (deltaTwo g β x)
        ∂(riemannianVolumeMeasure I M g)) ∧
  (∀ (α : DifferentialForm I M 1) (x : M), hodgeHeat g α x = roughHeat g α x) ∧
  ∀ (α : ℝ → DifferentialForm I M 1) (t : ℝ) (x : M),
    HasDerivAt (fun s => asCovector (α s) x) (hodgeHeat g (α t) x) t ↔
    HasDerivAt (fun s => asCovector (α s) x) (roughHeat g (α t) x) t

/-- Metric equation in a fixed tangent fiber with the actual covariant Ricci tensor.
The ambient time family is used only at the interior times where this holds. -/
def ActualRicciVariation (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t

/-- The fixed-fiber derivative of the actual inverse metric, with its sign. -/
def InverseMetricVariation (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) : Prop :=
  ∀ (x : M) (α β : Covector (I := I) x),
    HasDerivAt (fun s => covectorPair (g s) x α β)
      (2 * ricciTensor (g t) x (metricSharp (g t) x α.toLinearMap)
        (metricSharp (g t) x β.toLinearMap)) t

/-- Actual time derivative on the fixed cotangent fiber, with the actual
Levi-Civita rough trace and Ricci action. -/
def SolvesCovectorHeatAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (t : ℝ) : Prop :=
  ∀ x, HasDerivAt (fun s => asCovector (α s) x) (roughHeat (g t) (α t) x) t

/-- The spatial norm product rule, in terms of the scalar div-grad and actual
cotangent connection. It returns the smooth scalar needed by ΔG. -/
def SpatialNormIdentity (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) : Prop :=
  ∃ q : C^∞⟮I, M; ℝ⟯, (∀ x, q x = normSq g α x) ∧
    ∀ x, ΔG g q x =
      2 * covectorPair g x (asCovector α x) (connLaplacianOneForm g (asCovector α) x) +
        2 * connectionEnergy g α x

/-- Pointwise cancellation derived from the actual inverse metric, not from a
supplied norm law. Smooth norms are produced from the original family. -/
def NormEvolution (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (t : ℝ) : Prop :=
  ∃ q : C^∞⟮I, M; ℝ⟯, (∀ x, q x = normSq (g t) (α t) x) ∧
    ∀ x, HasDerivAt (fun s => normSq (g s) (α s) x)
      (ΔG (g t) q x - 2 * connectionEnergy (g t) (α t) x) t

/-- The physical tested mass on a fixed manifold and moving Riemannian volume. -/
def testedMass (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (t : ℝ) : ℝ :=
  ∫ x, ψ t x * normSq (g t) (α t) x ∂(riemannianVolumeMeasure I M (g t))

/-- The exact right-hand side of the physical compact-test energy identity. -/
def testedEnergyRate (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (ψdot : M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (ψdot x + ΔG (g t) (ψ t) x - metricScalarAt (g t) x * ψ t x) *
      normSq (g t) (α t) x - 2 * ψ t x * connectionEnergy (g t) (α t) x
    ∂(riemannianVolumeMeasure I M (g t))

/-- The exact physical interior compact-test identity, including curvature. -/
def CompactTestEnergyAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ψ : ℝ → C^∞⟮I, M; ℝ⟯)
    (ψdot : M → ℝ) (t : ℝ) : Prop :=
  HasDerivAt (testedMass g α ψ) (testedEnergyRate g α ψ ψdot t) t

/-- Explicit fixed-support local time regularity for differentiation under the
physical integral. The candidate domain describes a full neighborhood of t.
The bound is on physical chart densities, as detailed in the project notes. -/
def CompactTestRegularityAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ψ : ℝ → C^∞⟮I, M; ℝ⟯)
    (ψdot : M → ℝ) (t : ℝ) : Prop :=
  (∀ x, HasDerivAt (fun s => ψ s x) (ψdot x) t) ∧
  ∃ (K : Set M) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
    (∀ s ∈ Ioo (t - ε) (t + ε), tsupport (ψ s : M → ℝ) ⊆ K) ∧
    (∀ x₀ : M, ∃ (C : ℝ), 0 ≤ C ∧
      ∀ x ∈ K ∩ (extChartAt I x₀).source,
        let F := fun s =>
          ψ s x * normSq (g s) (α s) x *
            Real.sqrt ((chartGramMatrix (g s) x₀ x).det)
        ∀ s ∈ Ioo (t - ε) (t + ε),
          |F s - F t| ≤ C * |s - t|)

/-- The compact regular sublevel is fixed in time. Its boundary carries the
actual zero covector trace and a genuine regular-level flux. -/
def DirichletRegularityAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ρ : C^∞⟮I, M; ℝ⟯) (c t : ℝ) : Prop :=
  let K := {x : M | ρ x ≤ c}
  IsCompact K ∧
  (∀ x : M, ρ x = c → mfderiv I 𝓘(ℝ) (ρ : M → ℝ) x ≠ 0) ∧
  (∀ x : M, ρ x = c → asCovector (α t) x = 0) ∧
  ActualRicciVariation g t ∧
  (∀ x ∈ K, HasDerivAt (fun s => asCovector (α s) x) (roughHeat (g t) (α t) x) t) ∧
  ∃ ε > 0, ∀ x₀ : M, ∃ C ≥ 0, ∀ x ∈ K ∩ (extChartAt I x₀).source,
    let F := fun s =>
      normSq (g s) (α s) x * Real.sqrt ((chartGramMatrix (g s) x₀ x).det)
    ∀ s ∈ Ioo (t - ε) (t + ε), |F s - F t| ≤ C * |s - t|

/-- The actual zero-trace rate on the same compact regular sublevel. -/
def DirichletEnergyAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ρ : C^∞⟮I, M; ℝ⟯) (c t : ℝ) : Prop :=
  let K := {x : M | ρ x ≤ c}
  DirichletRegularityAt g α ρ c t →
  HasDerivAt
    (fun s => ∫ x in K, normSq (g s) (α s) x ∂(riemannianVolumeMeasure I M (g s)))
    (∫ x in K, -2 * connectionEnergy (g t) (α t) x -
      metricScalarAt (g t) x * normSq (g t) (α t) x
      ∂(riemannianVolumeMeasure I M (g t))) t

/-- Integrated physical estimate. Endpoint continuity records the initial
mass trace. Time integrability of the weighted nonnegative energy is explicit. -/
def DirichletEnergyEstimate {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ρ : C^∞⟮I, M; ℝ⟯) (c B : ℝ) : Prop :=
  let K := {x : M | ρ x ≤ c}
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let mass := fun t => ∫ x in K, normSq (g t) (α t) x ∂(μ t)
  let energy := fun t => ∫ x in K, connectionEnergy (g t) (α t) x ∂(μ t)
  let ricciMass := fun t =>
    ∫ x in K, metricScalarAt (g t) x * normSq (g t) (α t) x ∂(μ t)
  a < b → 0 ≤ B →
  (∀ t ∈ Ioo a b, DirichletRegularityAt g α ρ c t) →
  (∀ t ∈ Ioo a b, ∀ x ∈ K, -B ≤ metricScalarAt (g t) x) →
  (∀ t ∈ Ioo a b, IntegrableOn (normSq (g t) (α t)) K (μ t) ∧
    IntegrableOn (connectionEnergy (g t) (α t)) K (μ t) ∧
    IntegrableOn (fun x => metricScalarAt (g t) x * normSq (g t) (α t) x) K (μ t)) →
  ContinuousOn mass (Icc a b) →
  ContinuousOn (fun t => -2 * energy t - ricciMass t) (Icc a b) →
  IntervalIntegrable (fun t => Real.exp (B * (b - t)) * energy t) volume a b →
  mass b + 2 * (∫ t in a..b, Real.exp (B * (b - t)) * energy t) ≤
    Real.exp (B * (b - a)) * mass a

/-- On a closed slab, with explicit endpoint continuity and a continuous
extension of the physical rate, time integration gives the exact traces. -/
def CompactTestEnergyOn {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ψ : ℝ → C^∞⟮I, M; ℝ⟯)
    (ψdot : ℝ → M → ℝ) : Prop :=
  a < b →
  (∀ t ∈ Ioo a b, ActualRicciVariation g t ∧ SolvesCovectorHeatAt g α t ∧
    CompactTestRegularityAt g α ψ (ψdot t) t) →
  ContinuousOn (testedMass g α ψ) (Icc a b) →
  ContinuousOn (fun t => testedEnergyRate g α ψ (ψdot t) t) (Icc a b) →
  testedMass g α ψ b - testedMass g α ψ a =
    ∫ t in a..b, testedEnergyRate g α ψ (ψdot t) t

/-- The physical joint Hodge form norm uses the same d and δ as the identity. -/
def formGraphSq (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) : ℝ :=
  normSq g α x +
    twoFormPair g x (DifferentialForm.exteriorDerivative α)
      (DifferentialForm.exteriorDerivative α) + (deltaOne g α x)^2

/-- Scalar multiplication as the wedge of a zero-form with a one-form. -/
def multiply (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1) : DifferentialForm I M 1 :=
  DifferentialForm.wedge (DifferentialForm.ofFunctionMap χ) α

/-- The actual Leibniz rules needed to pass from scalar cutoff errors to
the joint form norm. Interior contraction raises the scalar differential. -/
def CutoffProductRules (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1) (x : M),
    DifferentialForm.exteriorDerivative (multiply χ α) x =
      χ x • DifferentialForm.exteriorDerivative α x +
        DifferentialForm.wedge (dFunction χ) α x ∧
    deltaOne g (multiply χ α) x = χ x * deltaOne g α x -
      asCovector α x (metricSharp g x (asCovector (dFunction χ) x).toLinearMap)

/-- The genuine connection norm controls d and δ at the same slice.
The trace bound is dimension dependent and includes rank zero. -/
def ConnectionControlsFormEnergy (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (α : DifferentialForm I M 1) (x : M),
    let β := DifferentialForm.exteriorDerivative α
    twoFormPair g x β β ≤ 2 * connectionEnergy g α x ∧
      (deltaOne g α x)^2 ≤
        (Module.finrank ℝ E : ℝ) * connectionEnergy g α x

/-- Fixed-slice joint form approximation by the identical cutoffs from C5–C6. -/
def SameCutoffFormCore {a b : ℝ} (g : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  DifferentialGeometry.Analysis.UniformSublevelCutoffBounds g L →
    ∀ (t : Icc a b) (α : DifferentialForm I M 1) (B : ℝ),
      0 ≤ B → (∀ x, normSq (g t) α x ≤ B^2) →
      Integrable (formGraphSq (g t) α) (riemannianVolumeMeasure I M (g t)) →
      let χ := fun r : ℕ => DifferentialGeometry.Analysis.sublevelCutoff L ((r : ℝ) + 1)
      (∀ r, IsCompact (closure {x : M | asCovector (multiply (χ r) α) x ≠ 0})) ∧
      (∀ r, Integrable (formGraphSq (g t) (multiply (χ r) α - α))
        (riemannianVolumeMeasure I M (g t))) ∧
      Tendsto
        (fun r => ∫ x, formGraphSq (g t) (multiply (χ r) α - α) x
          ∂(riemannianVolumeMeasure I M (g t))) atTop (𝓝 0)

/-- Exact d of a scalar commutes with the local Hodge expression. -/
def ExactCompatibility (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (f : C^∞⟮I, M; ℝ⟯) (x : M),
    hodgeHeat g (dFunction f) x = mvfderiv I (ΔG g f) x

/-- Fixed smooth complex structure on the actual tangent fibers.
Its action is used only under the explicit metric and parallel witnesses. -/
abbrev ComplexStructureField := ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x

/-- The metric and parallel hypotheses for the conditional Kähler consumer. -/
def IsParallelOrthogonalComplex (g : SmoothRiemannianMetric I M)
    (J : ComplexStructureField (I := I) (M := M)) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] E) x (J x)) ∧
  (∀ x (v w : TangentSpace I x), J x (J x v) = -v ∧
    g.inner x (J x v) (J x w) = g.inner x v w) ∧
  (∀ (X : ∀ x : M, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) →
    ∀ x (v : TangentSpace I x),
      (LeviCivita g).toFun (fun y => J y (X y)) x v = J x ((LeviCivita g).toFun X x v)) ∧
  ∀ x, (ricciSharp g x).comp (J x) = (J x).comp (ricciSharp g x)

/-- Pointwise commutation on the same covector. J pullback is produced as a
smooth form and identified by all fiber evaluations. -/
def ParallelJCompatibility (g : SmoothRiemannianMetric I M)
    (J : ComplexStructureField (I := I) (M := M)) : Prop :=
  IsParallelOrthogonalComplex g J → ∀ α : DifferentialForm I M 1,
    ∃ Jα : DifferentialForm I M 1,
      (∀ x, asCovector Jα x = (asCovector α x).comp (J x)) ∧
      (∀ x, hodgeHeat g Jα x = (hodgeHeat g α x).comp (J x))

/-- The whole downstream family. The slice equation, cutoff parameter and all
consumers use the same metric and original carrier. -/
def CompleteIdentification : Prop :=
  (∀ g : SmoothRiemannianMetric I M,
    CovectorIdentification g ∧ ExactCompatibility g ∧ CutoffProductRules g ∧
      ConnectionControlsFormEnergy g ∧
      (∀ α : DifferentialForm I M 1, SpatialNormIdentity g α) ∧
      (∀ J : ComplexStructureField (I := I) (M := M), ParallelJCompatibility g J)) ∧
  (∀ (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ),
    ActualRicciVariation g t → InverseMetricVariation g t ∧
      ∀ α : ℝ → DifferentialForm I M 1, SolvesCovectorHeatAt g α t →
        NormEvolution g α t ∧
        ∀ (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (ψdot : M → ℝ),
          CompactTestRegularityAt g α ψ ψdot t → CompactTestEnergyAt g α ψ ψdot t) ∧
  (∀ {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (ψdot : ℝ → M → ℝ),
    CompactTestEnergyOn (a := a) (b := b) g α ψ ψdot) ∧
  (∀ (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
      (ρ : C^∞⟮I, M; ℝ⟯) (c t : ℝ), DirichletEnergyAt g α ρ c t) ∧
  (∀ {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
      (ρ : C^∞⟮I, M; ℝ⟯) (c B : ℝ), DirichletEnergyEstimate (a := a) (b := b) g α ρ c B) ∧
  ∀ {a b : ℝ} (g : Icc a b → SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯),
    SameCutoffFormCore g L

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold DifferentialGeometry
open scoped ContDiff Manifold

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical continuous covector evaluates the one-slot alternating map. -/
theorem asCovector_apply (α : DifferentialForm I M 1) (x : M)
    (v : TangentSpace I x) : asCovector α x v = α x (fun _ : Fin 1 => v) := by
  rfl

/-- The actual degree-zero exterior derivative is the canonical scalar covector. -/
theorem asCovector_dFunction [BoundarylessManifold I M]
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    asCovector (dFunction f) x = mvfderiv I f x := by
  ext v
  rw [asCovector_apply]
  exact DifferentialForm.exteriorDerivative_ofFunction_apply f f.contMDiff x v

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Filter Manifold Set
open scoped ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The one-slot evaluation of a smooth one-form is a smooth cotangent section. -/
theorem asCovector_contMDiff (α : DifferentialForm I M 1) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (asCovector α x)) := by
  intro x₀
  let A := Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)
  let C := fun x : M => TangentSpace I x →L[ℝ] ℝ
  let ea := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ) A x₀
  let ec := trivializationAt (E →L[ℝ] ℝ) C x₀
  have ha := mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ) A x₀
  have hc := mem_baseSet_trivializationAt (E →L[ℝ] ℝ) C x₀
  rw [Bundle.Trivialization.contMDiffAt_section_iff ec hc]
  have hs := (Bundle.Trivialization.contMDiffAt_section_iff ea ha).mp (α.contMDiff x₀)
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hcomp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun x : M => L ((ea ⟨x, α x⟩).2)) x₀ :=
    hL.contMDiff.contMDiffAt.comp x₀ hs
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [ea.open_baseSet.mem_nhds ha, ec.open_baseSet.mem_nhds hc] with x hxa hxc
  change L ((trivializationAt _ A x₀ ⟨x, α x⟩).2) =
    (trivializationAt _ C x₀ ⟨x, asCovector α x⟩).2
  rw [continuousAlternatingMap_trivializationAt_apply, hom_trivializationAt_apply]
  ext v
  simp [L, ContinuousLinearMap.inCoordinates, asCovector_apply, Function.comp_def]

/-- Reassembling the smooth cotangent section gives the original one-form. -/
theorem ofCotangent_asCovector (α : DifferentialForm I M 1) :
    DifferentialForm.ofCotangent (asCovector α) (asCovector_contMDiff α) = α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [DifferentialForm.ofCotangent_apply, asCovector_apply]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- The exterior derivative of a one-form antisymmetrizes the Levi-Civita covariant derivative. -/
theorem exteriorDerivative_apply_eq_cotangentCov_sub
    (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) (v w : TangentSpace I x) :
    DifferentialForm.exteriorDerivative α x ![v, w] =
      (cotangentCov (LeviCivita g)).toFun (asCovector α) x v w -
        (cotangentCov (LeviCivita g)).toFun (asCovector α) x w v := by
  have h := DifferentialForm.exteriorDerivative_ofCotangent_apply
    (LeviCivita g) (asCovector α) (asCovector_contMDiff α) x v w
  rw [ofCotangent_asCovector, LeviCivita_torsion_eq_zero (I := I) g] at h
  simpa using h

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Raising the index of a smooth one-form gives a smooth tangent section. -/
def raiseForm (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := by
  refine ⟨fun x => metricSharp g x (asCovector α x).toLinearMap, ?_⟩
  apply metricSharp_contMDiff_total
  intro p i
  have hV := chartBasisVec_contMDiffOn (I := I) p i
  rw [trivializationAt_baseSet_eq_chartAt_source] at hV
  let W := (chartAt H p).source
  have hval : ContMDiffOn I (I.prod 𝓘(ℝ)) ∞
      (fun x => (⟨x, asCovector α x (chartBasisVecFiber (I := I) p i x)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) W :=
    (asCovector_contMDiff α).contMDiffOn.clm_bundle_apply hV
  intro x hx
  let e := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have he := mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have hs := (e.contMDiffWithinAt_section W he).mp (hval x hx)
  simpa only [W, e, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply, ContinuousLinearMap.coe_coe] using hs

/-- The raised section is the pointwise inverse of metric lowering. -/
theorem metricFlat_raiseForm (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    metricFlat g (fun x => raiseForm g α x) = asCovector α := by
  funext x
  ext v
  exact inner_metricSharp g x (asCovector α x).toLinearMap v

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The negative cotangent trace is the negative divergence of the raised section. -/
theorem deltaOne_eq_neg_divergence (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    deltaOne g α x = -divergenceG g (raiseForm g α) x := by
  let X := raiseForm g α
  have hX : MDiffAt (T% fun y => X y) x :=
    X.contMDiff.mdifferentiableAt (by simp)
  change deltaOne g α x = -divergenceG g X x
  have hi : x ∈ I.interior M := BoundarylessManifold.isInteriorPoint
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x j x) =
        if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) :=
      ⟨fun hz => (Nat.not_lt_zero i.val) (by simpa only [hz] using i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [deltaOne, divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X hi,
    divergence_eq, ← LeviCivita_eq_leviCivitaConnectionOfMetric,
    trace_eq_ortho_sum g x _ (fun i => smoothOrthoFrame g x i x)
      hB, ← metricFlat_raiseForm g α]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact cotangentCov_metricDuality g hX _ _

omit [SigmaCompactSpace M] in
/-- The smooth scalar codifferential supplies the exact degree-one Hodge term. -/
theorem deltaOne_smooth_realization (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) :
    ∃ f : C^∞⟮I, M; ℝ⟯, (∀ x, f x = deltaOne g α x) ∧
      ∀ x, hodgeHeat g α x =
        -(asCovector (dFunction f) x + deltaTwo g (DifferentialForm.exteriorDerivative α) x) := by
  let f : C^∞⟮I, M; ℝ⟯ := ⟨fun x => -divergenceG g (raiseForm g α) x,
    (divergence_g_contMDiff g (raiseForm g α)).neg⟩
  have hf (x : M) : f x = deltaOne g α x := (deltaOne_eq_neg_divergence g α x).symm
  refine ⟨f, hf, ?_⟩
  intro x
  rw [hodgeHeat, asCovector_dFunction]
  have heq : (f : M → ℝ) = deltaOne g α := funext hf
  rw [heq]

/-- Physical adjointness for the exterior derivative of a compactly supported scalar. -/
theorem integral_covectorPair_dFunction_eq (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1)
    (hf : HasCompactSupport (f : M → ℝ)) :
    (∫ x, covectorPair g x (asCovector (dFunction f) x) (asCovector α x)
      ∂(riemannianVolumeMeasure I M g)) =
      ∫ x, f x * deltaOne g α x ∂(riemannianVolumeMeasure I M g) := by
  let X := raiseForm g α
  let Y := smoothSmul (I := I) f f.contMDiff X
  let μ := riemannianVolumeMeasure I M g
  have hY : HasCompactSupport Y := by
    apply HasCompactSupport.of_support_subset_isCompact (K := tsupport (f : M → ℝ)) hf
    intro x hx
    apply subset_tsupport
    intro h
    apply hx
    change f x • X x = 0
    rw [h, zero_smul]
  have hAct : Integrable (tangentSectionAction (I := I) X f) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (tangentSectionAction_contMDiff X f.contMDiff).continuous
      (hf.mono' ((subset_tsupport _).trans (tsupport_tangentSectionAction_subset_right X f)))
  have hMul : Integrable (fun x => f x * divergenceG g X x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (f.contMDiff.continuous.mul (divergence_g_contMDiff g X).continuous) hf.mul_right
  have hzero := integral_divergence_eq_zero_of_hasCompactSupport (I := I) g Y hY
  change ∫ x, divergenceG g Y x ∂μ = 0 at hzero
  simp only [Y, divergence_g_smoothSmul, integral_add hMul hAct] at hzero
  have hleft : (fun x => covectorPair g x (asCovector (dFunction f) x) (asCovector α x)) =
      tangentSectionAction (I := I) X f := by
    funext x
    rw [covectorPair, asCovector_dFunction]
    rfl
  have hright : (fun x => f x * deltaOne g α x) = fun x => -(f x * divergenceG g X x) := by
    funext x
    rw [deltaOne_eq_neg_divergence, mul_neg]
  rw [hleft, hright, integral_neg]
  exact eq_neg_of_add_eq_zero_right hzero

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [BoundarylessManifold I M]

/-- The actual degree-two contraction maps the zero two-form to the zero covector. -/
theorem deltaTwo_zero (g : SmoothRiemannianMetric I M) (x : M) :
    deltaTwo g (0 : DifferentialForm I M 2) x = 0 := by
  let D := alternatingCovariantDerivative 2 (LeviCivita g)
  have hD : D.toFun (fun y => (0 : DifferentialForm I M 2) y) = 0 := by
    change D (0 : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) = 0
    exact D.zero
  unfold deltaTwo
  change -(∑ i : Fin (Module.finrank ℝ E), _) = 0
  simp only [show alternatingCovariantDerivative 2 (LeviCivita g) = D from rfl, hD]
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)
  change -(∑ i : Fin (Module.finrank ℝ E), e.symm
    ((ContinuousAlternatingMap.curryLeft (0 : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))
      (smoothOrthoFrame g x i x))) = 0
  rw [Finset.sum_eq_zero, neg_zero]
  intro i _
  ext v
  rfl

variable [I.Boundaryless]

/-- Degree-one codifferentiation of a scalar differential is negative div-grad. -/
theorem deltaOne_dFunction (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    deltaOne g (dFunction f) x = -ΔG g f x := by
  have h : raiseForm g (dFunction f) = gradG g f := by
    apply ContMDiffSection.ext
    intro y
    change metricSharp g y (asCovector (dFunction f) y).toLinearMap = gradFun g f y
    rw [asCovector_dFunction, gradFun_def]
    rfl
  rw [deltaOne_eq_neg_divergence, h, Δ_g_def]

/-- Exact scalar differentials intertwine the scalar and covector heat expressions. -/
theorem exactCompatibility (g : SmoothRiemannianMetric I M) : ExactCompatibility g := by
  intro f x
  rw [hodgeHeat, show DifferentialForm.exteriorDerivative (dFunction f) = 0 from
    DifferentialForm.exteriorDerivative_sq (DifferentialForm.ofFunctionMap f)]
  rw [deltaTwo_zero, add_zero]
  have h : deltaOne g (dFunction f) = fun y => -ΔG g f y := funext (deltaOne_dFunction g f)
  rw [h, mvfderiv_fun_neg, neg_neg]

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private abbrev Alt (k : ℕ) (x : M) := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ

private def nablaTwo (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2) (x : M) :
    TangentSpace I x →L[ℝ] Alt (I := I) 2 x :=
  (alternatingCovariantDerivative 2 (LeviCivita g)).toFun (fun y => β y) x

private def derivativeCurried (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] Alt (I := I) 1 x :=
  (ContinuousAlternatingMap.curryLeftLI (n := 1)).toContinuousLinearMap.comp (nablaTwo g β x)

private def traceTwo (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2)
    (p x : M) : Alt (I := I) 1 x :=
  -∑ i : Fin (Module.finrank ℝ E),
    derivativeCurried g β x (smoothOrthoFrame g p i x) (smoothOrthoFrame g p i x)

private theorem nablaTwo_contMDiff (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))) ∞
      (fun x => ⟨x, nablaTwo g β x⟩ : M → TotalSpace
        (E →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) (fun x => TangentSpace I x →L[ℝ] Alt (I := I) 2 x)) := by
  let D := alternatingCovariantDerivative 2 (LeviCivita g)
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := inferInstance
  exact contMDiffOn_univ.mp (hD.contMDiff.contMDiff β.contMDiff.contMDiffOn)

private theorem traceTwo_fixed_contMDiff
    (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2) (p : M) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun x => ⟨x, traceTwo g β p x⟩ : M → TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
        (fun x => Alt (I := I) 1 x)) := by
  let summand (i : Fin (Module.finrank ℝ E)) : DifferentialForm I M 1 := by
    let B := smoothOrthoFrame g p i
    let : NeZero (Module.finrank ℝ E) :=
      ⟨fun hz => (Nat.not_lt_zero i.val) (by simpa only [hz] using i.isLt)⟩
    have hB := smoothOrthoFrame_smooth g p i
    have h := (nablaTwo_contMDiff g β).clm_bundle_apply hB
    have hs : IsManifold I (∞ + 1) M := ‹IsManifold I ∞ M›
    have hc := ContinuousAlternatingMap.contMDiffOn_curryLeft
      (I := I) (F := E) (V := (TangentSpace I : M → Type _)) (m := 1) (W := Set.univ)
      (totalSpaceTopology := (inferInstance :
        TopologicalSpace (TotalSpace E (TangentSpace I : M → Type _))))
      (fiberBundle := TangentSpace.fiberBundle (I := I) (M := M))
      (vectorBundle := TangentSpace.vectorBundle (I := I) (M := M))
      (smoothVectorBundle := TangentBundle.contMDiffVectorBundle (I := I) (M := M))
      (fun x => nablaTwo g β x (B x)) h.contMDiffOn
    let A := Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)
    have hcurried : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ))) ∞
        (fun x => (⟨x, derivativeCurried g β x (B x)⟩ :
          TotalSpace (E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)) (fun y => TangentSpace I y →L[ℝ] A y))) :=
      contMDiffOn_univ.mp hc
    have hcb := hcurried.clm_bundle_apply hB
    exact ⟨fun x => derivativeCurried g β x (B x) (B x), hcb⟩
  let σ : DifferentialForm I M 1 := -(∑ i, summand i)
  have he (x : M) : σ x = traceTwo g β p x := by
    have hsum (s : Finset (Fin (Module.finrank ℝ E))) :
        (∑ i ∈ s, summand i) x = ∑ i ∈ s, summand i x := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.sum_insert, hi, ih]
    simp only [σ, traceTwo, DifferentialForm.neg_apply, neg_one_smul, hsum]
    rfl
  simpa only [← he] using σ.contMDiff

private theorem traceTwo_eq_fixed (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 2) (p x : M)
    (hx : x ∈ smoothOrthoFrameNeighborhood (I := I) p) :
    traceTwo g β x x = traceTwo g β p x := by
  classical
  have hbase := smoothOrthoFrameNeighborhood_subset_baseSet (I := I) (M := M) p hx
  have h₀ (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x j x) =
        if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) :=
      ⟨fun hz => (Nat.not_lt_zero i.val) (by simpa only [hz] using i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hp (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (smoothOrthoFrame g p i x) (smoothOrthoFrame g p j x) =
        if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) :=
      ⟨fun hz => (Nat.not_lt_zero i.val) (by simpa only [hz] using i.isLt)⟩
    exact smoothOrthoFrame_orthonormal g p hx i j
  have ha := orthonormal_basis_bilin_trace_chartα g p hbase (derivativeCurried g β x)
    (fun i => smoothOrthoFrame g x i x) h₀
  have hb := orthonormal_basis_bilin_trace_chartα g p hbase (derivativeCurried g β x)
    (fun i => smoothOrthoFrame g p i x) hp
  exact congrArg Neg.neg (ha.trans hb.symm)

/-- The negative derivative trace of a smooth two-form has a smooth one-form realization. -/
theorem deltaTwo_smooth_realization (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 2) :
    ∃ γ : DifferentialForm I M 1, ∀ x, asCovector γ x = deltaTwo g β x := by
  let γ : DifferentialForm I M 1 := ⟨fun x => traceTwo g β x x, by
    intro p
    refine (traceTwo_fixed_contMDiff g β p p).congr_of_eventuallyEq ?_
    filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) p] with x hx
    rw [traceTwo_eq_fixed g β p x hx]⟩
  refine ⟨γ, fun x => ?_⟩
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)
  let value (i : Fin (Module.finrank ℝ E)) : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
    derivativeCurried g β x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x)
  change e.symm (-∑ i, value i) = -(∑ i, e.symm (value i))
  exact (map_neg e.symm _).trans (congrArg Neg.neg (map_sum e.symm value Finset.univ))

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Contracting a smooth two-form with a smooth tangent section gives a smooth one-form. -/
def contractTwoForm (β : DifferentialForm I M 2)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : DifferentialForm I M 1 := by
  have hM : IsManifold I (∞ + 1) M := ‹IsManifold I ∞ M›
  have hc := ContinuousAlternatingMap.contMDiffOn_curryLeft
    (I := I) (F := E) (V := (TangentSpace I : M → Type _)) (m := 1) (W := Set.univ)
    (totalSpaceTopology := (inferInstance :
      TopologicalSpace (TotalSpace E (TangentSpace I : M → Type _))))
    (fiberBundle := TangentSpace.fiberBundle (I := I) (M := M))
    (vectorBundle := TangentSpace.vectorBundle (I := I) (M := M))
    (smoothVectorBundle := TangentBundle.contMDiffVectorBundle (I := I) (M := M))
    (fun x => β x) β.contMDiff.contMDiffOn
  let A := Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)
  let L (x : M) : TangentSpace I x →L[ℝ] A x := (β x).curryLeft
  have hcurried : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ))) ∞
      (fun x => (⟨x, L x⟩ :
        TotalSpace (E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)) (fun y => TangentSpace I y →L[ℝ] A y))) :=
    contMDiffOn_univ.mp hc
  have h := hcurried.clm_bundle_apply (E₂ := A) X.contMDiff
  exact ⟨fun x => L x (X x), h⟩

/-- Evaluation of the contraction on the actual tangent fiber. -/
theorem asCovector_contractTwoForm (β : DifferentialForm I M 2)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    asCovector (contractTwoForm β X) x v = β x ![X x, v] := by
  rw [asCovector_apply]
  have h := ContinuousAlternatingMap.curryLeft_apply_apply
    (β x) (X x) (fun _ : Fin 1 => v)
  have hv : Matrix.vecCons (X x) (fun _ : Fin 1 => v) = ![X x, v] := by
    funext i
    fin_cases i <;> rfl
  exact h.trans (congrArg (fun u => β x u) hv)

variable [FiniteDimensional ℝ E]

/-- The flux is the metric dual to the two-form with the raised test in the second slot. -/
def twoFormAdjointFlux (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  -raiseForm g (contractTwoForm β (raiseForm g α))

/-- The sign of the flux fixes the sign of the formal adjoint. -/
theorem inner_twoFormAdjointFlux (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2)
    (x : M) (v : TangentSpace I x) :
    g.inner x (twoFormAdjointFlux g α β x) v = β x ![v, raiseForm g α x] := by
  change g.inner x (-raiseForm g (contractTwoForm β (raiseForm g α)) x) v = _
  rw [map_neg, neg_apply]
  change -metricFlat g (fun y => raiseForm g (contractTwoForm β (raiseForm g α)) y) x v = _
  rw [metricFlat_raiseForm, asCovector_contractTwoForm]
  have hs := (β x).map_swap (v := ![v, raiseForm g α x]) (i := 0) (j := 1) (by decide)
  have hp : ![v, raiseForm g α x] ∘ Equiv.swap (0 : Fin 2) 1 = ![raiseForm g α x, v] := by
    funext i
    fin_cases i <;> simp
  rw [hp] at hs
  exact (congrArg Neg.neg hs).trans (neg_neg _)

/-- The flux is supported in the support of the actual one-form test. -/
theorem twoFormAdjointFlux_hasCompactSupport [T2Space M] (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2)
    (hα : IsCompact (closure {x : M | asCovector α x ≠ 0})) :
    HasCompactSupport (twoFormAdjointFlux g α β) := by
  refine HasCompactSupport.of_support_subset_isCompact hα ?_
  intro x hx
  apply subset_closure
  by_contra h
  have hzero : asCovector α x = 0 := not_ne_iff.mp h
  have hX : raiseForm g α x = 0 := by
    change metricSharp g x (asCovector α x).toLinearMap = 0
    rw [hzero, metricSharp_def]
    simp
  have hcontract : asCovector (contractTwoForm β (raiseForm g α)) x = 0 := by
    ext v
    rw [asCovector_contractTwoForm, hX]
    exact (β x).map_coord_zero (0 : Fin 2) (by rfl)
  apply hx
  change -metricSharp g x (asCovector (contractTwoForm β (raiseForm g α)) x).toLinearMap = 0
  rw [hcontract, metricSharp_def]
  simp

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The centered orthonormal frame computes the physical covector pairing in all ranks. -/
theorem covectorPair_eq_sum (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    covectorPair g x a b =
      ∑ i : Fin (Module.finrank ℝ E),
        a (smoothOrthoFrame g x i x) * b (smoothOrthoFrame g x i x) := by
  classical
  let B := smoothOrthoFrameBasis g x
  let v := metricSharp g x b.toLinearMap
  have horth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [B, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  have hrepr (i : Fin (Module.finrank ℝ E)) : B.repr v i = b (B i) := by
    have h : g.inner x v (B i) = B.repr v i := by
      rw [g.symm x v (B i)]
      conv_lhs => rw [← B.sum_repr v]
      rw [map_sum]
      have hterm (j : Fin (Module.finrank ℝ E)) :
          g.inner x (B i) (B.repr v j • B j) =
            B.repr v j * (if i = j then 1 else 0) := by
        rw [map_smul, smul_eq_mul, horth]
      simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact h.symm.trans (inner_metricSharp g x b.toLinearMap (B i))
  change a v = _
  conv_lhs => rw [← B.sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [B, map_smul, smul_eq_mul, hrepr, mul_comm]

/-- Evaluating the inverse metric twice on a covector gives a nonnegative square norm. -/
theorem covectorPair_self_nonneg (g : SmoothRiemannianMetric I M) (x : M)
    (a : Covector (I := I) x) : 0 ≤ covectorPair g x a a := by
  rw [covectorPair_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

variable [T2Space M] [BoundarylessManifold I M]

/-- The genuine connection energy controls the degree-two exterior norm and degree-one trace. -/
theorem connectionControlsFormEnergy (g : SmoothRiemannianMetric I M) :
    ConnectionControlsFormEnergy g := by
  classical
  intro α x
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let A := fun i j => (cotangentCov (LeviCivita g)).toFun (asCovector α) x (B i) (B j)
  have hE : connectionEnergy g α x = ∑ i, ∑ j, (A i j)^2 := by
    unfold connectionEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covectorPair_eq_sum]
    exact Finset.sum_congr rfl fun j _ => (pow_two (A i j)).symm
  have hd (i j : Fin (Module.finrank ℝ E)) :
      DifferentialForm.exteriorDerivative α x ![B i, B j] = A i j - A j i :=
    exteriorDerivative_apply_eq_cotangentCov_sub g α x (B i) (B j)
  constructor
  · change (1 / 2 : ℝ) * (∑ i, ∑ j,
      DifferentialForm.exteriorDerivative α x ![B i, B j] *
      DifferentialForm.exteriorDerivative α x ![B i, B j]) ≤ 2 * connectionEnergy g α x
    rw [hE]
    simp only [hd]
    have hpair (i j : Fin (Module.finrank ℝ E)) :
        (A i j - A j i) * (A i j - A j i) ≤ 2 * (A i j)^2 + 2 * (A j i)^2 := by
      nlinarith [sq_nonneg (A i j + A j i)]
    calc
      _ ≤ (1 / 2 : ℝ) * (∑ i, ∑ j, (2 * (A i j)^2 + 2 * (A j i)^2)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j) (by norm_num)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [show (∑ i, ∑ j, (A j i)^2) = ∑ i, ∑ j, (A i j)^2 from Finset.sum_comm]
        ring
  · change (-∑ i, A i i)^2 ≤ _
    rw [neg_sq, hE]
    have hD : (∑ i, (A i i)^2) ≤ ∑ i, ∑ j, (A i j)^2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
    calc
      _ ≤ (Module.finrank ℝ E : ℝ) * ∑ i, (A i i)^2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => A i i))
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The degree-two trace, evaluated on a test vector, contracts slots one and two. -/
theorem deltaTwo_apply (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2)
    (x : M) (w : TangentSpace I x) :
    deltaTwo g β x w = -∑ i : Fin (Module.finrank ℝ E),
      (alternatingCovariantDerivative 2 (LeviCivita g)).toFun (fun y => β y) x
        (smoothOrthoFrame g x i x) ![smoothOrthoFrame g x i x, w] := by
  let D := alternatingCovariantDerivative 2 (LeviCivita g)
  let F := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)
  let value := fun i => e.symm ((D.toFun (fun y => β y) x (F i)).curryLeft (F i))
  change (-(∑ i, value i)) w = _
  rw [neg_apply]
  congr 1
  change (ContinuousLinearMap.apply ℝ ℝ w) (∑ i, value i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ContinuousAlternatingMap.curryLeft_apply_apply
    (D.toFun (fun y => β y) x (F i)) (F i) (fun _ : Fin 1 => w)
  have hv : Matrix.vecCons (F i) (fun _ : Fin 1 => w) = ![F i, w] := by
    funext j
    fin_cases j <;> rfl
  exact h.trans (congrArg (fun z => D.toFun (fun y => β y) x (F i) z) hv)

private theorem matrixVecTwo_update_zero {V : Type*} (a b c : V) :
    Function.update (![a, b] : Fin 2 → V) 0 c = ![c, b] := by
  funext i
  fin_cases i <;> rfl

private theorem matrixVecTwo_update_one {V : Type*} (a b c : V) :
    Function.update (![a, b] : Fin 2 → V) 1 c = ![a, c] := by
  funext i
  fin_cases i <;> rfl

private theorem alternatingDerivative_two_update (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 2) (Y : Fin 2 → (y : M) → TangentSpace I y)
    (x : M) (hY : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) y (Y i y)) x)
    (w : TangentSpace I x) :
    (alternatingCovariantDerivative 2 (LeviCivita g)).toFun (fun y => β y) x w
        (fun i => Y i x) =
      mvfderiv I (fun y => β y (fun i => Y i y)) x w -
        ∑ i, β x (Function.update (fun j => Y j x) i ((LeviCivita g).toFun (Y i) x w)) := by
  let A := Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, β y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) A)) x :=
    (β.contMDiff x).mdifferentiableAt (by simp)
  rw [alternatingCovariantDerivative_eq_alternating (I := I) 2 (LeviCivita g)]
  refine @CovariantDerivative.alternating_apply_of_mdifferentiableAt
    E _ _ _ H _ I M _ _ _ _ E _ _ _ (TangentSpace I)
    (inferInstance : TopologicalSpace (TotalSpace E (TangentSpace I : M → Type _)))
    Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
    (TangentSpace.fiberBundle (I := I) (M := M))
    (TangentSpace.vectorBundle (I := I) (M := M))
    (TangentBundle.contMDiffVectorBundle (I := I) (M := M))
    (LeviCivita g) 2 (fun y => β y) Y x hβ hY w

/-- The covariant derivative of a two-form obeys the differentiated pairing rule. -/
theorem alternatingDerivative_two_apply (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 2) (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (w : TangentSpace I x) :
    (alternatingCovariantDerivative 2 (LeviCivita g)).toFun (fun y => β y) x w ![U x, V x] =
      mvfderiv I (fun y => β y ![U y, V y]) x w -
        β x ![(LeviCivita g).toFun (fun y => U y) x w, V x] -
        β x ![U x, (LeviCivita g).toFun (fun y => V y) x w] := by
  let Y : Fin 2 → (y : M) → TangentSpace I y := fun i y => ![U y, V y] i
  have hY (i : Fin 2) : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) y (Y i y)) x := by
    fin_cases i
    · exact U.contMDiff.mdifferentiableAt (by simp)
    · exact V.contMDiff.mdifferentiableAt (by simp)
  have h := alternatingDerivative_two_update g β Y x hY w
  change (alternatingCovariantDerivative 2 (LeviCivita g)).toFun (fun y => β y) x w ![U x, V x] =
    mvfderiv I (fun y => β y ![U y, V y]) x w -
    ∑ i, β x (Function.update ![U x, V x] i ((LeviCivita g).toFun (Y i) x w)) at h
  rw [Fin.sum_univ_two, matrixVecTwo_update_zero, matrixVecTwo_update_one] at h
  have h₀ : Y 0 = (fun y => U y) := rfl
  have h₁ : Y 1 = (fun y => V y) := rfl
  simp only [h₀, h₁, sub_add_eq_sub_sub] at h
  exact h

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] [BoundarylessManifold I M] in
private theorem covectorPair_flip (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) : covectorPair g x a b = covectorPair g x b a := by
  simp only [covectorPair_eq_sum, mul_comm]

private theorem divergenceG_eq_centered_trace (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceG g Z x = ∑ i : Fin (Module.finrank ℝ E),
      g.inner x ((LeviCivita g).toFun (fun y => Z y) x (smoothOrthoFrame g x i x))
        (smoothOrthoFrame g x i x) := by
  have hi : x ∈ I.interior M := BoundarylessManifold.isInteriorPoint
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x j x) =
        if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g Z hi,
    divergence_eq, ← LeviCivita_eq_leviCivitaConnectionOfMetric,
    trace_eq_ortho_sum g x _ (fun i => smoothOrthoFrame g x i x) hB]
  rfl

private theorem inner_covariant_flux (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (w : TangentSpace I x) :
    g.inner x ((LeviCivita g).toFun (fun y => twoFormAdjointFlux g α β y) x w) (U x) =
      (alternatingCovariantDerivative 2 (LeviCivita g)).toFun (fun y => β y) x w
        ![U x, raiseForm g α x] +
      β x ![U x, (LeviCivita g).toFun (fun y => raiseForm g α y) x w] := by
  let X := raiseForm g α
  let Z := twoFormAdjointFlux g α β
  have hd := alternatingDerivative_two_apply g β U X x w
  have hflux : (fun y => g.inner y (Z y) (U y)) = fun y => β y ![U y, X y] :=
    funext fun y => inner_twoFormAdjointFlux g α β y (U y)
  have hmetric := (LeviCivita_isMetricCompatible g)
    (Z.contMDiff.mdifferentiableAt (x := x) (by simp))
    (U.contMDiff.mdifferentiableAt (x := x) (by simp)) (Set.mem_univ x) w
  change mvfderiv I (fun y => g.inner y (Z y) (U y)) x w = _ at hmetric
  rw [hflux, inner_twoFormAdjointFlux] at hmetric
  change _ = _ at hd
  linarith

private theorem twoFormPair_eq_covariant_sum (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2) (x : M) :
    twoFormPair g x (DifferentialForm.exteriorDerivative α) β =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((cotangentCov (LeviCivita g)).toFun (asCovector α) x
          (smoothOrthoFrame g x i x) (smoothOrthoFrame g x j x)) *
          β x ![smoothOrthoFrame g x i x, smoothOrthoFrame g x j x] := by
  classical
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let a := fun i j => ((cotangentCov (LeviCivita g)).toFun (asCovector α) x (B i)) (B j)
  let b := fun i j => β x ![B i, B j]
  have hd (i j : Fin (Module.finrank ℝ E)) :
      DifferentialForm.exteriorDerivative α x ![B i, B j] = a i j - a j i :=
    exteriorDerivative_apply_eq_cotangentCov_sub g α x (B i) (B j)
  have hs (i j : Fin (Module.finrank ℝ E)) : b j i = -b i j := by
    have hswap := (β x).map_swap (v := ![B i, B j]) (i := 0) (j := 1) (by decide)
    have hp : ![B i, B j] ∘ Equiv.swap (0 : Fin 2) 1 = ![B j, B i] := by
      funext k
      fin_cases k <;> simp
    rw [hp] at hswap
    exact hswap
  have hsum : (∑ i, ∑ j, a j i * b i j) = -(∑ i, ∑ j, a i j * b i j) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hs, mul_neg]
  change (1 / 2 : ℝ) * (∑ i, ∑ j,
    DifferentialForm.exteriorDerivative α x ![B i, B j] * b i j) = _
  simp only [hd, sub_mul, Finset.sum_sub_distrib, hsum]
  change _ = ∑ i, ∑ j, a i j * b i j
  ring

private theorem covectorPair_covariantSum (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      β x ![smoothOrthoFrame g x i x, (LeviCivita g).toFun (fun y => raiseForm g α y) x
        (smoothOrthoFrame g x i x)]) =
      twoFormPair g x (DifferentialForm.exteriorDerivative α) β := by
  rw [twoFormPair_eq_covariant_sum]
  let B := smoothOrthoFrameBasis g x
  have hb (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [B, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  have hrepr (v : TangentSpace I x) (j : Fin (Module.finrank ℝ E)) :
      B.repr v j = g.inner x v (B j) := by
    rw [g.symm x v (B j)]
    conv_rhs => rw [← B.sum_repr v]
    rw [map_sum]
    have hterm (k : Fin (Module.finrank ℝ E)) :
        g.inner x (B j) (B.repr v k • B k) = B.repr v k * (if j = k then 1 else 0) := by
      rw [map_smul, smul_eq_mul, hb]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hX : MDiffAt (T% fun y => raiseForm g α y) x :=
    (raiseForm g α).contMDiff.mdifferentiableAt (by simp)
  refine Finset.sum_congr rfl fun i _ => ?_
  let U := smoothOrthoFrame g x i x
  let W := (LeviCivita g).toFun (fun y => raiseForm g α y) x U
  have hlin : ∃ L : Covector (I := I) x, ∀ v, L v = β x ![U, v] := by
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm ((β x).curryLeft U)
    refine ⟨L, fun v => ?_⟩
    have h := ContinuousAlternatingMap.curryLeft_apply_apply (β x) U (fun _ : Fin 1 => v)
    have hv : Matrix.vecCons U (fun _ : Fin 1 => v) = ![U, v] := by
      funext j
      fin_cases j <;> rfl
    exact h.trans (congrArg (fun z => β x z) hv)
  obtain ⟨L, hL⟩ := hlin
  change β x ![U, W] = _
  rw [← hL]
  conv_lhs => rw [← B.sum_repr W]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, hrepr, hL, smoothOrthoFrameBasis_apply]
  rw [← cotangentCov_metricDuality g hX, metricFlat_raiseForm]

/-- Pointwise divergence of the genuine degree-two adjoint flux. -/
theorem divergence_twoFormAdjointFlux (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2) (x : M) :
    divergenceG g (twoFormAdjointFlux g α β) x =
      twoFormPair g x (DifferentialForm.exteriorDerivative α) β -
        covectorPair g x (asCovector α x) (deltaTwo g β x) := by
  let X := raiseForm g α
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let D := alternatingCovariantDerivative 2 (LeviCivita g)
  have hterm (i : Fin (Module.finrank ℝ E)) :
      g.inner x ((LeviCivita g).toFun (fun y => twoFormAdjointFlux g α β y) x (B i)) (B i) =
        D.toFun (fun y => β y) x (B i) ![B i, X x] +
          β x ![B i, (LeviCivita g).toFun (fun y => X y) x (B i)] := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    let U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩
    exact inner_covariant_flux g α β U x (B i)
  rw [divergenceG_eq_centered_trace]
  change (∑ i, g.inner x
    ((LeviCivita g).toFun (fun y => twoFormAdjointFlux g α β y) x (B i)) (B i)) = _
  simp only [hterm, Finset.sum_add_distrib]
  change (∑ i, D.toFun (fun y => β y) x (B i) ![B i, X x]) +
    (∑ i, β x ![B i, (LeviCivita g).toFun (fun y => X y) x (B i)]) = _
  rw [show (∑ i, β x ![B i, (LeviCivita g).toFun (fun y => X y) x (B i)]) =
    twoFormPair g x (DifferentialForm.exteriorDerivative α) β from
      covectorPair_covariantSum g α β x]
  rw [covectorPair_flip g x (asCovector α x)]
  change _ = _ - deltaTwo g β x (X x)
  rw [deltaTwo_apply]
  ring

variable [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem covectorPair_forms_contMDiff (g : SmoothRiemannianMetric I M)
    (α γ : DifferentialForm I M 1) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => covectorPair g x (asCovector α x) (asCovector γ x)) := by
  let X := raiseForm g γ
  have hval : ContMDiff I (I.prod 𝓘(ℝ)) ∞
      (fun x => (⟨x, asCovector α x (X x)⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    (asCovector_contMDiff α).clm_bundle_apply X.contMDiff
  intro x
  exact (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp (hval x)

/-- The physical adjoint in degrees one and two, with integrability before integration by parts. -/
theorem integral_twoFormPair_exteriorDerivative_eq (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2)
    (hα : IsCompact (closure {x : M | asCovector α x ≠ 0})) :
    (∫ x, twoFormPair g x (DifferentialForm.exteriorDerivative α) β
      ∂(riemannianVolumeMeasure I M g)) =
      ∫ x, covectorPair g x (asCovector α x) (deltaTwo g β x)
        ∂(riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let Z := twoFormAdjointFlux g α β
  let A := fun x => twoFormPair g x (DifferentialForm.exteriorDerivative α) β
  let C := fun x => covectorPair g x (asCovector α x) (deltaTwo g β x)
  have hZ : HasCompactSupport Z := twoFormAdjointFlux_hasCompactSupport g α β hα
  have hdiv : Integrable (divergenceG g Z) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (divergence_g_contMDiff g Z).continuous (hasCompactSupport_divergence_g g hZ)
  obtain ⟨γ, hγ⟩ := deltaTwo_smooth_realization g β
  have hC : Continuous C := by
    have he : C = fun x => covectorPair g x (asCovector α x) (asCovector γ x) := by
      funext x
      rw [hγ]
    rw [he]
    exact (covectorPair_forms_contMDiff g α γ).continuous
  have hCs : HasCompactSupport C := by
    refine HasCompactSupport.of_support_subset_isCompact hα ?_
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    change covectorPair g x (asCovector α x) (deltaTwo g β x) = 0
    simp [covectorPair, hz]
  have hCi : Integrable C μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hC hCs
  have hAdd : A = fun x => divergenceG g Z x + C x := by
    funext x
    have h := divergence_twoFormAdjointFlux g α β x
    change divergenceG g Z x = A x - C x at h
    linarith
  have hAi : Integrable A μ := hAdd ▸ hdiv.add hCi
  have hdiff : (fun x => divergenceG g Z x) = fun x => A x - C x :=
    funext (divergence_twoFormAdjointFlux g α β)
  have hzero : (∫ x, divergenceG g Z x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport g Z hZ
  rw [hdiff, integral_sub hAi hCi] at hzero
  exact sub_eq_zero.mp hzero

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The curvature trace on a covector contracts to the negative Ricci endomorphism. -/
theorem trace_covector_riemannOp (g : SmoothRiemannianMetric I M) (x : M)
    (θ : Covector (I := I) x) (w : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E), θ (riemannOp (LeviCivita g) x
      (smoothOrthoFrame g x i x) w (smoothOrthoFrame g x i x))) =
      -θ (ricciSharp g x w) := by
  classical
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let R := fun i => riemannOp (LeviCivita g) x (B i) w (B i)
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have htrace : (∑ i, R i) = -ricciSharp g x w := by
    apply SmoothRiemannianMetric.eq_of_inner_eq (I := I) g
    intro z
    rw [map_sum, sum_apply, map_neg, neg_apply, inner_ricciSharp]
    rw [ricciTensor_eq_orthonormal_trace (I := I) g x w z B hB, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := riemannOp_metric_skew (I := I) g x (B i) w (B i) z
    change g.inner x (R i) z +
      g.inner x (B i) (riemannOp (LeviCivita g) x (B i) w z) = 0 at h
    rw [g.symm x (B i) _] at h
    linarith
  change (∑ i, θ (R i)) = _
  rw [← map_sum θ, htrace, map_neg]

/-- Smooth sections of the tangent bundle for the fixed model. -/
abbrev SmoothTangent (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- The iterated one-form derivative with its direction-slot correction. -/
def covectorHessian (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (X Y : SmoothTangent I M) (x : M) : Covector (I := I) x :=
  let D := cotangentCov (LeviCivita g)
  D.toFun (fun y => D.toFun (asCovector α) y (Y y)) x (X x) -
    D.toFun (asCovector α) x ((LeviCivita g).toFun (fun y => Y y) x (X x))

/-- Antisymmetrizing the corrected derivative acts with the cotangent curvature sign. -/
theorem covectorHessian_sub_swap (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (X Y Z : SmoothTangent I M) (x : M) :
    covectorHessian g α X Y x (Z x) - covectorHessian g α Y X x (Z x) =
      -asCovector α x (riemannOp (LeviCivita g) x (X x) (Y x) (Z x)) := by
  let C := LeviCivita g
  let D := cotangentCov C
  have h := ricci_identity_oneForm C X.contMDiff Y.contMDiff Z.contMDiff
    (asCovector_contMDiff α) x
  have hX : MDiffAt (T% fun b => X b) x := (X.contMDiff x).mdifferentiableAt (by simp)
  have hY : MDiffAt (T% fun b => Y b) x := (Y.contMDiff x).mdifferentiableAt (by simp)
  have ht := C.torsion_apply hX hY
  rw [show C.torsion = 0 from LeviCivita_torsion_eq_zero (I := I) g] at ht
  change 0 = C.toFun (fun b => Y b) x (X x) - C.toFun (fun b => X b) x (Y x) -
    VectorField.mlieBracket I (fun b => X b) (fun b => Y b) x at ht
  have hbracket : VectorField.mlieBracket I (fun b => X b) (fun b => Y b) x =
      C.toFun (fun b => Y b) x (X x) - C.toFun (fun b => X b) x (Y x) :=
    (sub_eq_zero.mp ht.symm).symm
  change D.toFun (fun b => D.toFun (asCovector α) b (Y b)) x (X x) (Z x) -
    D.toFun (fun b => D.toFun (asCovector α) b (X b)) x (Y x) (Z x) -
    D.toFun (asCovector α) x (VectorField.mlieBracket I (fun b => X b) (fun b => Y b) x) (Z x) =
    -asCovector α x (riemannSec C (fun b => X b) (fun b => Y b) (fun b => Z b) x) at h
  rw [hbracket, map_sub, sub_apply, ← riemannOp_apply_smooth C X.contMDiff
    Y.contMDiff Z.contMDiff] at h
  unfold covectorHessian
  simp only [sub_apply]
  change _ - D.toFun (asCovector α) x (C.toFun (fun b => Y b) x (X x)) (Z x) -
    (_ - D.toFun (asCovector α) x (C.toFun (fun b => X b) x (Y x)) (Z x)) = _
  linarith

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Filter Manifold
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- A centered orthonormal frame with the actual global smooth extensions. -/
def hodgeFrame (g : SmoothRiemannianMetric I M) (p : M) (i : Fin (Module.finrank ℝ E)) :
    SmoothTangent I M := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact ⟨smoothOrthoFrame g p i, smoothOrthoFrame_smooth g p i⟩

private theorem sum_moving_frame_correction_zero (g : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∑ i : Fin (Module.finrank ℝ E),
      (A ((LeviCivita g).toFun (smoothOrthoFrame g x i) x w) (smoothOrthoFrame g x i x) +
      A (smoothOrthoFrame g x i x) ((LeviCivita g).toFun (smoothOrthoFrame g x i) x w))) = 0 := by
  classical
  let B := smoothOrthoFrameBasis g x
  let U := fun i : Fin (Module.finrank ℝ E) => (LeviCivita g).toFun (smoothOrthoFrame g x i) x w
  let c := fun i j => B.repr (U i) j
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [B, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  have hcoeff (i j : Fin (Module.finrank ℝ E)) : c i j = g.inner x (U i) (B j) := by
    rw [g.symm x (U i) (B j)]
    conv_rhs => rw [← B.sum_repr (U i)]
    rw [map_sum]
    have hterm (k : Fin (Module.finrank ℝ E)) :
        g.inner x (B j) (c i k • B k) = c i k * (if j = k then 1 else 0) := by
      rw [map_smul, smul_eq_mul, hB]
    change c i j = ∑ k, g.inner x (B j) (c i k • B k)
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hskew (i j : Fin (Module.finrank ℝ E)) : c i j = -c j i := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    rw [hcoeff, hcoeff, g.symm x (U j) (B i)]
    simpa only [B, U, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_cov_skew g x i j w
  have hleft (i : Fin (Module.finrank ℝ E)) :
      A (U i) (B i) = ∑ j, c i j * A (B j) (B i) := by
    conv_lhs => rw [← B.sum_repr (U i)]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul]
  have hright (i : Fin (Module.finrank ℝ E)) :
      A (B i) (U i) = ∑ j, c i j * A (B i) (B j) := by
    conv_lhs => rw [← B.sum_repr (U i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  simp only [← smoothOrthoFrameBasis_apply g x]
  change (∑ i, (A (U i) (B i) + A (B i) (U i))) = 0
  rw [Finset.sum_add_distrib]
  simp only [hleft, hright]
  rw [show (∑ i, ∑ j, c i j * A (B j) (B i)) =
      ∑ j, ∑ i, c i j * A (B j) (B i) from Finset.sum_comm]
  have hneg : (∑ j, ∑ i, c i j * A (B j) (B i)) = -(∑ j, ∑ i, c j i * A (B j) (B i)) := by
    simp only [← Finset.sum_neg_distrib, ← neg_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [show c i j = -c j i from hskew i j]
  rw [hneg, neg_add_cancel]

/-- The derivative of the negative trace is the negative trace of the corrected derivative. -/
theorem mvfderiv_deltaOne_apply (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) (W : SmoothTangent I M) :
    mvfderiv I (deltaOne g α) x (W x) =
      -∑ i : Fin (Module.finrank ℝ E), covectorHessian g α W (hodgeFrame g x i) x
        (hodgeFrame g x i x) := by
  let D := cotangentCov (LeviCivita g)
  let B := hodgeFrame g x
  let f (i : Fin (Module.finrank ℝ E)) (z : M) :=
    D.toFun (asCovector α) z (B i z) (B i z)
  have hnear : deltaOne g α =ᶠ[𝓝 x] fun z => -∑ i, f i z := by
    filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with z hz
    classical
    let A := D.toFun (asCovector α) z
    have hcenter (i j : Fin (Module.finrank ℝ E)) :
        g.inner z (smoothOrthoFrame g z i z) (smoothOrthoFrame g z j z) =
          if i = j then (1 : ℝ) else 0 := by
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      exact smoothOrthoFrame_orthonormal_at_center g z i j
    have hfixed (i j : Fin (Module.finrank ℝ E)) :
        g.inner z (B i z) (B j z) = if i = j then (1 : ℝ) else 0 := by
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      exact smoothOrthoFrame_orthonormal g x hz i j
    have hx := smoothOrthoFrameNeighborhood_subset_baseSet (I := I) (M := M) x hz
    have ha := orthonormal_basis_bilin_trace_chartα g x hx A
      (fun i => smoothOrthoFrame g z i z) hcenter
    have hb := orthonormal_basis_bilin_trace_chartα g x hx A (fun i => B i z) hfixed
    exact congrArg Neg.neg (ha.trans hb.symm)
  have hnearD : mvfderiv I (deltaOne g α) x (W x) =
      mvfderiv I (fun z => -∑ i, f i z) x (W x) := by
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv,
      DifferentialGeometry.mvfderiv_real_eq_mfderiv, hnear.mfderiv_eq]
    rfl
  rw [hnearD]
  have hsum : (fun z => -∑ i, f i z) = -(Finset.univ.sum f) := by
    funext z
    simp only [Pi.neg_apply, Finset.sum_apply]
  rw [hsum, mvfderiv_neg, neg_apply, mvfderiv_finset_sum_at]
  · congr 1
    have hterm (i : Fin (Module.finrank ℝ E)) :
        mvfderiv I (f i) x (W x) = covectorHessian g α W (B i) x (B i x) +
          (D.toFun (asCovector α) x)
            ((LeviCivita g).toFun (fun z => B i z) x (W x)) (B i x) +
          (D.toFun (asCovector α) x) (B i x)
            ((LeviCivita g).toFun (fun z => B i z) x (W x)) := by
      have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
        cotangentCov_isContMDiff (LeviCivita g)
      have hA := contMDiffOn_univ.mp
        (hD.contMDiff.contMDiff (asCovector_contMDiff α).contMDiffOn)
      have hi := hA.clm_bundle_apply (B i).contMDiff
      have hBi : MDiffAt (T% fun z => B i z) x :=
        ((B i).contMDiff x).mdifferentiableAt (by simp)
      have hd := cotangentCov_dualPairing (LeviCivita g)
        ((hi x).mdifferentiableAt (by simp)) hBi (W x)
      unfold covectorHessian
      simp only [sub_apply]
      change mvfderiv I (f i) x (W x) = _ at hd
      linarith
    change (∑ i, mvfderiv I (f i) x (W x)) =
      ∑ i, covectorHessian g α W (B i) x (B i x)
    simp only [hterm, Finset.sum_add_distrib]
    have hc := sum_moving_frame_correction_zero g x (W x) (D.toFun (asCovector α) x)
    simp only [Finset.sum_add_distrib] at hc
    rw [add_assoc, show
      (∑ i, D.toFun (asCovector α) x
        ((LeviCivita g).toFun (fun z => B i z) x (W x)) (B i x)) +
      (∑ i, D.toFun (asCovector α) x (B i x)
        ((LeviCivita g).toFun (fun z => B i z) x (W x))) = 0 from hc, add_zero]
  · intro i _
    exact ((cotangentCov_double_apply_smooth (LeviCivita g)
      (asCovector_contMDiff α) (B i) (B i)) x).mdifferentiableAt (by simp)

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private theorem nabla_exteriorDerivative_apply (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (X U V : SmoothTangent I M) (x : M) :
    (alternatingCovariantDerivative 2 (LeviCivita g)).toFun
      (fun y => DifferentialForm.exteriorDerivative α y) x (X x) ![U x, V x] =
        covectorHessian g α X U x (V x) - covectorHessian g α X V x (U x) := by
  let C := LeviCivita g
  let D := cotangentCov C
  let b := DifferentialForm.exteriorDerivative α
  let f := fun z : M => D.toFun (asCovector α) z (U z) (V z)
  let k := fun z : M => D.toFun (asCovector α) z (V z) (U z)
  have hfk : (fun z => b z ![U z, V z]) = f - k :=
    funext fun z => exteriorDerivative_apply_eq_cotangentCov_sub g α z (U z) (V z)
  have hdf : MDifferentiableAt I 𝓘(ℝ) f x :=
    ((cotangentCov_double_apply_smooth C (asCovector_contMDiff α) U V) x).mdifferentiableAt
      (by simp)
  have hdk : MDifferentiableAt I 𝓘(ℝ) k x :=
    ((cotangentCov_double_apply_smooth C (asCovector_contMDiff α) V U) x).mdifferentiableAt
      (by simp)
  have hd := alternatingDerivative_two_apply g b U V x (X x)
  rw [hfk, mvfderiv_sub hdf hdk, sub_apply] at hd
  change _ = _ - b x ![C.toFun (fun y => U y) x (X x), V x] -
    b x ![U x, C.toFun (fun y => V y) x (X x)] at hd
  have hUterm := exteriorDerivative_apply_eq_cotangentCov_sub g α x
    (C.toFun (fun y => U y) x (X x)) (V x)
  have hVterm := exteriorDerivative_apply_eq_cotangentCov_sub g α x
    (U x) (C.toFun (fun y => V y) x (X x))
  change b x ![C.toFun (fun y => U y) x (X x), V x] = _ at hUterm
  change b x ![U x, C.toFun (fun y => V y) x (X x)] = _ at hVterm
  rw [hUterm, hVterm] at hd
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := cotangentCov_isContMDiff C
  have hA := contMDiffOn_univ.mp
    (hD.contMDiff.contMDiff (asCovector_contMDiff α).contMDiffOn)
  have hDV := hA.clm_bundle_apply V.contMDiff
  have hDU := hA.clm_bundle_apply U.contMDiff
  have hU : MDiffAt (T% fun y => U y) x := (U.contMDiff x).mdifferentiableAt (by simp)
  have hV : MDiffAt (T% fun y => V y) x := (V.contMDiff x).mdifferentiableAt (by simp)
  have hf := cotangentCov_dualPairing C ((hDU x).mdifferentiableAt (by simp)) hV (X x)
  have hk := cotangentCov_dualPairing C ((hDV x).mdifferentiableAt (by simp)) hU (X x)
  change mvfderiv I f x (X x) = _ at hf
  change mvfderiv I k x (X x) = _ at hk
  unfold covectorHessian
  simp only [sub_apply]
  linarith

/-- The nonpositive differential-form heat operator is rough heat minus the Ricci action. -/
theorem hodgeHeat_eq_roughHeat (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) : hodgeHeat g α x = roughHeat g α x := by
  ext w
  obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  rw [← hW]
  let B := hodgeFrame g x
  let C := LeviCivita g
  let R := fun i => asCovector α x (riemannOp C x (B i x) (W x) (B i x))
  let L := fun i => covectorHessian g α (B i) (B i) x (W x)
  let K := fun i => covectorHessian g α W (B i) x (B i x)
  let N := fun i => covectorHessian g α (B i) W x (B i x)
  have hcomm (i : Fin (Module.finrank ℝ E)) : K i - N i = R i := by
    have h := covectorHessian_sub_swap g α W (B i) (B i) x
    rw [riemannOp_swap C x (W x) (B i x), map_neg, neg_neg] at h
    exact h
  have hD (i : Fin (Module.finrank ℝ E)) :
      (alternatingCovariantDerivative 2 C).toFun
        (fun y => DifferentialForm.exteriorDerivative α y) x (B i x) ![B i x, W x] =
        L i - N i :=
    nabla_exteriorDerivative_apply g α (B i) (B i) W x
  have htrace : (∑ i, R i) = -asCovector α x (ricciSharp g x (W x)) :=
    trace_covector_riemannOp g x (asCovector α x) (W x)
  have hrough : connLaplacianOneForm g (asCovector α) x (W x) = ∑ i, L i := by
    rw [connLaplacian_oneForm_def, sum_apply]
    rfl
  change -(mvfderiv I (deltaOne g α) x (W x) +
    deltaTwo g (DifferentialForm.exteriorDerivative α) x (W x)) =
    connLaplacianOneForm g (asCovector α) x (W x) - asCovector α x (ricciSharp g x (W x))
  rw [mvfderiv_deltaOne_apply, deltaTwo_apply, hrough]
  change -(-(∑ i, K i) -
    ∑ i, (alternatingCovariantDerivative 2 C).toFun
      (fun y => DifferentialForm.exteriorDerivative α y) x (B i x) ![B i x, W x]) = _
  simp only [hD, Finset.sum_sub_distrib]
  have hs : (∑ i, K i) - ∑ i, N i = ∑ i, R i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hcomm i)
  linarith

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

/-- The smooth codifferentials, both physical adjoints, and the signed heat identification. -/
theorem covectorIdentification (g : SmoothRiemannianMetric I M) : CovectorIdentification g := by
  refine ⟨deltaOne_smooth_realization g, deltaTwo_smooth_realization g,
    exteriorDerivative_apply_eq_cotangentCov_sub g, ?_, integral_covectorPair_dFunction_eq g,
    integral_twoFormPair_exteriorDerivative_eq g, hodgeHeat_eq_roughHeat g, ?_⟩
  · intro α x
    exact ⟨raiseForm g α, fun _ => rfl, deltaOne_eq_neg_divergence g α x⟩
  · intro α t x
    rw [hodgeHeat_eq_roughHeat]

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] [BoundarylessManifold I M] in
/-- A physical covector square is the squared metric norm of the raised vector field. -/
theorem normSq_eq_inner_raiseForm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    normSq g α x = g.inner x (raiseForm g α x) (raiseForm g α x) := by
  change asCovector α x (raiseForm g α x) = _
  rw [← metricFlat_raiseForm g α]
  rfl

variable [I.Boundaryless]

/-- The native spatial product rule for the physical covector norm. -/
theorem spatialNormIdentity (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) : SpatialNormIdentity g α := by
  let X := raiseForm g α
  let C := LeviCivita g
  let D := cotangentCov C
  let q : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun z => g.inner z (X z) (X z),
      contMDiff_g_inner_of_smooth_sections g X X⟩
  refine ⟨q, fun z => (normSq_eq_inner_raiseForm g α z).symm, fun x => ?_⟩
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i x) (B j x) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hq : ΔG g q x = ∑ i : Fin (Module.finrank ℝ E),
      abstractHessian (I := I) g q x (B i x) (B i x) :=
    (sum_abstractHessian_orthonormal_eq_laplacian g q.contMDiff x (fun i => B i x) hB).symm
  rw [hq]
  let Q := fun i => covApply C (B i) (fun z => X z)
  let U := fun i : Fin (Module.finrank ℝ E) => Q i x
  let V := fun i : Fin (Module.finrank ℝ E) => C.toFun (Q i) x (B i x)
  let W := fun i => C.toFun (fun z => X z) x (C.toFun (B i) x (B i x))
  let A := fun i : Fin (Module.finrank ℝ E) => D.toFun (asCovector α) x (B i x)
  have hX : ∀ z : M, MDiffAt (T% fun y => X y) z :=
    fun z => (X.contMDiff z).mdifferentiableAt (by simp)
  have hQ (i : Fin (Module.finrank ℝ E)) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (Q i)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact (cotangentCov_covApply_smooth C X.contMDiff).clm_bundle_apply
      (smoothOrthoFrame_smooth g x i)
  have hflat (i : Fin (Module.finrank ℝ E)) :
      (fun z => D.toFun (asCovector α) z (B i z)) = metricFlat g (Q i) := by
    funext z
    ext w
    rw [← metricFlat_raiseForm g α]
    exact cotangentCov_metricDuality g (hX z) (B i z) w
  have hH (i : Fin (Module.finrank ℝ E)) :
      abstractHessian (I := I) g q x (B i x) (B i x) =
        2 * (g.inner x (V i) (X x) - g.inner x (W i) (X x)) +
          2 * g.inner x (U i) (U i) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact abstractHessian_innerSelf_apply g X.contMDiff (smoothOrthoFrame_smooth g x i)
      q.contMDiff x
  have hE (i : Fin (Module.finrank ℝ E)) :
      covectorPair g x (A i) (A i) = g.inner x (U i) (U i) := by
    have h := congrFun (hflat i) x
    change A i = g.inner x (U i) at h
    rw [h]
    change g.inner x (U i) (metricSharp g x (g.inner x (U i)).toLinearMap) = _
    rw [show (g.inner x (U i)).toLinearMap = metricFlatMap g x (U i) by rfl,
      metricSharp_def, LinearEquiv.symm_apply_apply]
  have hL : covectorPair g x (asCovector α x) (connLaplacianOneForm g (asCovector α) x) =
      ∑ i, (g.inner x (V i) (X x) - g.inner x (W i) (X x)) := by
    rw [show covectorPair g x (asCovector α x) (connLaplacianOneForm g (asCovector α) x) =
      covectorPair g x (connLaplacianOneForm g (asCovector α) x) (asCovector α x) from by
        simp only [covectorPair_eq_sum, mul_comm] ]
    change connLaplacianOneForm g (asCovector α) x (X x) = _
    rw [connLaplacian_oneForm_def, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_apply, hflat i, cotangentCov_metricDuality g
      ((hQ i x).mdifferentiableAt (by simp)), ← metricFlat_raiseForm g α,
      cotangentCov_metricDuality g (hX x)]
  simp only [hH, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL]
  change _ = _ + 2 * ∑ i, covectorPair g x (A i) (A i)
  simp only [hE]

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Manifold
open scoped BigOperators ContDiff Manifold Matrix Matrix.Norms.Operator
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] [BoundarylessManifold I M] in
/-- The chart inverse Gram matrix computes the native pairing at its center. -/
theorem covectorPair_eq_chart_double_sum (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    covectorPair g x a b =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        a (chartBasisVecFiber (I := I) x i x) * (chartGramMatrix g x x)⁻¹ i j *
          b (chartBasisVecFiber (I := I) x j x) := by
  classical
  unfold covectorPair
  rw [metricSharp_eq_chartBasis_sum g x b.toLinearMap (mem_baseSet_trivializationAt E _ x),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (chartGramMatrix g x x)⁻¹ i j * b (chartBasisVecFiber (I := I) x j x) *
    a (chartBasisVecFiber (I := I) x i x) = _
  ring

/-- The matrix inverse is differentiable with its signed product derivative. -/
theorem hasDerivAt_inverse_chartGram (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (h : ActualRicciVariation g t) (x : M) :
    let G := fun s : ℝ => chartGramMatrix (g s) x x
    let dG := Matrix.of fun i j => -2 * ricciTensor (g t) x
      (chartBasisVecFiber (I := I) x i x) (chartBasisVecFiber (I := I) x j x)
    HasDerivAt (fun s => (G s)⁻¹) (-((G t)⁻¹ * dG * (G t)⁻¹)) t := by
  classical
  let n := Fin (Module.finrank ℝ E)
  let B := fun i : n => chartBasisVecFiber (I := I) x i x
  let G : ℝ → Matrix n n ℝ := fun s => chartGramMatrix (g s) x x
  let dG : Matrix n n ℝ := Matrix.of fun i j => -2 * ricciTensor (g t) x (B i) (B j)
  have hG : HasDerivAt G dG t :=
    DifferentialGeometry.Analysis.hasDerivAt_matrix G dG t (fun i j => h x (B i) (B j))
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hunit : IsUnit (G t) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (chartGramMatrix_det_pos (g t) x hbase).ne'
  simpa only [mul_one, Matrix.mul_zero, add_zero] using
    DifferentialGeometry.Analysis.hasDerivAt_inv_mul G
      (fun _ => (1 : Matrix n n ℝ)) dG 0 t hG (hasDerivAt_const t 1) hunit

/-- The exact fixed-fiber derivative of the inverse metric follows from the Ricci equation. -/
theorem inverseMetricVariation (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (h : ActualRicciVariation g t) : InverseMetricVariation g t := by
  classical
  intro x a b
  let n := Fin (Module.finrank ℝ E)
  let B := fun i : n => chartBasisVecFiber (I := I) x i x
  let G : ℝ → Matrix n n ℝ := fun s => chartGramMatrix (g s) x x
  let Ric : Matrix n n ℝ := Matrix.of fun i j => ricciTensor (g t) x (B i) (B j)
  let dG : Matrix n n ℝ := (-2 : ℝ) • Ric
  let P := (G t)⁻¹
  let u := fun i => a (B i)
  let v := fun i => b (B i)
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have dP : HasDerivAt (fun s => (G s)⁻¹) (-(P * dG * P)) t :=
    hasDerivAt_inverse_chartGram g t h x
  let D := -(P * dG * P)
  have hpair : HasDerivAt (fun s => covectorPair (g s) x a b)
      (∑ i : n, ∑ j : n, u i * D i j * v j) t := by
    simp only [covectorPair_eq_chart_double_sum]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    have hij : HasDerivAt (fun s => (G s)⁻¹ i j) (D i j) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp dP i) j
    exact (hij.const_mul (u i)).mul_const (v j)
  have hP : P.transpose = P := by
    have hS : (G t).IsSymm := by
      ext i j
      exact (g t).symm x (B j) (B i)
    exact hS.inv
  have ha : metricSharp (g t) x a.toLinearMap = ∑ i, (P *ᵥ u) i • B i :=
    metricSharp_eq_chartBasis_sum (g t) x a.toLinearMap hbase
  have hb : metricSharp (g t) x b.toLinearMap = ∑ i, (P *ᵥ v) i • B i :=
    metricSharp_eq_chartBasis_sum (g t) x b.toLinearMap hbase
  suffices hrate : (∑ i : n, ∑ j : n, u i * D i j * v j) =
      2 * ricciTensor (g t) x (metricSharp (g t) x a.toLinearMap)
        (metricSharp (g t) x b.toLinearMap) by
    rw [hrate] at hpair
    exact hpair
  calc
    (∑ i : n, ∑ j : n, u i * D i j * v j) = u ⬝ᵥ (D *ᵥ v) := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j : n, u i * D i j * v j) = u i * ∑ j : n, D i j * v j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = 2 * ((P *ᵥ u) ⬝ᵥ (Ric *ᵥ (P *ᵥ v))) := by
      change u ⬝ᵥ (-(P * ((-2 : ℝ) • Ric) * P) *ᵥ v) = _
      rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hP]
      rw [Matrix.dotProduct_transpose_mulVec, hP, dotProduct_comm, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
      ring
    _ = _ := by
      rw [ha, hb]
      congr 1
      have hsum : ∀ y : TangentSpace I x,
          ricciTensor (g t) x (∑ i : n, (P *ᵥ u) i • B i) y =
            ∑ i : n, ricciTensor (g t) x ((P *ᵥ u) i • B i) y := by
        intro y
        rw [map_sum, sum_apply]
      rw [hsum]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul, map_sum]
      change (P *ᵥ u) i * (∑ j : n, Ric i j * (P *ᵥ v) j) = _
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_eq_mul]
        exact mul_comm _ _

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Manifold
open scoped BigOperators ContDiff Manifold Matrix
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The moving covector square gives one inverse-metric term and two equal covector terms. -/
theorem hasDerivAt_moving_covectorNorm (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (hg : ActualRicciVariation g t) (x : M) (a : ℝ → Covector (I := I) x)
    (a' : Covector (I := I) x) (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => covectorPair (g s) x (a s) (a s))
      (2 * covectorPair (g t) x a' (a t) +
        2 * ricciTensor (g t) x (metricSharp (g t) x (a t).toLinearMap)
          (metricSharp (g t) x (a t).toLinearMap)) t := by
  let n := Fin (Module.finrank ℝ E)
  let B := fun i : n => chartBasisVecFiber (I := I) x i x
  let K := fun s : ℝ => (chartGramMatrix (g s) x x)⁻¹
  let u := fun s (i : n) => a s (B i)
  let v := fun i : n => a' (B i)
  have hU (i : n) : HasDerivAt (fun s => u s i) (v i) t :=
    (ContinuousLinearMap.apply ℝ ℝ (B i)).hasFDerivAt.comp_hasDerivAt t ha
  have hK (i j : n) : HasDerivAt (fun s => K s i j) (deriv (fun s => K s i j) t) t := by
    have hd := hasDerivAt_inverse_chartGram g t hg x
    exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).differentiableAt).hasDerivAt
  let dK := fun i j => deriv (fun s => K s i j) t
  have hsum : HasDerivAt (fun s => covectorPair (g s) x (a s) (a s))
      (∑ i : n, ∑ j : n,
        (v i * K t i j * u t j + u t i * dK i j * u t j + u t i * K t i j * v j)) t := by
    simp only [covectorPair_eq_chart_double_sum]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    convert ((hU i).mul (hK i j)).mul (hU j) using 1
    simp only [dK, Pi.mul_apply]
    ring
  have hmetric := inverseMetricVariation g t hg x (a t) (a t)
  have hfixed : HasDerivAt (fun s => covectorPair (g s) x (a t) (a t))
      (∑ i : n, ∑ j : n, u t i * dK i j * u t j) t := by
    simp only [covectorPair_eq_chart_double_sum]
    exact HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => ((hK i j).const_mul (u t i)).mul_const (u t j)
  have hfixedRate := hfixed.unique hmetric
  have hfirst : (∑ i : n, ∑ j : n, v i * K t i j * u t j) =
      covectorPair (g t) x a' (a t) := (covectorPair_eq_chart_double_sum _ _ _ _).symm
  have hsecond : (∑ i : n, ∑ j : n, u t i * K t i j * v j) =
      covectorPair (g t) x a' (a t) := by
    rw [← show covectorPair (g t) x (a t) a' = covectorPair (g t) x a' (a t) by
      simp only [covectorPair_eq_sum, mul_comm] ]
    exact (covectorPair_eq_chart_double_sum _ _ _ _).symm
  simp only [Finset.sum_add_distrib, hfirst, hsecond, hfixedRate] at hsum
  convert hsum using 1
  ring

private theorem covectorPair_ricciAction (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    covectorPair g x (ricciAction g α x) (asCovector α x) =
      ricciTensor g x (raiseForm g α x) (raiseForm g α x) := by
  let X := raiseForm g α x
  change asCovector α x (ricciSharp g x X) = _
  rw [← metricFlat_raiseForm g α]
  exact inner_ricciSharp_right g x X X

variable [I.Boundaryless]

/-- In a fixed fiber the actual Ricci action cancels the moving inverse-metric term. -/
theorem hasDerivAt_normSq_of_heat (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (t : ℝ) (hg : ActualRicciVariation g t)
    (x : M) (hα : HasDerivAt (fun s => asCovector (α s) x) (roughHeat (g t) (α t) x) t)
    (q : C^∞⟮I, M; ℝ⟯)
    (hspace : ΔG (g t) q x =
      2 * covectorPair (g t) x (asCovector (α t) x)
        (connLaplacianOneForm (g t) (asCovector (α t)) x) +
      2 * connectionEnergy (g t) (α t) x) :
    HasDerivAt (fun s => normSq (g s) (α s) x)
      (ΔG (g t) q x - 2 * connectionEnergy (g t) (α t) x) t := by
  have h := hasDerivAt_moving_covectorNorm g t hg x (fun s => asCovector (α s) x)
    (roughHeat (g t) (α t) x) hα
  have hsub (a b c : Covector (I := I) x) :
      covectorPair (g t) x (a - b) c =
        covectorPair (g t) x a c - covectorPair (g t) x b c := rfl
  have hsym (a b : Covector (I := I) x) :
      covectorPair (g t) x a b = covectorPair (g t) x b a := by
    simp only [covectorPair_eq_sum, mul_comm]
  simp only [roughHeat, hsub, covectorPair_ricciAction] at h
  rw [hsym (connLaplacianOneForm (g t) (asCovector (α t)) x)] at h
  rw [hspace]
  apply h.congr_deriv
  change 2 * (_ - ricciTensor (g t) x (raiseForm (g t) (α t) x)
    (raiseForm (g t) (α t) x)) + 2 * ricciTensor (g t) x (raiseForm (g t) (α t) x)
      (raiseForm (g t) (α t) x) = _
  ring

/-- Ricci cancellation for every slice where the covector satisfies the heat equation. -/
theorem normEvolution (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (t : ℝ)
    (hg : ActualRicciVariation g t) (hα : SolvesCovectorHeatAt g α t) :
    NormEvolution g α t := by
  obtain ⟨q, hq, hspace⟩ := spatialNormIdentity (g t) (α t)
  exact ⟨q, hq, fun x => hasDerivAt_normSq_of_heat g α t hg x (hα x) q (hspace x)⟩

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private theorem cotangentCov_comp_parallel
    (g : SmoothRiemannianMetric I M) (J : ComplexStructureField (I := I) (M := M))
    (hJ : IsParallelOrthogonalComplex g J)
    (θ : ∀ z : M, Covector (I := I) z)
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E →L[ℝ] ℝ) z (θ z)))
    (x : M) (v : TangentSpace I x) :
    (cotangentCov (LeviCivita g)).toFun (fun z => (θ z).comp (J z)) x v =
      ((cotangentCov (LeviCivita g)).toFun θ x v).comp (J x) := by
  ext w
  obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  let C := LeviCivita g
  have hcomp := hθ.clm_bundle_comp hJ.1
  have hJW := hJ.1.clm_bundle_apply W.contMDiff
  have hdθ : MDiffAtCotangent θ x := (hθ x).mdifferentiableAt (by simp)
  have hdcomp : MDiffAtCotangent (fun z => (θ z).comp (J z)) x :=
    (hcomp x).mdifferentiableAt (by simp)
  have hWdiff : MDiffAt (T% fun z => W z) x :=
    (W.contMDiff x).mdifferentiableAt (by simp)
  have hJWdiff : MDiffAt (T% fun z => J z (W z)) x :=
    (hJW x).mdifferentiableAt (by simp)
  have hleft := cotangentCov_dualPairing C hdcomp hWdiff v
  have hright := cotangentCov_dualPairing C hdθ hJWdiff v
  rw [hJ.2.2.1 (fun z => W z) W.contMDiff x v] at hright
  change mvfderiv I (fun z => θ z (J z (W z))) x v = _ at hleft
  rw [← hW]
  exact add_right_cancel (hleft.symm.trans hright)

/-- Smooth parallel complex pullback has the required form and exact Hodge commutation. -/
theorem parallelJCompatibility (g : SmoothRiemannianMetric I M)
    (J : ComplexStructureField (I := I) (M := M)) : ParallelJCompatibility g J := by
  intro hJ α
  let θ := asCovector α
  have hθ := asCovector_contMDiff α
  let C := LeviCivita g
  let D := cotangentCov C
  have hβ := hθ.clm_bundle_comp hJ.1
  let β := DifferentialForm.ofCotangent (fun z => (θ z).comp (J z)) hβ
  have heq (z : M) : asCovector β z = (θ z).comp (J z) := by
    ext w
    rw [asCovector_apply, DifferentialForm.ofCotangent_apply]
  refine ⟨β, heq, fun x => ?_⟩
  have hf : asCovector β = fun z => (θ z).comp (J z) := funext heq
  have hC := cotangentCov_comp_parallel g J hJ θ hθ
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := cotangentCov_isContMDiff C
  have hA := contMDiffOn_univ.mp (hD.contMDiff.contMDiff hθ.contMDiffOn)
  have hConn : connLaplacianOneForm g (asCovector β) x =
      (connLaplacianOneForm g θ x).comp (J x) := by
    rw [hf, connLaplacian_oneForm_def, connLaplacian_oneForm_def]
    ext v
    simp only [sum_apply, sub_apply, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    let B := hodgeFrame g x i
    let κ := fun z => D.toFun θ z (B z)
    have hκ := hA.clm_bundle_apply B.contMDiff
    have hiter : (fun z => D.toFun (fun y => (θ y).comp (J y)) z (B z)) =
        fun z => (κ z).comp (J z) := funext fun z => hC z (B z)
    change D.toFun (fun z => D.toFun (fun y => (θ y).comp (J y)) z (B z)) x (B x) v -
      D.toFun (fun y => (θ y).comp (J y)) x (C.toFun (fun z => B z) x (B x)) v =
      D.toFun κ x (B x) (J x v) - D.toFun θ x (C.toFun (fun z => B z) x (B x)) (J x v)
    rw [hiter, cotangentCov_comp_parallel g J hJ κ hκ, hC]
    rfl
  rw [hodgeHeat_eq_roughHeat, hodgeHeat_eq_roughHeat, roughHeat, roughHeat, hConn]
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ricciAction, heq]
  have hric := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x => A v) (hJ.2.2.2 x)
  change ricciSharp g x (J x v) = J x (ricciSharp g x v) at hric
  rw [hric]

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Manifold Matrix
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [SigmaCompactSpace M] in
/-- Ricci variation differentiates the chart density with the negative scalar curvature. -/
theorem hasDerivAt_hodgeChartDensity (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (h : ActualRicciVariation g t) (p : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    HasDerivAt (fun s => chartDensity (g s) p x)
      (-metricScalarAt (g t) x * chartDensity (g t) p x) t := by
  classical
  let B := fun i : Fin (Module.finrank ℝ E) => chartBasisVecFiber (I := I) p i x
  let G := chartGramMatrix (g t) p x
  let R := fun i j => ricciTensor (g t) x (B i) (B j)
  have hd := hasDerivAt_chartDensityFamily_eq_half_trace_inv_mul g p t hx
    (Matrix.of fun i j => (-2 : ℝ) * R i j) (fun i j => h x (B i) (B j))
  have hs : metricScalarAt (g t) x = ∑ i, ∑ j, G⁻¹ i j * R i j := by
    rw [metricScalarAt_def, metricTracePair0SAt_eq_sum_basis (g t) (chartBasisFamily p hx)
      (fun i j => chartInvGramMatrix (g t) p x i j) (chartInvGram_inverse (g t) p hx)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chartBasisFamily_apply, chartBasisFamily_apply, metricRicciAt_apply_eq_ricciTensor]
    rfl
  have ht : Matrix.trace (G⁻¹ * Matrix.of (fun i j => (-2 : ℝ) * R i j)) =
      (-2 : ℝ) * metricScalarAt (g t) x := by
    rw [hs, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show R j i = R i j from ricciTensor_symm (g t) x (B j) (B i)]
    ring
  change HasDerivAt (fun s => chartDensity (g s) p x)
    ((1 / 2) * Matrix.trace (G⁻¹ * Matrix.of (fun i j => (-2 : ℝ) * R i j)) *
      chartDensity (g t) p x) t at hd
  rw [ht] at hd
  convert hd using 1
  ring

/-- At the reference time the derivative of the relative physical density is `-R`. -/
theorem hasDerivAt_hodgeVolumeDensity (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (h : ActualRicciVariation g t) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity (g t) (g s) x)
      (-metricScalarAt (g t) x) t := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hd := (hasDerivAt_hodgeChartDensity g t h x hx).div_const (chartDensity (g t) x x)
  have heq (s : ℝ) : riemannianVolumeDensity (g t) (g s) x =
      chartDensity (g s) x x / chartDensity (g t) x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source (g t) (g s) x (mem_chart_source H x)
  simp only [heq]
  rw [mul_div_cancel_right₀ _ (chartDensity_pos (g t) x (mem_chart_source H x)).ne'] at hd
  exact hd

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Filter MeasureTheory Set
open scoped _root_.Topology

/-- A dominated bound on the actual secants suffices to differentiate the integral. -/
theorem hasDerivAt_integral_of_secant_bound {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {F : ℝ → M → ℝ} {G B : M → ℝ} {t : ℝ}
    (hF : ∀ᶠ s in 𝓝 t, Integrable (F s) μ)
    (hFt : Integrable (F t) μ)
    (hB : Integrable B μ)
    (hbound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ x ∂μ, ‖slope (fun u => F u x) t s‖ ≤ B x)
    (hder : ∀ᵐ x ∂μ, HasDerivAt (fun s => F s x) (G x) t) :
    Integrable G μ ∧ HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G x ∂μ) t := by
  let S := fun (s : ℝ) (x : M) => slope (fun u => F u x) t s
  have hS (s : ℝ) : S s = fun x => (s - t)⁻¹ * (F s x - F t x) := by
    funext x
    rfl
  have hi : ∀ᶠ s in 𝓝[≠] t, Integrable (F s) μ :=
    hF.filter_mono nhdsWithin_le_nhds
  have hmeas : ∀ᶠ s in 𝓝[≠] t, AEStronglyMeasurable (S s) μ := by
    filter_upwards [hi] with s hs
    rw [hS]
    exact ((hs.sub hFt).const_mul _).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun s => S s x) (𝓝[≠] t) (𝓝 (G x)) :=
    hder.mono fun _ hx => hx.tendsto_slope
  have hd := tendsto_integral_filter_of_dominated_convergence (F := S) (f := G)
    B hmeas hbound hB hlim
  have hG : Integrable G μ := by
    obtain ⟨p, hp⟩ := (𝓝[≠] t).exists_seq_tendsto
    have he := hp.eventually (hmeas.and hbound)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
    let q := fun n : ℕ => p (n + N)
    have hq : Tendsto q atTop (𝓝[≠] t) :=
      hp.comp (tendsto_add_atTop_nat N)
    have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => S (q n) x) atTop (𝓝 (G x)) :=
      hlim.mono fun _ hx => hx.comp hq
    have hm (n : ℕ) : AEStronglyMeasurable (S (q n)) μ :=
      (hN _ (Nat.le_add_left N n)).1
    have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖S (q n) x‖ ≤ B x :=
      (hN _ (Nat.le_add_left N n)).2
    exact ⟨aestronglyMeasurable_of_tendsto_ae _ hm hlim',
      hasFiniteIntegral_of_dominated_convergence hB.hasFiniteIntegral hb hlim'⟩
  refine ⟨hG, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  refine hd.congr' ?_
  filter_upwards [hi] with s hs
  rw [hS]
  change (∫ x, (s - t)⁻¹ * (F s x - F t x) ∂μ) =
    (s - t)⁻¹ * ((∫ x, F s x ∂μ) - ∫ x, F t x ∂μ)
  rw [integral_const_mul, integral_sub hs hFt]

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A finite subcover controls the relative-density secants on the same compact set. -/
theorem relativeDensity_secant_bound (g : ℝ → SmoothRiemannianMetric I M)
    (f : ℝ → M → ℝ) {t ε : ℝ} {K : Set M} (hK : IsCompact K)
    (hchart : ∀ p : M, ∃ C ≥ 0, ∀ x ∈ K ∩ (extChartAt I p).source,
      ∀ s ∈ Ioo (t - ε) (t + ε),
      |f s x * chartDensity (g s) p x - f t x * chartDensity (g t) p x| ≤
        C * |s - t|) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ s ∈ Ioo (t - ε) (t + ε),
      |riemannianVolumeDensity (g t) (g s) x * f s x - f t x| ≤ C * |s - t| := by
  classical
  choose C hC hc using hchart
  let r := fun p => chartDensity (g t) p p / 2
  let U := fun p => (extChartAt I p).source ∩ {x | r p < chartDensity (g t) p x}
  have hm (p : M) : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    mem_baseSet_trivializationAt E _ p
  have hr (p : M) : 0 < r p := half_pos (chartDensity_pos (g t) p (hm p))
  have hU (p : M) : IsOpen (U p) := by
    have h := (chartDensity_contMDiffOn (g t) p).continuousOn
    rw [trivializationAt_baseSet_eq_chartAt_source, ← extChartAt_source I] at h
    exact h.isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_Ioi
  have hcover : K ⊆ ⋃ p, U p := by
    intro x _
    refine mem_iUnion.mpr ⟨x, mem_extChartAt_source x, ?_⟩
    change r x < chartDensity (g t) x x
    have hp := chartDensity_pos (g t) x (hm x)
    dsimp [r]
    linarith
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hU hcover
  let B := ∑ p ∈ T, C p / r p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => div_nonneg (hC p) (hr p).le
  refine ⟨B, hB, fun x hx s hs => ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨hpT, hxp⟩ := mem_iUnion.mp hp
  have hxsrc : x ∈ (chartAt H p).source := (extChartAt_source I p) ▸ hxp.1
  have hpos : 0 < chartDensity (g t) p x := (hr p).trans hxp.2
  rw [riemannianVolumeDensity_apply_of_mem_chart_source (g t) (g s) p hxsrc]
  have hrew : chartDensity (g s) p x / chartDensity (g t) p x * f s x - f t x =
      (f s x * chartDensity (g s) p x - f t x * chartDensity (g t) p x) /
        chartDensity (g t) p x := by
    field_simp [hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).2
  have hpart : C p / r p ≤ B :=
    Finset.single_le_sum (fun q _ => div_nonneg (hC q) (hr q).le) hpT
  have hcp : C p ≤ B * chartDensity (g t) p x := by
    exact ((div_le_iff₀ (hr p)).mp hpart).trans (mul_le_mul_of_nonneg_left hxp.2.le hB)
  calc
    _ ≤ C p * |s - t| := hc p x ⟨hx, hxp.1⟩ s hs
    _ ≤ (B * chartDensity (g t) p x) * |s - t| := mul_le_mul_of_nonneg_right hcp (abs_nonneg _)
    _ = (B * |s - t|) * chartDensity (g t) p x := by ring

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The fixed compact physical set integral can be differentiated using chart secants. -/
theorem hasDerivAt_physical_setIntegral (g : ℝ → SmoothRiemannianMetric I M)
    (f : ℝ → M → ℝ) (f' : M → ℝ) {t ε : ℝ} {K : Set M}
    (hvar : ActualRicciVariation g t) (hK : IsCompact K) (hε : 0 < ε)
    (hc : ∀ s ∈ Ioo (t - ε) (t + ε), ContinuousOn (f s) K)
    (hd : ∀ x ∈ K, HasDerivAt (fun s => f s x) (f' x) t)
    (hchart : ∀ p : M, ∃ C ≥ 0, ∀ x ∈ K ∩ (extChartAt I p).source,
      ∀ s ∈ Ioo (t - ε) (t + ε),
      |f s x * chartDensity (g s) p x - f t x * chartDensity (g t) p x| ≤ C * |s - t|) :
    IntegrableOn (fun x => f' x - metricScalarAt (g t) x * f t x) K
      (riemannianVolumeMeasure I M (g t)) ∧
    HasDerivAt
      (fun s => ∫ x in K, f s x ∂(riemannianVolumeMeasure I M (g s)))
      (∫ x in K, f' x - metricScalarAt (g t) x * f t x
        ∂(riemannianVolumeMeasure I M (g t))) t := by
  let μ := riemannianVolumeMeasure I M (g t)
  let F := fun s x => riemannianVolumeDensity (g t) (g s) x * f s x
  let R := fun x => f' x - metricScalarAt (g t) x * f t x
  let J := Ioo (t - ε) (t + ε)
  have ht : t ∈ J := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  have hJ : J ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hFi (s : ℝ) (hs : s ∈ J) : Integrable (F s) (μ.restrict K) :=
    ContinuousOn.integrableOn_compact hK
      ((riemannianVolumeDensity_contMDiff (g t) (g s)).continuous.continuousOn.mul (hc s hs))
  have hFiNear : ∀ᶠ s in 𝓝 t, Integrable (F s) (μ.restrict K) :=
    Filter.mem_of_superset hJ fun s hs => hFi s hs
  obtain ⟨B, hB, hb⟩ := relativeDensity_secant_bound g f hK hchart
  have hBi : Integrable (fun _ : M => B) (μ.restrict K) :=
    integrableOn_const hK.measure_ne_top
  have hbound : ∀ᶠ s in 𝓝[≠] t,
      ∀ᵐ x ∂μ.restrict K, ‖slope (fun u => F u x) t s‖ ≤ B := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hJ,
      (self_mem_nhdsWithin : ({t} : Set ℝ)ᶜ ∈ 𝓝[≠] t)] with s hs hst
    rw [ae_restrict_iff' hK.isClosed.measurableSet]
    apply Filter.Eventually.of_forall
    intro x hx
    have hn : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_iff₀ hn]
    simpa only [F, riemannianVolumeDensity_self, one_mul] using hb x hx s hs
  have hder : ∀ᵐ x ∂μ.restrict K, HasDerivAt (fun s => F s x) (R x) t := by
    rw [ae_restrict_iff' hK.isClosed.measurableSet]
    filter_upwards with x hx
    have hp := (hasDerivAt_hodgeVolumeDensity g t hvar x).mul (hd x hx)
    change HasDerivAt (fun s => F s x) _ t at hp
    exact hp.congr_deriv (by rw [riemannianVolumeDensity_self]; dsimp [R]; ring)
  obtain ⟨hRi, hp⟩ := hasDerivAt_integral_of_secant_bound hFiNear (hFi t ht) hBi hbound hder
  have heq (s : ℝ) : (∫ x in K, f s x ∂(riemannianVolumeMeasure I M (g s))) =
      ∫ x in K, F s x ∂μ := by
    rw [← integral_indicator hK.isClosed.measurableSet,
      ← integral_indicator hK.isClosed.measurableSet,
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g t) (g s)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [hx, F, smul_eq_mul]
  exact ⟨hRi, by simpa only [← heq] using hp⟩

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

/-- The tested rate integrates to the exact endpoint difference on a closed slab. -/
theorem compactTestEnergyOn_of_rate {a b : ℝ}
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (ψdot : ℝ → M → ℝ)
    (hRate : ∀ t, ActualRicciVariation g t → SolvesCovectorHeatAt g α t →
      CompactTestRegularityAt g α ψ (ψdot t) t → CompactTestEnergyAt g α ψ (ψdot t) t) :
    CompactTestEnergyOn (a := a) (b := b) g α ψ ψdot := by
  intro hab ht hmass hcontinuous
  have hder (t : ℝ) (hrt : t ∈ Ioo a b) :
      HasDerivAt (testedMass g α ψ) (testedEnergyRate g α ψ (ψdot t) t) t := by
    obtain ⟨hvar, hheat, hregular⟩ := ht t hrt
    exact hRate t hvar hheat hregular
  have hI := hcontinuous.intervalIntegrable_of_Icc (μ := volume) hab.le
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hmass hder hI).symm

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical rate for a supported test follows from the exact norm and density derivatives. -/
theorem compactTestEnergyAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (ψdot : M → ℝ) (t : ℝ)
    (hg : ActualRicciVariation g t) (hα : SolvesCovectorHeatAt g α t)
    (hreg : CompactTestRegularityAt g α ψ ψdot t) :
    CompactTestEnergyAt g α ψ ψdot t := by
  obtain ⟨hψ, K, ε, hK, hε, hsupp, hchart⟩ := hreg
  obtain ⟨q, hq, hnorm⟩ := normEvolution g α t hg hα
  let J := Ioo (t - ε) (t + ε)
  let G := g t
  let μ := riemannianVolumeMeasure I M G
  let f := fun s x => ψ s x * normSq (g s) (α s) x
  let R := fun x => ψdot x * normSq G (α t) x +
    ψ t x * (ΔG G q x - 2 * connectionEnergy G (α t) x)
  have hJt : t ∈ J := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  have hz (s : ℝ) (hs : s ∈ J) {x : M} (hx : x ∉ K) : ψ s x = 0 := by
    by_contra h
    exact hx (hsupp s hs (subset_tsupport (ψ s : M → ℝ) h))
  have hψdot (x : M) (hx : x ∉ K) : ψdot x = 0 := by
    have hn : (fun s => ψ s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hJt) (fun s hs => hz s hs hx)
    exact (hψ x).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hn)
  have hf (s : ℝ) (_hs : s ∈ J) : ContinuousOn (f s) K := by
    rw [show f s = fun x => ψ s x * (g s).inner x (raiseForm (g s) (α s) x)
        (raiseForm (g s) (α s) x) from funext fun x => by rw [← normSq_eq_inner_raiseForm] ]
    exact ((ψ s).contMDiff.continuous.mul
      (contMDiff_g_inner_of_smooth_sections _ _ _).continuous).continuousOn
  have hd (x : M) (_hx : x ∈ K) : HasDerivAt (fun s => f s x) (R x) t := by
    have h := (hψ x).mul (hnorm x)
    exact h
  obtain ⟨hInt, hDeriv⟩ := hasDerivAt_physical_setIntegral g f R hg hK hε hf hd hchart
  have hMass : testedMass g α ψ =ᶠ[𝓝 t]
      fun s => ∫ x in K, f s x ∂(riemannianVolumeMeasure I M (g s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hJt] with s hs
    change (∫ x, f s x ∂(riemannianVolumeMeasure I M (g s))) = _
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [hx, f, hz s hs]
  let P := fun x => R x - metricScalarAt G x * f t x
  have hPg : Integrable P μ := by
    have hp : K.indicator P = P := by
      funext x
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, P, R, f, hz t hJt hx, hψdot x hx]
    rw [← hp]
    exact hInt.integrable_indicator hK.isClosed.measurableSet
  let L := fun x => ψ t x * ΔG G q x
  let L' := fun x => q x * ΔG G (ψ t) x
  have hψc : HasCompactSupport (ψ t : M → ℝ) := hK.of_isClosed_subset
    (isClosed_tsupport _) (hsupp t hJt)
  have hL : Integrable L μ := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure G
    ((ψ t).contMDiff.continuous.mul (Δ_g_contMDiff G q).continuous) hψc.mul_right
  have hLc : HasCompactSupport (ΔG G (ψ t)) := by
    exact hasCompactSupport_divergence_g G (hasCompactSupport_grad_g G (ψ t) hψc)
  have hL' : Integrable L' μ := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure G
    (q.contMDiff.continuous.mul (Δ_g_contMDiff G (ψ t)).continuous) hLc.mul_left
  have hGreen := green_second_identity_of_hasCompactSupport G (ψ t).contMDiff q.contMDiff
    (Or.inl hψc)
  change (∫ x, L x - L' x ∂μ) = 0 at hGreen
  rw [integral_sub hL hL'] at hGreen
  have hIntegral : (∫ x in K, P x ∂μ) = ∫ x, P x ∂μ := by
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, P, R, f, hz t hJt hx, hψdot x hx]
  have hRate : testedEnergyRate g α ψ ψdot t =
      ∫ x, (P x - L x) + L' x ∂μ := by
    unfold testedEnergyRate
    apply integral_congr_ae
    filter_upwards with x
    dsimp [P, R, L, L', f, G]
    rw [hq]
    ring
  have hSwap : (∫ x, L x ∂μ) = ∫ x, L' x ∂μ := sub_eq_zero.mp hGreen
  unfold CompactTestEnergyAt
  rw [hRate]
  change HasDerivAt (testedMass g α ψ) (∫ x, (P - L) x + L' x ∂μ) t
  rw [integral_add (hPg.sub hL) hL']
  simp only [Pi.sub_apply, integral_sub hPg hL]
  rw [← hSwap, sub_add_cancel]
  exact (hDeriv.congr_of_eventuallyEq hMass).congr_deriv hIntegral

/-- The physical compact-test energy identity holds on every admitted slab. -/
theorem compactTestEnergyOn {a b : ℝ}
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (ψ : ℝ → C^∞⟮I, M; ℝ⟯) (ψdot : ℝ → M → ℝ) :
    CompactTestEnergyOn (a := a) (b := b) g α ψ ψdot :=
  compactTestEnergyOn_of_rate g α ψ ψdot fun t => compactTestEnergyAt g α ψ (ψdot t) t

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Interval Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating the exact physical Dirichlet rate gives the approved endpoint estimate. -/
theorem dirichletEnergyEstimate_of_rate {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ρ : C^∞⟮I, M; ℝ⟯) (c B : ℝ)
    (hRate : ∀ t, DirichletEnergyAt g α ρ c t) :
    DirichletEnergyEstimate (a := a) (b := b) g α ρ c B := by
  intro hab hB hreg hRic hInt hmass hcontinuous hWInt
  let K := {x : M | ρ x ≤ c}
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let mass := fun t => ∫ x in K, normSq (g t) (α t) x ∂(μ t)
  let energy := fun t => ∫ x in K, connectionEnergy (g t) (α t) x ∂(μ t)
  let curvature := fun t =>
    ∫ x in K, metricScalarAt (g t) x * normSq (g t) (α t) x ∂(μ t)
  let W := fun t => Real.exp (B * (b - t))
  let rate := fun t => -2 * energy t - curvature t
  let rateW := fun t => W t * (rate t - B * mass t)
  have hK : MeasurableSet K := (isClosed_le ρ.contMDiff.continuous continuous_const).measurableSet
  have hW (t : ℝ) : HasDerivAt W (-B * W t) t := by
    have h := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul B
    have hh : HasDerivAt (fun s => B * (b - s)) (-B) t := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using h
    exact hh.exp.congr_deriv (by dsimp [W]; ring)
  have hDer (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => W s * mass s) (rateW t) t := by
    obtain ⟨hN, hE, hR⟩ := hInt t ht
    have hd := hRate t (hreg t ht)
    change HasDerivAt mass
      (∫ x in K, -2 * connectionEnergy (g t) (α t) x -
        metricScalarAt (g t) x * normSq (g t) (α t) x ∂(μ t)) t at hd
    rw [integral_sub (hE.const_mul _) hR, integral_const_mul] at hd
    convert (hW t).mul hd using 1
    dsimp [rateW, rate]
    ring
  have hWc : Continuous W := Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub continuous_id))
  have hWC : ContinuousOn (fun t => W t * mass t) (Icc a b) :=
    hWc.continuousOn.mul hmass
  have hRC : ContinuousOn rateW (Icc a b) :=
    hWc.continuousOn.mul (hcontinuous.sub (continuousOn_const.mul hmass))
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hWC hDer
    (hRC.intervalIntegrable_of_Icc (μ := volume) hab.le)
  have hle (t : ℝ) (ht : t ∈ Ioo a b) : rateW t ≤ -2 * (W t * energy t) := by
    obtain ⟨hN, hE, hR⟩ := hInt t ht
    have hm : -B * mass t ≤ curvature t := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hN.const_mul _) hR hK
      intro x hx
      exact mul_le_mul_of_nonneg_right (hRic t ht x hx)
        (covectorPair_self_nonneg (g t) x (asCovector (α t) x))
    have hp : 0 ≤ W t := (Real.exp_pos _).le
    dsimp [rateW, rate]
    nlinarith [mul_le_mul_of_nonneg_left hm hp]
  have hBound : (∫ t in a..b, rateW t) ≤ ∫ t in a..b, -2 * (W t * energy t) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    have hn : Set.Ioc a b =ᵐ[volume] Set.Ioo a b := Ioo_ae_eq_Ioc.symm
    rw [setIntegral_congr_set hn, setIntegral_congr_set hn]
    apply setIntegral_mono_on
    · exact ((hRC.intervalIntegrable_of_Icc (μ := volume) hab.le).1).mono_set Ioo_subset_Ioc_self
    · exact (hWInt.const_mul (-2)).1.mono_set Ioo_subset_Ioc_self
    · exact measurableSet_Ioo
    · exact hle
  rw [hEq, intervalIntegral.integral_const_mul] at hBound
  have hWb : W b = 1 := by simp [W]
  rw [hWb, one_mul] at hBound
  change mass b + 2 * (∫ t in a..b, W t * energy t) ≤ W a * mass a
  linarith

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral of the scalar Laplacian vanishes when its spatial differential vanishes
on the compact regular sublevel's boundary. -/
theorem integral_sublevel_laplacian_eq_zero (g : SmoothRiemannianMetric I M)
    (ρ q : C^∞⟮I, M; ℝ⟯) (c : ℝ) (hK : IsCompact {x : M | ρ x ≤ c})
    (hρ : ∀ x, ρ x = c → mfderiv I 𝓘(ℝ) (ρ : M → ℝ) x ≠ 0)
    (hq : ∀ x, ρ x = c → mfderiv I 𝓘(ℝ) (q : M → ℝ) x = 0) :
    (∫ x in {x : M | ρ x ≤ c}, ΔG g q x ∂(riemannianVolumeMeasure I M g)) = 0 := by
  classical
  cases hn : Module.finrank ℝ E with
  | zero =>
    have hz (x : M) : ΔG g q x = 0 := by
      have he : IsEmpty (Fin (Module.finrank ℝ E)) :=
        ⟨fun i => (Nat.not_lt_zero i.val) (hn ▸ i.isLt)⟩
      let _ := he
      have ht : (∑ i : Fin (Module.finrank ℝ E),
          abstractHessian (I := I) g q x (smoothOrthoFrame g x i x)
            (smoothOrthoFrame g x i x)) = ΔG g q x :=
        sum_abstractHessian_orthonormal_eq_laplacian g q.contMDiff x
          (fun i => smoothOrthoFrame g x i x) (fun i => isEmptyElim i)
      simpa only [Finset.univ_eq_empty, Finset.sum_empty] using ht.symm
    simp only [hz, integral_zero]
  | succ m =>
    let e : E ≃L[ℝ] MorseModel (m + 1) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel, hn])
    obtain ⟨N, hN, hCharts, hManifold, ⟨Φ⟩⟩ :=
      DifferentialGeometry.Manifold.exists_small_diffeomorph (M := M) (I := I) e
    let _ := hN
    let _ := hCharts
    let _ := hManifold
    let J := 𝓘(ℝ, MorseModel (m + 1))
    let _ : T2Space N := Φ.toHomeomorph.symm.t2Space
    let _ : SigmaCompactSpace N := isSigmaCompact_univ_iff.mp <| by
      rw [← Φ.symm.surjective.range_eq]
      exact isSigmaCompact_range Φ.symm.continuous
    let _ : MeasurableSpace N := borel N
    let _ : BorelSpace N := ⟨rfl⟩
    let G := Diffeomorph.pullbackMetricCross g Φ
    let r : C^∞⟮J, N; ℝ⟯ := ⟨ρ ∘ Φ, ρ.contMDiff.comp Φ.contMDiff⟩
    let p : C^∞⟮J, N; ℝ⟯ := ⟨q ∘ Φ, q.contMDiff.comp Φ.contMDiff⟩
    have hreg (x : N) (hx : r x = c) : ¬ IsCriticalPointAt J r x := by
      change ¬ IsCriticalPointAt J ((ρ : M → ℝ) ∘ Φ) x
      rw [isCriticalPointAt_comp_iff (Φ.mdifferentiable (by simp) x)
        ((ρ.contMDiff (Φ x)).mdifferentiableAt (by simp))
        (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective]
      exact hρ (Φ x) hx
    have hgrad (x : N) (hx : r x = c) : gradG G p x = 0 := by
      apply gradientFun_eq_zero_of_mfderiv_eq_zero G p
      change mfderiv J 𝓘(ℝ) ((q : M → ℝ) ∘ Φ) x = 0
      rw [mfderiv_comp x ((q.contMDiff (Φ x)).mdifferentiableAt (by simp))
        (Φ.mdifferentiable (by simp) x), hq (Φ x) hx, ContinuousLinearMap.zero_comp]
    have hcomp : IsCompact {x : N | r x ≤ c} := Φ.toHomeomorph.isCompact_preimage.mpr hK
    have hInt : IntegrableOn (ΔG G p) {x : N | r x ≤ c}
        (riemannianVolumeMeasure J N G) := by
      let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts G
      exact ContinuousOn.integrableOn_compact hcomp (Δ_g_contMDiff G p).continuous.continuousOn
    have hh := integral_sublevel_divergence_eq_levelSet_flux_of_isCompact J G r c
      r.contMDiff hreg hcomp (gradG G p)
    have hz : (∫ x in {x : N | r x ≤ c}, ΔG G p x ∂(riemannianVolumeMeasure J N G)) = 0 := by
      change (∫ x in {x : N | r x ≤ c}, ΔG G p x ∂(riemannianVolumeMeasure J N G)) = _ at hh
      rw [hh]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      simp only [hgrad y.1 y.2, map_zero, mul_zero, Pi.zero_apply]
    have hΔ (x : N) : ΔG G p x = ΔG g q (Φ x) := by
      have h := laplacian_pullbackCross g Φ (x := x)
        ((q.contMDiff (Φ x)).of_le (by norm_num))
      change laplacian (LeviCivita G) G (p : N → ℝ) x =
        laplacian (LeviCivita g) g (q : M → ℝ) (Φ x) at h
      rw [laplacian_levi_eq G p.contMDiff, laplacian_levi_eq g q.contMDiff] at h
      exact h
    clear hInt
    simp only [hΔ] at hz
    rw [show riemannianVolumeMeasure J N G = Measure.map (Φ.symm : M → N)
        (riemannianVolumeMeasure I M g) from riemannianVolumeMeasure_pullback_cross g Φ] at hz
    have hMeas : MeasurableEmbedding (Φ.symm : M → N) := Φ.symm.toHomeomorph.measurableEmbedding
    rw [hMeas.setIntegral_map] at hz
    have hArg (x : M) : Φ (Φ.symm x) = x := Φ.apply_symm_apply x
    change (∫ x in Φ.symm ⁻¹' {y : N | ρ (Φ y) ≤ c},
      ΔG g q (Φ (Φ.symm x)) ∂(riemannianVolumeMeasure I M g)) = 0 at hz
    simpa only [preimage_ofPred_eq, hArg] using hz

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical flow rate on the actual Dirichlet sublevel, with zero boundary flux. -/
theorem dirichletEnergyAt (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ρ : C^∞⟮I, M; ℝ⟯) (c t : ℝ) :
    DirichletEnergyAt g α ρ c t := by
  intro h
  obtain ⟨hK, hρ, hzero, hg, hα, ε, hε, hchart⟩ := h
  let K := {x : M | ρ x ≤ c}
  let G := g t
  let μ := riemannianVolumeMeasure I M G
  let f := fun s x => normSq (g s) (α s) x
  obtain ⟨q, hq, hspace⟩ := spatialNormIdentity G (α t)
  let R := fun x => ΔG G q x - 2 * connectionEnergy G (α t) x
  have hf (s : ℝ) (_hs : s ∈ Ioo (t - ε) (t + ε)) : ContinuousOn (f s) K := by
    obtain ⟨p, hp, _⟩ := spatialNormIdentity (g s) (α s)
    have h : (p : M → ℝ) = f s := funext hp
    exact (h ▸ p.contMDiff.continuous).continuousOn
  have hd (x : M) (hx : x ∈ K) : HasDerivAt (fun s => f s x) (R x) t :=
    hasDerivAt_normSq_of_heat g α t hg x (hα x hx) q (hspace x)
  obtain ⟨hInt, hDeriv⟩ := hasDerivAt_physical_setIntegral g f R hg hK hε hf hd hchart
  have hqzero (x : M) (hx : ρ x = c) : mfderiv I 𝓘(ℝ) (q : M → ℝ) x = 0 := by
    let X := raiseForm G (α t)
    have hX : X x = 0 := by
      change metricSharp G x (asCovector (α t) x).toLinearMap = 0
      rw [hzero x hx]
      change metricSharp G x 0 = 0
      rw [metricSharp_def, map_zero]
    ext v
    have he : (q : M → ℝ) = fun y => G.inner y (X y) (X y) :=
      funext fun y => (hq y).trans (normSq_eq_inner_raiseForm G (α t) y)
    have h := mvfderiv_inner_self G X.contMDiff x v
    rw [hX, map_zero, mul_zero] at h
    rw [he]
    exact h
  have hLap := integral_sublevel_laplacian_eq_zero G ρ q c hK hρ hqzero
  let Eterm := fun x => -2 * connectionEnergy G (α t) x - metricScalarAt G x * f t x
  have hLapi : IntegrableOn (ΔG G q) K μ := by
    let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts G
    exact ContinuousOn.integrableOn_compact hK (Δ_g_contMDiff G q).continuous.continuousOn
  have hIeq : (fun x => R x - metricScalarAt G x * f t x) = fun x => ΔG G q x + Eterm x := by
    funext x
    dsimp [R, Eterm]
    ring
  have hEi : IntegrableOn Eterm K μ := by
    have heq : Eterm = fun x => (R x - metricScalarAt G x * f t x) - ΔG G q x := by
      funext x
      have h := congrFun hIeq x
      linarith
    rw [heq]
    exact hInt.sub hLapi
  change HasDerivAt (fun s => ∫ x in K, f s x ∂(riemannianVolumeMeasure I M (g s)))
    (∫ x in K, Eterm x ∂μ) t
  apply hDeriv.congr_deriv
  rw [hIeq, integral_add hLapi hEi, hLap, zero_add]

/-- The exact regular-sublevel rate supplies the integrating factor on any admitted slab. -/
theorem dirichletEnergyEstimate {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (ρ : C^∞⟮I, M; ℝ⟯) (c B : ℝ) :
    DirichletEnergyEstimate (a := a) (b := b) g α ρ c B :=
  dirichletEnergyEstimate_of_rate g α ρ c B (dirichletEnergyAt g α ρ c)

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem scalar_wedge_in_fiber {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (f : V [⋀^Fin 0]→L[ℝ] ℝ) (a : V [⋀^Fin k]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.wedgeProduct f a (ContinuousLinearMap.mul ℝ ℝ)).domDomCongr
      (finCongr (Nat.zero_add k)) = f 0 • a := by
  classical
  let e : Fin (0 + k) ≃ Fin k := finCongr (Nat.zero_add k)
  let A := a.domDomCongr e.symm
  have ht : ContinuousAlternatingMap.tensorProductMap f a (ContinuousLinearMap.mul ℝ ℝ) =
      (f 0 • A).toContinuousMultilinearMap := by
    ext w
    rw [ContinuousAlternatingMap.tensorProductMap_apply, ContinuousLinearMap.mul_apply']
    rw [Subsingleton.elim (w ∘ Fin.castAdd _) (0 : Fin 0 → V)]
    change f 0 * a (w ∘ Fin.natAdd 0) = f 0 * a (w ∘ e.symm)
    have he : (Fin.natAdd 0 : Fin k → Fin (0 + k)) = e.symm := by
      funext i
      apply Fin.ext
      simp [e, Fin.natAdd]
    rw [he]
  ext v
  rw [ContinuousAlternatingMap.domDomCongr_apply,
    ContinuousAlternatingMap.wedge_product_eq_alternatization, ht]
  have h := congrArg (fun L : V [⋀^Fin (0 + k)]→L[ℝ] ℝ => L (v ∘ e))
    (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap (f 0 • A))
  have hcard : Fintype.card (Equiv.Perm (Fin (0 + k))) = k.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin, Nat.zero_add]
  simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply, hcard] at h
  rw [ContinuousMultilinearMap.alternatization_apply_apply] at h
  have he : (v ∘ e) ∘ e.symm = v := by
    funext i
    exact congrArg v (e.apply_symm_apply i)
  have hw : A (v ∘ e) = a v := by
    change a ((v ∘ e) ∘ e.symm) = a v
    rw [he]
  rw [hw] at h
  change _ = f 0 * a v
  simp only [Nat.factorial_zero, one_mul]
  simpa only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.coe_coe, smul_eq_mul, e, Function.comp_def] using h

/-- A degree-zero wedge evaluates as ordinary scalar multiplication after reindexing. -/
theorem wedge_ofFunctionMap_apply {k : ℕ} (χ : C^∞⟮I, M; ℝ⟯)
    (α : DifferentialForm I M k) (x : M) :
    ContinuousAlternatingMap.domDomCongr (finCongr (Nat.zero_add k))
      (DifferentialForm.wedge (DifferentialForm.ofFunctionMap χ) α x) = χ x • α x := by
  have hf : DifferentialForm.ofFunctionMap χ x 0 = χ x :=
    congrFun (DifferentialForm.toFunction_ofFunction χ χ.contMDiff) x
  have h := scalar_wedge_in_fiber (DifferentialForm.ofFunctionMap χ x) (α x)
  exact h.trans (congrArg (fun t : ℝ => t • α x) hf)

/-- The pointwise covector of the approved scalar wedge is scalar multiplication. -/
theorem asCovector_multiply (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1) (x : M) :
    asCovector (multiply χ α) x = χ x • asCovector α x := by
  ext v
  have h := wedge_ofFunctionMap_apply χ α x
  change multiply χ α x = χ x • α x at h
  simp only [asCovector_apply, h, smul_apply, ContinuousAlternatingMap.smul_apply]

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]

/-- Both exact cutoff product rules use the approved unmodified d and delta. -/
theorem cutoffProductRules (g : SmoothRiemannianMetric I M) : CutoffProductRules g := by
  intro χ α x
  constructor
  · have h := congrArg
      (fun β : DifferentialForm I M 2 => β x)
      (DifferentialForm.exteriorDerivative_wedge (DifferentialForm.ofFunctionMap χ) α)
    have ha : (finCongr (Nat.add_assoc 0 1 1) : Fin 2 ≃ Fin 2) = Equiv.refl _ := by
      ext i
      rfl
    have hb : (Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 1) : Fin 2 ≃ Fin 2) =
        Equiv.refl _ := by
      ext i
      rfl
    simp only [ha, hb, DifferentialForm.reindex_apply, DifferentialForm.add_apply,
      pow_zero, one_smul, ContinuousAlternatingMap.domDomCongr_refl] at h
    have hs := wedge_ofFunctionMap_apply χ (DifferentialForm.exteriorDerivative α) x
    change DifferentialForm.wedge (DifferentialForm.ofFunctionMap χ)
      (DifferentialForm.exteriorDerivative α) x = _ at hs
    rw [hs] at h
    exact h.trans (add_comm _ _)
  · have hraise : raiseForm g (multiply χ α) =
        smoothSmul (I := I) χ χ.contMDiff (raiseForm g α) := by
      apply ContMDiffSection.ext
      intro y
      change metricSharp g y (asCovector (multiply χ α) y).toLinearMap =
        χ y • metricSharp g y (asCovector α y).toLinearMap
      rw [asCovector_multiply]
      change (metricFlatMap g y).symm (χ y • (asCovector α y).toLinearMap) = _
      exact map_smul (metricFlatMap g y).symm _ _
    rw [deltaOne_eq_neg_divergence, hraise, divergence_g_smoothSmul,
      deltaOne_eq_neg_divergence]
    have ht : tangentSectionAction (raiseForm g α) χ x =
        covectorPair g x (asCovector (dFunction χ) x) (asCovector α x) := by
      rw [covectorPair, asCovector_dFunction]
      rfl
    rw [ht, ← show covectorPair g x (asCovector α x) (asCovector (dFunction χ) x) =
        covectorPair g x (asCovector (dFunction χ) x) (asCovector α x) from by
      simp only [covectorPair_eq_sum, mul_comm] ]
    unfold covectorPair
    ring

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem wedge_one_fiber {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V [⋀^Fin 1]→L[ℝ] ℝ) (u v : V) :
    ContinuousAlternatingMap.wedgeProduct a b (ContinuousLinearMap.mul ℝ ℝ) ![u, v] =
      a (fun _ => u) * b (fun _ => v) - a (fun _ => v) * b (fun _ => u) := by
  classical
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ : τ ≠ 1 := by
    intro h
    have h₀ := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
    simp [τ] at h₀
  have hP : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Fintype.card_perm, hτ.symm]
  rw [ContinuousAlternatingMap.wedge_product_eq_alternatization,
    MultilinearMap.alternatization_apply, hP, Finset.sum_insert (by simp [hτ.symm]),
    Finset.sum_singleton]
  have h₀ (σ : Equiv.Perm (Fin 2)) :
      (ContinuousAlternatingMap.tensorProductMap a b
        (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap.domDomCongr σ ![u, v] =
      a (fun _ => ![u, v] (σ 0)) * b (fun _ => ![u, v] (σ 1)) := by
    rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
      ContinuousAlternatingMap.tensorProductMap_apply, ContinuousLinearMap.mul_apply']
    have hl : (fun i => ![u, v] (σ i)) ∘ Fin.castAdd 1 =
        (fun _ : Fin 1 => ![u, v] (σ 0)) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have hr : (fun i => ![u, v] (σ i)) ∘ Fin.natAdd 1 =
        (fun _ : Fin 1 => ![u, v] (σ 1)) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [hl, hr]
  simp only [Nat.factorial_one, one_mul, Nat.cast_one, inv_one, one_smul, h₀,
    Equiv.Perm.sign_one, τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    sub_eq_add_neg]
  change _ + (-1 : ℤˣ) • ((a fun _ => v) * (b fun _ => u)) = _
  rw [Units.smul_def]
  change _ + (-1 : ℤ) • ((a fun _ => v) * (b fun _ => u)) = _
  rw [neg_one_zsmul]
  rfl

/-- The genuine degree-one wedge is the two-slot determinant. -/
theorem wedge_one_apply (α β : DifferentialForm I M 1) (x : M) (u v : TangentSpace I x) :
    DifferentialForm.wedge α β x ![u, v] =
      asCovector α x u * asCovector β x v - asCovector α x v * asCovector β x u :=
  wedge_one_fiber (α x) (β x) u v

variable [FiniteDimensional ℝ E]

/-- The wedge energy is bounded by twice the product of the covector energies. -/
theorem twoFormPair_wedge_self_le (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    twoFormPair g x (DifferentialForm.wedge α β) (DifferentialForm.wedge α β) ≤
      2 * normSq g α x * normSq g β x := by
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let a := fun i => asCovector α x (B i)
  let b := fun i => asCovector β x (B i)
  have hf (i j : Fin (Module.finrank ℝ E)) :
      DifferentialForm.wedge α β x ![B i, B j] = a i * b j - a j * b i :=
    wedge_one_apply α β x (B i) (B j)
  have hb (i j : Fin (Module.finrank ℝ E)) :
      (a i * b j - a j * b i) * (a i * b j - a j * b i) ≤
        2 * ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) := by
    nlinarith [sq_nonneg (a i * b j + a j * b i)]
  rw [normSq, normSq, covectorPair_eq_sum, covectorPair_eq_sum]
  change (1 / 2 : ℝ) * (∑ i, ∑ j, DifferentialForm.wedge α β x ![B i, B j] *
    DifferentialForm.wedge α β x ![B i, B j]) ≤
    2 * (∑ i, a i * a i) * (∑ i, b i * b i)
  simp only [hf]
  have htranspose : (∑ i, ∑ j, (a j * a j) * (b i * b i)) =
      ∑ i, ∑ j, (a i * a i) * (b j * b j) := Finset.sum_comm
  have hprod : (∑ i, ∑ j, (a i * a i) * (b j * b j)) =
      (∑ i, a i * a i) * (∑ j, b j * b j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  calc
    _ ≤ (1 / 2 : ℝ) * (∑ i, ∑ j,
      2 * ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j) (by norm_num)
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [htranspose, hprod]
      rw [← Finset.sum_mul]
      ring

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle FiberBundle Filter Manifold
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The nonnegative square is zero exactly when the actual one-form covector is zero. -/
theorem normSq_eq_zero_iff (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    normSq g α x = 0 ↔ asCovector α x = 0 := by
  rw [normSq_eq_inner_raiseForm]
  let v := raiseForm g α x
  change g.inner x v v = 0 ↔ _
  constructor
  · intro hv
    have h0 : v = 0 := by
      by_contra hn
      exact (g.pos x v hn).ne' hv
    ext w
    rw [← metricFlat_raiseForm g α]
    change g.inner x v w = 0
    rw [h0, map_zero, zero_apply]
  · intro h
    have hv : v = 0 := by
      change metricSharp g x (asCovector α x).toLinearMap = 0
      rw [h]
      change metricSharp g x 0 = 0
      rw [metricSharp_def, map_zero]
    simp [hv]

/-- The norm of the degree-two component is nonnegative at every point. -/
theorem twoFormPair_self_nonneg (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2)
    (x : M) : 0 ≤ twoFormPair g x β β :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

variable [T2Space M]

private theorem twoFormPair_self_eq_fixed (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 2) (p x : M)
    (hx : x ∈ smoothOrthoFrameNeighborhood (I := I) p) :
    twoFormPair g x β β = (1 / 2 : ℝ) * ∑ i : Fin (Module.finrank ℝ E), ∑ j,
      β x ![hodgeFrame g p i x, hodgeFrame g p j x] *
      β x ![hodgeFrame g p i x, hodgeFrame g p j x] := by
  classical
  let U := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let V := fun i : Fin (Module.finrank ℝ E) => hodgeFrame g p i x
  let hbase := smoothOrthoFrameNeighborhood_subset_baseSet (I := I) (M := M) p hx
  have hU (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (U i) (U j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hV (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (V i) (V j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal g p hx i j
  let C (v : TangentSpace I x) : Covector (I := I) x :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm ((β x).curryLeft v)
  have hC (v w : TangentSpace I x) : C v w = β x ![v, w] := by
    have h := ContinuousAlternatingMap.curryLeft_apply_apply (β x) v (fun _ : Fin 1 => w)
    have he : Matrix.vecCons v (fun _ : Fin 1 => w) = ![v, w] := by
      funext i
      fin_cases i <;> rfl
    exact h.trans (congrArg (fun z => β x z) he)
  have htr (v : TangentSpace I x) :
      (∑ j, C v (U j) * C v (U j)) = ∑ j, C v (V j) * C v (V j) := by
    let D : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) := (C v).smulRight (C v)
    have h := (orthonormal_basis_bilin_trace_chartα g p hbase D U hU).trans
      (orthonormal_basis_bilin_trace_chartα g p hbase D V hV).symm
    exact h
  have hs (v w : TangentSpace I x) : C v w = -C w v := by
    rw [hC, hC]
    have h := (β x).map_swap (v := ![w, v]) (i := 0) (j := 1) (by decide)
    have he : ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, w] := by
      funext i
      fin_cases i <;> simp
    rw [he] at h
    exact h
  change (1 / 2 : ℝ) * (∑ i, ∑ j, β x ![U i, U j] * β x ![U i, U j]) =
    (1 / 2 : ℝ) * (∑ i, ∑ j, β x ![V i, V j] * β x ![V i, V j])
  simp only [← hC]
  congr 1
  calc
    (∑ i, ∑ j, C (U i) (U j) * C (U i) (U j)) =
        ∑ i, ∑ j, C (U i) (V j) * C (U i) (V j) :=
      Finset.sum_congr rfl (fun i _ => htr (U i))
    _ = ∑ j, ∑ i, C (V j) (U i) * C (V j) (U i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [hs (U i) (V j), neg_mul_neg]
    _ = ∑ j, ∑ i, C (V j) (V i) * C (V j) (V i) :=
      Finset.sum_congr rfl (fun j _ => htr (V j))

/-- The degree-two square has continuous evaluations on any fixed local orthonormal frame. -/
theorem twoFormPair_self_continuous (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 2) :
    Continuous (fun x => twoFormPair g x β β) := by
  rw [continuous_iff_continuousAt]
  intro p
  let f (i j : Fin (Module.finrank ℝ E)) (x : M) :=
    β x ![hodgeFrame g p i x, hodgeFrame g p j x]
  have hf (i j : Fin (Module.finrank ℝ E)) : Continuous (f i j) := by
    have h := cotangentCov_pairing_contMDiff (asCovector_contMDiff (contractTwoForm β
      (hodgeFrame g p i))) (hodgeFrame g p j).contMDiff
    have he : (fun x => asCovector (contractTwoForm β (hodgeFrame g p i)) x
        (hodgeFrame g p j x)) = f i j :=
      funext fun x => asCovector_contractTwoForm β (hodgeFrame g p i) x (hodgeFrame g p j x)
    rw [he] at h
    exact h.continuous
  have hc : Continuous (fun x => (1 / 2 : ℝ) * ∑ i, ∑ j, f i j x * f i j x) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hf i j).mul (hf i j))
  apply hc.continuousAt.congr
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) p] with x hx
  exact (twoFormPair_self_eq_fixed g β p x hx).symm

variable [I.Boundaryless] [BoundarylessManifold I M]

omit [T2Space M] [I.Boundaryless] in
/-- The full graph norm is a sum of three nonnegative quantities. -/
theorem formGraphSq_nonneg (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) : 0 ≤ formGraphSq g α x :=
  add_nonneg (add_nonneg (covectorPair_self_nonneg g x (asCovector α x))
    (twoFormPair_self_nonneg g (DifferentialForm.exteriorDerivative α) x)) (sq_nonneg _)

/-- The actual physical form graph norm is continuous on every smooth form. -/
theorem formGraphSq_continuous (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    Continuous (formGraphSq g α) := by
  obtain ⟨q, hq, _⟩ := spatialNormIdentity g α
  obtain ⟨r, hr, _⟩ := deltaOne_smooth_realization g α
  have hn : Continuous (normSq g α) := (funext hq) ▸ q.contMDiff.continuous
  have hd : Continuous (deltaOne g α) := (funext hr) ▸ r.contMDiff.continuous
  exact (hn.add (twoFormPair_self_continuous g (DifferentialForm.exteriorDerivative α))).add
    (hd.pow 2)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
/-- Exterior derivatives and trace differences use the actual differential-form subtraction. -/
theorem exteriorDerivative_sub_one (α β : DifferentialForm I M 1) :
    DifferentialForm.exteriorDerivative (α - β) =
      DifferentialForm.exteriorDerivative α - DifferentialForm.exteriorDerivative β := by
  rw [sub_eq_add_neg, DifferentialForm.exteriorDerivative_add, sub_eq_add_neg,
    ← neg_one_smul ℝ β, DifferentialForm.exteriorDerivative_smul, neg_one_smul]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Pointwise evaluation of a difference uses the same continuous cotangent fiber. -/
theorem asCovector_sub (α β : DifferentialForm I M 1) (x : M) :
    asCovector (α - β) x = asCovector α x - asCovector β x := by
  ext v
  rw [sub_apply, asCovector_apply, DifferentialForm.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, neg_one_smul]
  rfl

omit [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The fixed metric negative trace is linear on smooth forms. -/
theorem deltaOne_sub (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 1) (x : M) :
    deltaOne g (α - β) x = deltaOne g α x - deltaOne g β x := by
  let D := cotangentCov (LeviCivita g)
  have hα : MDiffAtCotangent (asCovector α) x :=
    ((asCovector_contMDiff α) x).mdifferentiableAt (by simp)
  have hβ : MDiffAtCotangent (asCovector β) x :=
    ((asCovector_contMDiff β) x).mdifferentiableAt (by simp)
  have hsub : asCovector (α - β) = asCovector α - asCovector β :=
    funext fun z => asCovector_sub α β z
  have hn : MDiffAtCotangent (asCovector (-β)) x :=
    ((asCovector_contMDiff (-β)) x).mdifferentiableAt (by simp)
  have hneg : asCovector (-β) = (fun _ : M => (-1 : ℝ)) • asCovector β := by
    funext y
    ext v
    change asCovector (-β) y v = ((-1 : ℝ) • asCovector β y) v
    simp only [asCovector_apply, DifferentialForm.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_apply]
  have hN := D.isCovariantDerivativeOnUniv.leibniz hβ
    (mdifferentiableAt_const (c := (-1 : ℝ))) (Set.mem_univ x)
  have hAdd : asCovector α - asCovector β = asCovector α + asCovector (-β) := by
    rw [hneg, sub_eq_add_neg]
    congr 1
    funext y
    exact (neg_one_smul ℝ (asCovector β y)).symm
  have hD : D (asCovector α - asCovector β) x = D (asCovector α) x - D (asCovector β) x := by
    rw [hAdd, D.isCovariantDerivativeOnUniv.add hα hn (Set.mem_univ x), hneg, hN]
    simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero, neg_one_smul]
    rw [sub_eq_add_neg]
  unfold deltaOne
  rw [hsub, hD]
  simp only [sub_apply, Finset.sum_sub_distrib]
  ring

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem covectorPair_sq_le (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    covectorPair g x a b ^ 2 ≤ covectorPair g x a a * covectorPair g x b b := by
  simp only [covectorPair_eq_sum, ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => a (smoothOrthoFrame g x i x)) (fun i => b (smoothOrthoFrame g x i x))

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The exact one-form square is the scalar gradient square. -/
theorem normSq_dFunction (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    normSq g (dFunction f) x = normGradSqFun g f x := by
  rw [normSq_eq_inner_raiseForm]
  change g.inner x (raiseForm g (dFunction f) x) (raiseForm g (dFunction f) x) =
    g.inner x (gradFun g f x) (gradFun g f x)
  have h : raiseForm g (dFunction f) x = gradFun g f x := by
    change metricSharp g x (asCovector (dFunction f) x).toLinearMap = _
    rw [asCovector_dFunction]
    rfl
  rw [h]

omit [SigmaCompactSpace M] in
private theorem cutoff_form_error_le (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M 1) (x : M) {B : ℝ}
    (hB : normSq g α x ≤ B ^ 2) :
    formGraphSq g (multiply χ α - α) x ≤
      2 * ((χ x - 1)^2 * formGraphSq g α x) + 6 * B ^ 2 * normGradSqFun g χ x := by
  let c := χ x - 1
  let β : DifferentialForm I M 2 := DifferentialForm.exteriorDerivative α
  let wedgeTerm : DifferentialForm I M 2 := DifferentialForm.wedge (dFunction χ) α
  let a := asCovector α x
  let d := asCovector (dFunction χ) x
  let err := multiply χ α - α
  obtain ⟨hD, hδ⟩ := cutoffProductRules g χ α x
  have hN : normSq g err x = c ^ 2 * normSq g α x := by
    have he : asCovector err x = c • a := by
      change asCovector (multiply χ α - α) x = _
      rw [asCovector_sub, asCovector_multiply]
      simp only [c, a, sub_smul, one_smul]
    change covectorPair g x (asCovector err x) (asCovector err x) = _
    rw [he, covectorPair_eq_sum, normSq, covectorPair_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, smul_eq_mul]
    ring
  have heD : DifferentialForm.exteriorDerivative err x = c • β x + wedgeTerm x := by
    change DifferentialForm.exteriorDerivative (multiply χ α - α) x = _
    rw [exteriorDerivative_sub_one, DifferentialForm.sub_apply, neg_one_smul]
    change DifferentialForm.exteriorDerivative (multiply χ α) x + -(β x) = _
    rw [hD]
    change χ x • β x + wedgeTerm x + -(β x) = (χ x - 1) • β x + wedgeTerm x
    module
  have hD2 : twoFormPair g x (DifferentialForm.exteriorDerivative err)
      (DifferentialForm.exteriorDerivative err) ≤
        2 * (c ^ 2 * twoFormPair g x β β) + 2 * twoFormPair g x wedgeTerm wedgeTerm := by
    unfold twoFormPair
    simp only [heD, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    let F := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
    let u := fun i j => β x ![F i, F j]
    let v := fun i j => wedgeTerm x ![F i, F j]
    have hpoint (i j : Fin (Module.finrank ℝ E)) :
        (c * u i j + v i j) * (c * u i j + v i j) ≤
          (2 * c ^ 2) * (u i j * u i j) + 2 * (v i j * v i j) := by
      nlinarith [sq_nonneg (c * u i j - v i j)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j) (by norm_num))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1 / 2 : ℝ) * ((2 * c ^ 2) * (∑ i, ∑ j, u i j * u i j) +
      2 * (∑ i, ∑ j, v i j * v i j)) ≤
      2 * (c ^ 2 * ((1 / 2 : ℝ) * (∑ i, ∑ j, u i j * u i j))) +
      2 * ((1 / 2 : ℝ) * (∑ i, ∑ j, v i j * v i j))
    exact le_of_eq (by ring)
  have hδ2 : (deltaOne g err x)^2 ≤
      2 * (c ^ 2 * (deltaOne g α x)^2) + 2 * covectorPair g x a d ^ 2 := by
    change (deltaOne g (multiply χ α - α) x)^2 ≤ _
    rw [deltaOne_sub, hδ]
    change (χ x * deltaOne g α x - covectorPair g x a d - deltaOne g α x)^2 ≤ _
    dsimp [c]
    nlinarith [sq_nonneg ((χ x - 1) * deltaOne g α x + covectorPair g x a d)]
  have hwedgeTerm : twoFormPair g x wedgeTerm wedgeTerm ≤ 2 * (B ^ 2 * normGradSqFun g χ x) := by
    have h := twoFormPair_wedge_self_le g (dFunction χ) α x
    change twoFormPair g x wedgeTerm wedgeTerm ≤ _ at h
    rw [normSq_dFunction] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hB (normGradSqFun_nonneg g χ x)])
  have hδc : covectorPair g x a d ^ 2 ≤ B ^ 2 * normGradSqFun g χ x := by
    refine (covectorPair_sq_le g x a d).trans ?_
    change normSq g α x * normSq g (dFunction χ) x ≤ _
    rw [normSq_dFunction]
    exact mul_le_mul_of_nonneg_right hB (normGradSqFun_nonneg g χ x)
  have hNa : 0 ≤ c ^ 2 * normSq g α x :=
    mul_nonneg (sq_nonneg _) (covectorPair_self_nonneg g x a)
  change normSq g err x + twoFormPair g x (DifferentialForm.exteriorDerivative err)
    (DifferentialForm.exteriorDerivative err) + (deltaOne g err x)^2 ≤ _
  rw [hN]
  unfold formGraphSq
  change _ ≤ 2 * (c ^ 2 * (normSq g α x + twoFormPair g x β β + (deltaOne g α x)^2)) + _
  nlinarith

/-- The exact C5 cutoff sequence converges in the physical joint form norm. -/
theorem sameCutoffFormCore {a b : ℝ} (g : Icc a b → SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) : SameCutoffFormCore g L := by
  intro h t α B hB hα hform
  obtain ⟨hsupp, hχ, hpoint, _, _, _, C, hC, hest⟩ := h
  let G := g t
  let μ := riemannianVolumeMeasure I M G
  let χ := fun r : ℕ => DifferentialGeometry.Analysis.sublevelCutoff L ((r : ℝ) + 1)
  let F := fun r x => (χ r x - 1)^2 * formGraphSq G α x
  let J := fun r x => formGraphSq G (multiply (χ r) α - α) x
  have hF0 (r : ℕ) (x : M) : 0 ≤ F r x :=
    mul_nonneg (sq_nonneg _) (formGraphSq_nonneg G α x)
  have hFle (r : ℕ) (x : M) : ‖F r x‖ ≤ formGraphSq G α x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 r x)]
    have h1 : (χ r x - 1)^2 ≤ 1 := by
      rcases hχ r x with ⟨h0, h1⟩
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    exact mul_le_of_le_one_left (formGraphSq_nonneg G α x) h1
  have hFm (r : ℕ) : AEStronglyMeasurable (F r) μ :=
    (((χ r).contMDiff.continuous.sub continuous_const).pow 2).aestronglyMeasurable.mul
      hform.aestronglyMeasurable
  have hFi (r : ℕ) : Integrable (F r) μ :=
    hform.mono' (hFm r) (ae_of_all _ (hFle r))
  have hJ0 (r : ℕ) (x : M) : 0 ≤ J r x := formGraphSq_nonneg G _ x
  have hJle (r : ℕ) (x : M) : J r x ≤
      2 * F r x + 6 * B ^ 2 * normGradSqFun G (χ r) x :=
    cutoff_form_error_le G (χ r) α x (hα x)
  have hJi (r : ℕ) : Integrable (J r) μ := by
    have hg := (hest t r).1
    have hi := (hFi r).const_mul 2 |>.add (hg.const_mul (6 * B ^ 2))
    apply hi.mono' (formGraphSq_continuous G _).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hJ0 r x)]
      exact hJle r x
  refine ⟨?_, hJi, ?_⟩
  · intro r
    apply IsCompact.of_isClosed_subset (hsupp r).1 isClosed_closure
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro hzero
    apply hx
    rw [asCovector_multiply, hzero, zero_smul]
  · have hFconv : Tendsto (fun r => ∫ x, F r x ∂μ) atTop (𝓝 0) := by
      have hh := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ))
        (formGraphSq G α) hFm hform (fun r => ae_of_all _ (hFle r)) ?_
      · simpa only [integral_zero] using hh
      · apply ae_of_all
        intro x
        have he := ((hpoint x).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2 |>.mul
          (tendsto_const_nhds (x := formGraphSq G α x))
        simpa only [F, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] using he
    have hk : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hbound : Tendsto
        (fun r => 2 * (∫ x, F r x ∂μ) + 6 * B ^ 2 * C / ((r : ℝ) + 1)^2) atTop (𝓝 0) := by
      have hh := (hFconv.const_mul 2).add ((hk.pow 2).const_mul (6 * B ^ 2 * C))
      simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, inv_pow,
        div_eq_mul_inv] using hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun r => integral_nonneg (hJ0 r)) ?_
    intro r
    obtain ⟨hgrad, hgradle, _, _⟩ := hest t r
    have hh := integral_mono (hJi r)
      ((hFi r).const_mul 2 |>.add (hgrad.const_mul (6 * B ^ 2))) (hJle r)
    let U : M → ℝ := fun x => 2 * F r x
    let V : M → ℝ := fun x => 6 * B ^ 2 * normGradSqFun G (χ r) x
    have hU : Integrable U μ := (hFi r).const_mul 2
    have hV : Integrable V μ := hgrad.const_mul (6 * B ^ 2)
    change (∫ x, J r x ∂μ) ≤ ∫ x, U x + V x ∂μ at hh
    rw [integral_add hU hV] at hh
    dsimp [U, V] at hh
    rw [integral_const_mul, integral_const_mul] at hh
    refine hh.trans ?_
    calc
      _ ≤ 2 * (∫ x, F r x ∂μ) + 6 * B ^ 2 * (C / ((r : ℝ) + 1)^2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hgradle
          (show 0 ≤ 6 * B ^ 2 by positivity)) _
      _ = _ := by ring

end

end DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Geometry.Riemannian.Forms

section

open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

/-- The full canonical covector Hodge theorem on the actual manifold and metric family. -/
theorem completeIdentification : CompleteIdentification (I := I) (M := M) := by
  refine ⟨?_, ?_, ?_, dirichletEnergyAt, ?_, ?_⟩
  · intro g
    exact ⟨covectorIdentification g, exactCompatibility g, cutoffProductRules g,
      connectionControlsFormEnergy g, spatialNormIdentity g, parallelJCompatibility g⟩
  · intro g t hg
    exact ⟨inverseMetricVariation g t hg, fun α hα =>
      ⟨normEvolution g α t hg hα, fun ψ ψdot => compactTestEnergyAt g α ψ ψdot t hg hα⟩⟩
  · intro a b
    exact compactTestEnergyOn (a := a) (b := b)
  · intro a b
    exact dirichletEnergyEstimate (a := a) (b := b)
  · intro a b
    exact sameCutoffFormCore (a := a) (b := b)

end

end DifferentialGeometry.Geometry.Riemannian.Forms
