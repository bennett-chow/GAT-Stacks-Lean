/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Complex.CanonicalKahlerRicciCompatibility
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import DifferentialGeometry.Geometry.Operator.Hessian.Basic
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.RegularSublevel
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport
import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
import Mathlib.LinearAlgebra.Trace
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth
import DifferentialGeometry.Analysis.Integration.Measure.ModelChange

/-! # Physical Kähler Dirichlet Hessian identities -/
noncomputable section
open Bundle Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The canonical real smooth structure underlying the original complex atlas. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal original tangent bilinear tensor carrier. -/
abbrev BilinearField := ∀ x : M,
  TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ

/-- The actual Kähler premise; parallelism and Ricci invariance are not new inputs. -/
def IsKahler (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ComplexDifferential.CanonicalKahler.Hermitian g ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0

/-- J averaging of the actual Levi-Civita Hessian. -/
def hermitianHessian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : M → ℝ) : BilinearField (E := E) (M := M) := fun x =>
  (1 / 2 : ℝ) • (hessFun g v x + (hessFun g v x).compl₁₂
    (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    (ComplexManifold.canonicalRealTangentJ x).toLinearMap)

/-- Physical Hilbert-Schmidt pairing in the native g-orthonormal frame.
The complete contract proves independence of every orthonormal basis. -/
def tensorPair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    B x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x j) *
      C x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x j)

/-- Physical squared norm, without a chart-basis surrogate. -/
def tensorSq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (x : M) : ℝ := tensorPair g B B x

/-- Raising by the actual positive metric. -/
def raised (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (metricFlatMap g x).symm.toLinearMap.comp (B x)

/-- Covariant derivative evaluated using the canonical smooth tangent extensions.
The derivative is defined by the actual Levi-Civita product rule. -/
def nablaBilinear (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (x : M)
    (X Y Z : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  let Y' := smoothExtensionTangent (I := 𝓘(ℝ, E)) x Y
  let Z' := smoothExtensionTangent (I := 𝓘(ℝ, E)) x Z
  mvfderiv 𝓘(ℝ, E) (fun y => B y (Y' y) (Z' y)) x X -
    B x (LeviCivita g Y' x X) Z - B x Y (LeviCivita g Z' x X)

/-- Physical divergence of a bilinear tensor, contracting the first two slots. -/
def tensorDiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (x : M)
    (Y : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), nablaBilinear g B x
    (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i) Y

/-- The actual vector field whose divergence gives the Dirichlet identity. -/
def fluxValue (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  (ΔG g v x / 2) • gradientFun g v x -
    raised g (hermitianHessian g v) x (gradientFun g v x)

/-- Bulk density with the real/complex factor two explicit. -/
def bulkGap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : ℝ :=
  (ΔG g v x) ^ 2 / 2 - tensorSq g (hermitianHessian g v) x

/-- Literal regular-value premise on the original manifold. -/
def RegularLevel (rho : M → ℝ) (a : ℝ) : Prop :=
  ∀ x : M, rho x = a → ¬ Topology.Morse.IsCriticalPointAt 𝓘(ℝ, E) rho x

/-- The exact original level subtype, not a replacement manifold. -/
abbrev Level (rho : M → ℝ) (a : ℝ) := {x : M // rho x = a}
/-- Original compact sublevel. -/
def domain (rho : M → ℝ) (a : ℝ) : Set M := {x | rho x ≤ a}
/-- The induced hypersurface model; rank zero is handled separately. -/
abbrev BoundaryModel := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
private local instance (rho : M → ℝ) (a : ℝ) : MeasurableSpace (Level rho a) :=
  borel (Level rho a)
private local instance (rho : M → ℝ) (a : ℝ) : BorelSpace (Level rho a) := ⟨rfl⟩

/-- Geometric boundary data only: the induced metric is forced by the original inclusion.
No flux, inequality, integration identity or assumed normal occurs as a field. -/
structure BoundaryData (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : M → ℝ) (a : ℝ) where
  /-- The boundary atlas on the literal level subtype. -/
  charts : ChartedSpace (BoundaryModel (E := E)) (Level rho a)
  /-- Smooth compatibility of the boundary atlas. -/
  smooth : letI := charts; IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a)
  /-- The smooth positive metric on that boundary atlas. -/
  metric : letI := charts; letI := smooth;
    SmoothRiemannianMetric 𝓘(ℝ, BoundaryModel (E := E)) (Level rho a)
  /-- Smoothness of the original subtype inclusion. -/
  inclusion_smooth : letI := charts; letI := smooth;
    ContMDiff 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E) ∞
      (fun y : Level rho a => y.val)
  /-- Injectivity of the tangent map of the original inclusion. -/
  inclusion_injective_derivative : letI := charts; letI := smooth;
    ∀ y : Level rho a, Function.Injective
      (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E) (fun z : Level rho a => z.val) y)
  /-- The tangent image is exactly the original defining differential kernel. -/
  tangent_range : letI := charts; letI := smooth;
    ∀ y : Level rho a,
      Set.range (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E)
        (fun z : Level rho a => z.val) y) =
        {Y : TangentSpace 𝓘(ℝ, E) y.val | mvfderiv 𝓘(ℝ, E) rho y.val Y = 0}
  /-- The boundary inner product is induced by the original ambient metric. -/
  induced_inner : letI := charts; letI := smooth;
    ∀ (y : Level rho a) (Y Z : TangentSpace 𝓘(ℝ, BoundaryModel (E := E)) y),
      metric.inner y Y Z = g.inner y.val
        (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E)
          (fun z : Level rho a => z.val) y Y)
        (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E)
          (fun z : Level rho a => z.val) y Z)

/-- The actual Riemannian volume of the produced induced hypersurface metric. -/
def surfaceMeasure (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {rho : M → ℝ} {a : ℝ} (B : BoundaryData g rho a) : Measure (Level rho a) :=
  letI := B.charts
  letI := B.smooth
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  letI : LocallyCompactSpace (Level rho a) :=
    ChartedSpace.locallyCompactSpace (BoundaryModel (E := E)) (Level rho a)
  letI : SecondCountableTopology (Level rho a) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  letI : SigmaCompactSpace (Level rho a) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  riemannianVolumeMeasure 𝓘(ℝ, BoundaryModel (E := E)) (Level rho a) B.metric

/-- A total formula only; the unit-normal assertion is produced solely
at regular boundary points. -/
def normalValue (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : M → ℝ) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  (Real.sqrt (normGradSqFun g rho x))⁻¹ • gradientFun g rho x

/-- Literal outward boundary density. -/
def boundaryDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : ℝ :=
  (mvfderiv 𝓘(ℝ, E) v x (normalValue g rho x)) ^ 2 /
    Real.sqrt (normGradSqFun g rho x) *
      (ΔG g rho x / 2 - hermitianHessian g rho x
        (normalValue g rho x) (normalValue g rho x))

/-- Levi positivity only on the actual complex tangent subspace. -/
def LeviNonnegative (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : M → ℝ) (a : ℝ) : Prop :=
  ∀ x : M, rho x = a → ∀ Y : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) rho x Y = 0 →
    mvfderiv 𝓘(ℝ, E) rho x (ComplexManifold.canonicalRealTangentJ x Y) = 0 →
    0 ≤ hermitianHessian g rho x Y Y

/-- Actual Ricci bilinear tensor in the same carrier. -/
def ricciBilinear (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    BilinearField (E := E) (M := M) := fun x => ricciTensorBilin g x

/-- The physical tensor bridge and exact curvature-cancelled divergence are outputs. -/
def LocalContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ (B C : BilinearField (E := E) (M := M)) (x : M) (n : ℕ)
    (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x)),
    (∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
      tensorPair g B C x = ∑ i, ∑ j, B x (e i) (e j) * C x (e i) (e j)) ∧
  (∀ (B C : BilinearField (E := E) (M := M)) (x : M),
    0 ≤ tensorSq g B x ∧
      |tensorPair g B C x| ≤ Real.sqrt (tensorSq g B x) * Real.sqrt (tensorSq g C x)) ∧
  (∀ (B C : BilinearField (E := E) (M := M)) (x : M),
    (∀ Y Z, B x Y Z = B x Z Y) → (∀ Y Z, C x Y Z = C x Z Y) →
      tensorPair g B C x = LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
        ((raised g B x).comp (raised g C x))) ∧
  ∀ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
    (∀ x Y Z, hermitianHessian g v x Y Z = hermitianHessian g v x Z Y) ∧
    (∀ x Y Z, hermitianHessian g v x
      (ComplexManifold.canonicalRealTangentJ x Y) (ComplexManifold.canonicalRealTangentJ x Z) =
        hermitianHessian g v x Y Z) ∧
    (∀ x, LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      (raised g (hermitianHessian g v) x) = ΔG g v x) ∧
    (∀ x, tensorPair g (hermitianHessian g v) (hessFun g v) x =
      tensorSq g (hermitianHessian g v) x) ∧
    (∀ x Y, tensorDiv g (hermitianHessian g v) x Y =
      mvfderiv 𝓘(ℝ, E) (ΔG g v) x Y / 2) ∧
    ∃ X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯,
      (∀ x, X x = fluxValue g v x) ∧ (∀ x, divergenceG g X x = bulkGap g v x)

/-- Produced boundary geometry on the exact subtype, before every Dirichlet datum.
The original metric measure and all bulk/surface integrability assertions are literal. -/
def BoundaryContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ),
    IsCompact (domain rho a) → RegularLevel (E := E) rho a → 0 < Module.finrank ℝ E →
    ∃ B : BoundaryData g rho a,
      (∀ y : Level rho a, 0 < normGradSqFun g rho y.val ∧
        g.inner y.val (normalValue g rho y.val) (normalValue g rho y.val) = 1 ∧
        mvfderiv 𝓘(ℝ, E) rho y.val (normalValue g rho y.val) =
          Real.sqrt (normGradSqFun g rho y.val)) ∧
      ∀ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, rho x = a → v x = 0) →
        let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
        IntegrableOn (tensorSq g (hermitianHessian g v)) (domain rho a) μ ∧
        IntegrableOn (fun x => (ΔG g v x) ^ 2) (domain rho a) μ ∧
        IntegrableOn (bulkGap g v) (domain rho a) μ ∧
        Integrable (fun y : Level rho a => boundaryDensity g rho v y.val)
          (surfaceMeasure g B) ∧
        (∀ y : Level rho a, g.inner y.val (fluxValue g v y.val)
          (normalValue g rho y.val) = boundaryDensity g rho v y.val) ∧
        (∫ x in domain rho a, bulkGap g v x ∂μ) =
          ∫ y : Level rho a, boundaryDensity g rho v y.val ∂surfaceMeasure g B

/-- Intrinsic uniqueness of the produced hypersurface, including its physical measure.
It forces agreement with the pinned levelSetMetric whenever that constructor applies. -/
def BoundaryUniqueness (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ), RegularLevel (E := E) rho a →
    ∀ B C : BoundaryData g rho a,
      surfaceMeasure g B = surfaceMeasure g C ∧
      (@ContMDiff ℝ _ (BoundaryModel (E := E)) _ _
        (BoundaryModel (E := E)) _ 𝓘(ℝ, BoundaryModel (E := E))
        (Level rho a) _ B.charts
        (BoundaryModel (E := E)) _ _ (BoundaryModel (E := E)) _
        𝓘(ℝ, BoundaryModel (E := E)) (Level rho a) _ C.charts ∞ id) ∧
      (@ContMDiff ℝ _ (BoundaryModel (E := E)) _ _
        (BoundaryModel (E := E)) _ 𝓘(ℝ, BoundaryModel (E := E))
        (Level rho a) _ C.charts
        (BoundaryModel (E := E)) _ _ (BoundaryModel (E := E)) _
        𝓘(ℝ, BoundaryModel (E := E)) (Level rho a) _ B.charts ∞ id)

/-- Sharp J-Hessian estimate, with genuine Levi input and honest zero/one-dimensional edges. -/
def DirichletContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ),
    IsCompact (domain rho a) → RegularLevel (E := E) rho a → LeviNonnegative g rho a →
    (∀ x, rho x = a → v x = 0) →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      IntegrableOn (tensorSq g (hermitianHessian g v)) (domain rho a) μ ∧
      IntegrableOn (fun x => (ΔG g v x) ^ 2) (domain rho a) μ ∧
      (∀ x, rho x = a → 0 ≤ boundaryDensity g rho v x) ∧
      (∫ x in domain rho a, tensorSq g (hermitianHessian g v) x ∂μ) ≤
        (1 / 2 : ℝ) * ∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ) ∧
  (Module.finrank ℂ E = 1 → ∀ (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M),
    tensorSq g (hermitianHessian g v) x = (ΔG g v x) ^ 2 / 2) ∧
  (Module.finrank ℂ E = 0 →
    (∀ (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M),
      hermitianHessian g v x = 0 ∧ ΔG g v x = 0 ∧ ricciTensor g x = 0) ∧
    ∀ (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ), RegularLevel (E := E) rho a → IsEmpty (Level rho a))

/-- Canonical Ricci projection and the weighted sharp physical L² pairing. -/
def RicciContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ x Y Z, ricciBilinear g x Y Z = ricciTensor g x Y Z) ∧
  (∀ (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M),
    tensorPair g (ricciBilinear g) (hessFun g v) x =
      tensorPair g (ricciBilinear g) (hermitianHessian g v) x) ∧
  ∀ (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ),
    IsCompact (domain rho a) → RegularLevel (E := E) rho a → LeviNonnegative g rho a →
    (∀ x, rho x = a → v x = 0) →
    ∀ (psi : M → ℝ) (C : ℝ), Measurable psi → 0 ≤ C →
      (∀ x ∈ domain rho a, |psi x| ≤ C) →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      IntegrableOn (tensorSq g (ricciBilinear g)) (domain rho a) μ ∧
      IntegrableOn (fun x => (ΔG g v x) ^ 2) (domain rho a) μ ∧
      IntegrableOn (fun x => psi x * tensorPair g (ricciBilinear g) (hessFun g v) x)
        (domain rho a) μ ∧
      |∫ x in domain rho a, psi x * tensorPair g (ricciBilinear g) (hessFun g v) x ∂μ| ≤
        C / Real.sqrt 2 * Real.sqrt (∫ x in domain rho a, tensorSq g (ricciBilinear g) x ∂μ) *
          Real.sqrt (∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ)

/-- Full geometric family, with independent complex model and manifold universes. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, IsKahler g →
      LocalContract g ∧ BoundaryContract g ∧ BoundaryUniqueness g ∧
        DirichletContract g ∧ RicciContract g


section Algebra
omit [T2Space M] [SigmaCompactSpace M]

/-- Direct physical Hilbert–Schmidt positivity, including the empty frame. -/
theorem tensorSq_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (x : M) : 0 ≤ tensorSq g B x := by
  unfold tensorSq tensorPair
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- Symmetry of the physical tensor pairing. -/
theorem tensorPair_comm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g B C x = tensorPair g C B x := by
  simp only [tensorPair, mul_comm]

/-- Addition in the first physical tensor slot. -/
theorem tensorPair_add_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C D : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g (B + C) D x = tensorPair g B D x + tensorPair g C D x := by
  simp only [tensorPair, Pi.add_apply, LinearMap.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Literal averaging of the two real Hessian evaluations. -/
theorem hermitianHessian_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : M → ℝ) (x : M) (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    hermitianHessian g v x Y Z =
      (hessFun g v x Y Z + hessFun g v x
        (ComplexManifold.canonicalRealTangentJ x Y)
        (ComplexManifold.canonicalRealTangentJ x Z)) / 2 := by
  change (1 / 2 : ℝ) * (hessFun g v x Y Z + hessFun g v x
    (ComplexManifold.canonicalRealTangentJ x Y)
    (ComplexManifold.canonicalRealTangentJ x Z)) = _
  rw [one_div, div_eq_mul_inv, mul_comm]

/-- Symmetry comes from the actual torsion-free Hessian. -/
theorem hermitianHessian_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    hermitianHessian g v x Y Z = hermitianHessian g v x Z Y := by
  rw [hermitianHessian_apply, hermitianHessian_apply,
    hessFun_symm_of_boundaryless g v.contMDiff x Y Z,
    hessFun_symm_of_boundaryless g v.contMDiff x
      (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z)]

/-- The canonical complex structure makes J averaging invariant. -/
theorem hermitianHessian_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : M → ℝ) (x : M) (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    hermitianHessian g v x (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) = hermitianHessian g v x Y Z := by
  simp only [hermitianHessian_apply, ComplexManifold.canonicalRealTangentJ_sq,
    map_neg, LinearMap.neg_apply, neg_neg]
  rw [add_comm]

/-- Cauchy–Schwarz for the actual finite physical tensor coefficients. -/
theorem tensorPair_sq_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M) :
    (tensorPair g B C x) ^ 2 ≤ tensorSq g B x * tensorSq g C x := by
  classical
  let e := smoothOrthoFrameBasis g x
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))
    (fun ij => B x (e ij.1) (e ij.2)) (fun ij => C x (e ij.1) (e ij.2))
  simpa only [Fintype.sum_prod_type, tensorPair, tensorSq, e, pow_two] using h

/-- The square-root form has no positive-rank premise. -/
theorem abs_tensorPair_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M) :
    |tensorPair g B C x| ≤ Real.sqrt (tensorSq g B x) * Real.sqrt (tensorSq g C x) := by
  have h := tensorPair_sq_le g B C x
  have hB := Real.sq_sqrt (tensorSq_nonneg g B x)
  have hC := Real.sq_sqrt (tensorSq_nonneg g C x)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, hB, hC]
  exact h

omit [FiniteDimensional ℂ E] in
private theorem ortho_repr (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (v : TangentSpace 𝓘(ℝ, E) x) (i : Fin n) :
    e.repr v i = g.inner x (e i) v := by
  classical
  conv_rhs => rw [← e.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, he]
  simp

omit [FiniteDimensional ℂ E] in
private theorem ortho_trace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (A : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) A = ∑ i, g.inner x (e i) (A (e i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  exact Finset.sum_congr rfl fun i _ => ortho_repr g x e he (A (e i)) i

/-- Raising the first index is the metric duality map used by the physical contraction. -/
theorem inner_raised (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (x : M) (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (raised g B x Y) Z = B x Y Z :=
  metricFlatMap_apply_symm g x (B x Y) Z

private theorem frame_orthonormal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x j) =
      if i = j then (1 : ℝ) else 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j

private theorem trace_raised_flip_comp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M)
    {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      ((raised g (fun y => (B y).flip) x).comp (raised g C x)) =
        ∑ i, ∑ j, B x (e i) (e j) * C x (e i) (e j) := by
  rw [ortho_trace g x e he]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, g.symm, inner_raised]
  change B x (e i) (raised g C x (e i)) = _
  conv_lhs => rw [← e.sum_repr (raised g C x (e i))]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [ortho_repr g x e he, g.symm, inner_raised, mul_comm]

/-- The physical tensor pairing is independent of every orthonormal basis. -/
theorem tensorPair_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M)
    {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    tensorPair g B C x = ∑ i, ∑ j, B x (e i) (e j) * C x (e i) (e j) := by
  exact (trace_raised_flip_comp g B C x (smoothOrthoFrameBasis g x)
    (frame_orthonormal g x)).symm.trans (trace_raised_flip_comp g B C x e he)

/-- For symmetric tensors the physical pairing is the trace of the raised product. -/
theorem tensorPair_eq_trace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C : BilinearField (E := E) (M := M)) (x : M)
    (hB : ∀ Y Z, B x Y Z = B x Z Y) :
    tensorPair g B C x = LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      ((raised g B x).comp (raised g C x)) := by
  have hflip : (B x).flip = B x := by ext Y Z; exact hB Z Y
  have h := trace_raised_flip_comp g B C x (smoothOrthoFrameBasis g x)
    (frame_orthonormal g x)
  simpa only [raised, hflip, tensorPair] using h.symm

/-- Scaling in the first physical tensor slot. -/
theorem tensorPair_smul_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℝ) (B C : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g (c • B) C x = c * tensorPair g B C x := by
  simp only [tensorPair, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

/-- Addition in the second physical tensor slot. -/
theorem tensorPair_add_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B C D : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g B (C + D) x = tensorPair g B C x + tensorPair g B D x := by
  rw [tensorPair_comm, tensorPair_add_left, tensorPair_comm g C B,
    tensorPair_comm g D B]

/-- Scaling in the second physical tensor slot. -/
theorem tensorPair_smul_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℝ) (B C : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g B (c • C) x = c * tensorPair g B C x := by
  rw [tensorPair_comm, tensorPair_smul_left, tensorPair_comm]

/-- Canonical J acts simultaneously on the two tensor arguments. -/
def twist (B : BilinearField (E := E) (M := M)) : BilinearField (E := E) (M := M) :=
  fun x => (B x).compl₁₂ (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    (ComplexManifold.canonicalRealTangentJ x).toLinearMap

omit [FiniteDimensional ℂ E] in
/-- Pointwise evaluation of the canonical tensor involution. -/
theorem twist_apply (B : BilinearField (E := E) (M := M)) (x : M)
    (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    twist B x Y Z = B x (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) := rfl

omit [FiniteDimensional ℂ E] in
/-- J squared acts twice, so its action on bilinear tensors is an involution. -/
theorem twist_twist (B : BilinearField (E := E) (M := M)) : twist (twist B) = B := by
  ext x Y Z
  simp only [twist_apply, ComplexManifold.canonicalRealTangentJ_sq, map_neg,
    LinearMap.neg_apply, neg_neg]

private def canonicalJEquiv (x : M) :
    TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x := {
  (ComplexManifold.canonicalRealTangentJ x).toLinearMap with
  invFun := fun Y => -ComplexManifold.canonicalRealTangentJ x Y
  left_inv := fun Y => by
    change -ComplexManifold.canonicalRealTangentJ x
      (ComplexManifold.canonicalRealTangentJ x Y) = Y
    rw [ComplexManifold.canonicalRealTangentJ_sq, neg_neg]
  right_inv := fun Y => by
    change ComplexManifold.canonicalRealTangentJ x
      (-ComplexManifold.canonicalRealTangentJ x Y) = Y
    rw [map_neg, ComplexManifold.canonicalRealTangentJ_sq, neg_neg] }

/-- J acts isometrically on the physical tensor pairing. -/
theorem tensorPair_twist (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (B C : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g (twist B) (twist C) x = tensorPair g B C x := by
  let e := (smoothOrthoFrameBasis g x).map (canonicalJEquiv x)
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    change g.inner x (ComplexManifold.canonicalRealTangentJ x (smoothOrthoFrameBasis g x i))
      (ComplexManifold.canonicalRealTangentJ x (smoothOrthoFrameBasis g x j)) = _
    rw [hg]
    exact frame_orthonormal g x i j
  have h := tensorPair_basis g B C x e he
  exact h.symm

/-- The physical J-average is the orthogonal projection onto J-invariant tensors. -/
theorem tensorPair_twist_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (B : BilinearField (E := E) (M := M)) (x : M) :
    tensorPair g ((1 / 2 : ℝ) • (B + twist B)) B x =
      tensorSq g ((1 / 2 : ℝ) • (B + twist B)) x := by
  have ht := tensorPair_twist g hg B B x
  have hc := tensorPair_comm g (twist B) B x
  simp only [tensorSq, tensorPair_smul_left, tensorPair_smul_right,
    tensorPair_add_left, tensorPair_add_right]
  rw [ht, hc]
  ring

/-- Pairing the full Hessian with its Hermitian projection gives the projection's norm. -/
theorem hermitianHessian_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g) (v : M → ℝ) (x : M) :
    tensorPair g (hermitianHessian g v) (hessFun g v) x =
      tensorSq g (hermitianHessian g v) x :=
  tensorPair_twist_self g hg (hessFun g v) x

end Algebra

section LocalCalculus
omit [SigmaCompactSpace M]

/-- The approved J-average is the actual canonical ddᶜ tensor after twisting its second argument. -/
theorem hermitianHessian_eq_twistedDC (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    hermitianHessian g v x Y Z =
      DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v) x
        ![Y, ComplexManifold.canonicalRealTangentJ x Z] := by
  rw [hermitianHessian_apply,
    ComplexManifold.exteriorDerivative_canonicalDC_twisted g hg.1 hg.2]

/-- The real trace of the Hermitian Hessian is the physical divergence-gradient Laplacian. -/
theorem trace_hermitianHessian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      (raised g (hermitianHessian g v) x) = ΔG g v x := by
  have hr : raised g (hermitianHessian g v) x =
      MixedTrace.raisedEndomorphism g
        (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v)) x := by
    ext Y
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro Z
    rw [inner_raised, MixedTrace.inner_raisedEndomorphism,
      hermitianHessian_eq_twistedDC g hg]
  rw [hr, ComplexManifold.laplacian_canonicalDC g hg.1 hg.2]
  unfold MixedTrace.complexTrace MixedTrace.realTrace
  ring

omit [T2Space M] in
/-- Every J-invariant first tensor pairs only with the J-invariant part of the second. -/
theorem tensorPair_invariant_projection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (B C : BilinearField (E := E) (M := M)) (hB : twist B = B) (x : M) :
    tensorPair g B ((1 / 2 : ℝ) • (C + twist C)) x = tensorPair g B C x := by
  have h := tensorPair_twist g hg B C x
  rw [hB] at h
  rw [tensorPair_smul_right, tensorPair_add_right, h]
  ring

/-- Ricci has the actual canonical J-invariance produced from the Kähler geometry. -/
theorem twist_ricci (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    twist (ricciBilinear g) = ricciBilinear g := by
  ext x Y Z
  exact CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg.1 hg.2 x Y Z

/-- The actual Ricci contraction discards the anti-Hermitian Hessian component. -/
theorem ricci_pair_hermitianHessian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : M → ℝ) (x : M) :
    tensorPair g (ricciBilinear g) (hessFun g v) x =
      tensorPair g (ricciBilinear g) (hermitianHessian g v) x :=
  (tensorPair_invariant_projection g hg.1 (ricciBilinear g) (hessFun g v)
    (twist_ricci g hg) x).symm

open Tensor0SBundle

/-- A genuine smooth two-covariant tensor obtained from a smooth two-form and canonical J. -/
def twistedTensor (α : DifferentialForm 𝓘(ℝ, E) M 2) :
    Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2 := by
  letI : FiberBundle E (TangentSpace 𝓘(ℝ, E) : M → Type uE) := inferInstance
  let A : Fin 2 → (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    ![fun x => ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x),
      fun x => ComplexManifold.canonicalRealTangentJ x]
  refine ⟨fun x => (α x).toContinuousMultilinearMap.compContinuousLinearMap
    (fun i => A i x), ?_⟩
  have hA : ∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E) x (A i x)) := by
    intro i
    fin_cases i
    · exact @ContMDiff.clm_bundle_id ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ _
        E _ _ E _ 𝓘(ℝ, E) M _ _ E _ _ ∞ id (TangentSpace 𝓘(ℝ, E)) _
        (fun x => (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M x).toSeminormedAddCommGroup)
        (normedSpaceTangentSpace 𝓘(ℝ, E) M)
        (TangentSpace.fiberBundle (I := 𝓘(ℝ, E)) (M := M))
        (TangentSpace.vectorBundle (I := 𝓘(ℝ, E)) (M := M)) contMDiff_id
    · exact ComplexManifold.canonicalRealTangentJ.contMDiff_toFun
  have hα := @ContMDiff.alternating_bundle_toMultilinear ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ _
    E _ _ E _ 𝓘(ℝ, E) M _ _ E _ _ (TangentSpace 𝓘(ℝ, E)) _
    (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M)
    (normedSpaceTangentSpace 𝓘(ℝ, E) M)
    (TangentSpace.fiberBundle (I := 𝓘(ℝ, E)) (M := M))
    (TangentSpace.vectorBundle (I := 𝓘(ℝ, E)) (M := M)) ∞ 2 id (fun x => α x)
    α.contMDiff_toFun
  exact @ContMDiff.multilinear_bundle_comp ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ _
    E _ _ E _ 𝓘(ℝ, E) M _ _ E E _ _ _ _
    (TangentSpace 𝓘(ℝ, E)) _ (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M)
    (normedSpaceTangentSpace 𝓘(ℝ, E) M)
    (TangentSpace.fiberBundle (I := 𝓘(ℝ, E)) (M := M))
    (TangentSpace.vectorBundle (I := 𝓘(ℝ, E)) (M := M))
    (TangentSpace 𝓘(ℝ, E)) _ (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M)
    (normedSpaceTangentSpace 𝓘(ℝ, E) M)
    (TangentSpace.fiberBundle (I := 𝓘(ℝ, E)) (M := M))
    (TangentSpace.vectorBundle (I := 𝓘(ℝ, E)) (M := M)) ∞ 2 id
    (fun x => (α x).toContinuousMultilinearMap) A hα hA

omit [T2Space M] in
/-- The smooth tensor preserves the original ordered two-form evaluation. -/
theorem twistedTensor_apply (α : DifferentialForm 𝓘(ℝ, E) M 2) (x : M)
    (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    twistedTensor α x ![Y, Z] = α x ![Y, ComplexManifold.canonicalRealTangentJ x Z] := by
  change α x (fun i : Fin 2 =>
    (![fun y => ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y),
      fun y => ComplexManifold.canonicalRealTangentJ y] i x) (![Y, Z] i)) = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The actual Hermitian Hessian has the smooth native tensor realization needed for contraction. -/
theorem twistedTensor_dc (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (Y Z : TangentSpace 𝓘(ℝ, E) x) :
    twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v))
      x ![Y, Z] = hermitianHessian g v x Y Z := by
  rw [twistedTensor_apply, hermitianHessian_eq_twistedDC g hg]

private theorem nablaBilinear_eq_totalNabla (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M))
    (A : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2)
    (hA : ∀ x Y Z, A x ![Y, Z] = B x Y Z)
    (x : M) (X Y Z : TangentSpace 𝓘(ℝ, E) x) :
    nablaBilinear g B x X Y Z = totalNabla0SFun 2 (LeviCivita g) A x ![X, Y, Z] := by
  let X' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x X, smoothExtensionTangent_contMDiff x X⟩
  let Y' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Y, smoothExtensionTangent_contMDiff x Y⟩
  let Z' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Z, smoothExtensionTangent_contMDiff x Z⟩
  have h := nabla0SFun_eval_smooth_slots (LeviCivita g) X' ![Y', Z'] A x
  have ht := totalNabla0SFun_apply_section 2 (LeviCivita g) X' A x ![Y, Z]
  have hX : X' x = X := smoothExtensionTangent_eq x X
  have hY : Y' x = Y := smoothExtensionTangent_eq x Y
  have hZ : Z' x = Z := smoothExtensionTangent_eq x Z
  have hvec : (fun i => (![Y', Z'] i) x) = ![Y, Z] := by
    ext i
    fin_cases i <;> assumption
  rw [hvec] at h
  rw [hX] at ht h
  change _ = totalNabla0SFun 2 (LeviCivita g) A x (Fin.cons X ![Y, Z])
  rw [ht, h]
  have hu0 (W : TangentSpace 𝓘(ℝ, E) x) : Function.update ![Y, Z] 0 W = ![W, Z] := by
    ext i
    fin_cases i <;> simp
  have hu1 (W : TangentSpace 𝓘(ℝ, E) x) : Function.update ![Y, Z] 1 W = ![Y, W] := by
    ext i
    fin_cases i <;> simp
  have hf : (fun p => A p (fun a => (![Y', Z'] a) p)) =
      fun p => A p ![Y' p, Z' p] := by
    funext p
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [hf]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu0, hu1, hA]
  unfold nablaBilinear
  change mvfderiv 𝓘(ℝ, E) (fun p => B p
      (smoothExtensionTangent x Y p) (smoothExtensionTangent x Z p)) x X -
    B x (LeviCivita g (smoothExtensionTangent x Y) x X) Z -
    B x Y (LeviCivita g (smoothExtensionTangent x Z) x X) =
    mvfderiv 𝓘(ℝ, E) (fun p => B p
      (smoothExtensionTangent x Y p) (smoothExtensionTangent x Z p)) x X -
    (B x (LeviCivita g (smoothExtensionTangent x Y) x X) Z +
      B x Y (LeviCivita g (smoothExtensionTangent x Z) x X))
  ring

omit [T2Space M] in
private theorem totalNabla_eval_two (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (A : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2)
    (X Y Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯)
    (x : M) :
    totalNabla0SFun 2 (LeviCivita g) A x ![X x, Y x, Z x] =
      mvfderiv 𝓘(ℝ, E) (fun p => A p ![Y p, Z p]) x (X x) -
        A x ![LeviCivita g Y x (X x), Z x] -
        A x ![Y x, LeviCivita g Z x (X x)] := by
  have h := nabla0SFun_eval_smooth_slots (LeviCivita g) X ![Y, Z] A x
  have ht := totalNabla0SFun_apply_section 2 (LeviCivita g) X A x ![Y x, Z x]
  have hv (p : M) : (fun i => (![Y, Z] i) p) = ![Y p, Z p] := by
    ext i
    fin_cases i <;> rfl
  have hu0 (W : TangentSpace 𝓘(ℝ, E) x) :
      Function.update ![Y x, Z x] 0 W = ![W, Z x] := by
    ext i
    fin_cases i <;> simp
  have hu1 (W : TangentSpace 𝓘(ℝ, E) x) :
      Function.update ![Y x, Z x] 1 W = ![Y x, W] := by
    ext i
    fin_cases i <;> simp
  simp only [hv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu0, hu1] at h
  change totalNabla0SFun 2 (LeviCivita g) A x (Fin.cons (X x) ![Y x, Z x]) = _
  rw [ht, h]
  ring

open DifferentialGeometry.Tensor.RSTensor

omit [T2Space M] in
private theorem trace_tensor_eq_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (A : Tensor0SSpace 2 𝓘(ℝ, E) x) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    metricTracePair0SAt g A = ∑ i, A ![e i, e i] := by
  classical
  have hi := metricInverseInBasis_of_orthonormal g e he
  have h := metricTracePair0SAt_eq_sum_basis g e identityInvMetric hi A
  have hv (Y Z : TangentSpace 𝓘(ℝ, E) x) : vec2 Y Z = ![Y, Z] := by
    ext i
    fin_cases i <;> rfl
  simpa [identityInvMetric, diagonalInvMetric, hv] using h

omit [T2Space M] in
private theorem trace_first_two_eq_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (A : Tensor0SSpace 3 𝓘(ℝ, E) x) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (Y : TangentSpace 𝓘(ℝ, E) x) :
    metricTraceFirstTwo0SAt g A (fun _ : Fin 1 => Y) = ∑ i, A ![e i, e i, Y] := by
  classical
  have hi := metricInverseInBasis_of_orthonormal g e he
  have h := metricTraceFirstTwo0SAt_eq_sum_basis g e identityInvMetric hi A
    (fun _ : Fin 1 => Y)
  have hv (V W : TangentSpace 𝓘(ℝ, E) x) :
      metricTraceInput V W (fun _ : Fin 1 => Y) = ![V, W, Y] := by
    ext i
    fin_cases i <;> rfl
  simpa [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric, hv] using h

private theorem trace_twistedDC (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    metricTracePair0SAt g
      (twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v)) x) =
      ΔG g v x := by
  rw [trace_tensor_eq_sum g x _ (smoothOrthoFrameBasis g x) (frame_orthonormal g x),
    ← trace_hermitianHessian g hg v x,
    ortho_trace g x (smoothOrthoFrameBasis g x) (frame_orthonormal g x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [twistedTensor_dc g hg, g.symm, inner_raised]

/-- Metric compatibility identifies the trace of the native derivative with dΔ. -/
theorem trace_nabla_hermitianHessian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (X : TangentSpace 𝓘(ℝ, E) x) :
    ∑ i : Fin (Module.finrank ℝ E), nablaBilinear g (hermitianHessian g v) x X
      (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i) =
      mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x X := by
  classical
  let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v))
  have ht : (fun p => metricTracePair0SAt g (A p)) = fun p => ΔG g v p :=
    funext (trace_twistedDC g hg v)
  have hi := metricInverseInBasis_of_orthonormal g (smoothOrthoFrameBasis g x)
    (frame_orthonormal g x)
  have h := differential_metricTrace_eq_trace_totalNabla_inBasis (LeviCivita g) g
    (LeviCivita_isMetricCompatible g) A (smoothOrthoFrameBasis g x) identityInvMetric hi X
  simp only [differential1FormFun_apply_eq_mvfderiv, ht] at h
  symm
  calc
    mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x X =
        ∑ i, totalNabla0SFun 2 (LeviCivita g) A x
          ![X, smoothOrthoFrameBasis g x i, smoothOrthoFrameBasis g x i] := by
      have hv (Y Z : TangentSpace 𝓘(ℝ, E) x) : vec3 X Y Z = ![X, Y, Z] := by
        ext i
        fin_cases i <;> rfl
      simpa [identityInvMetric, diagonalInvMetric, hv] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (nablaBilinear_eq_totalNabla g _ A (twistedTensor_dc g hg v) x X _ _).symm

private theorem nablaBilinear_eval_sections (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M))
    (A : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2)
    (hA : ∀ x Y Z, A x ![Y, Z] = B x Y Z)
    (Y Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯)
    (x : M) (X : TangentSpace 𝓘(ℝ, E) x) :
    nablaBilinear g B x X (Y x) (Z x) =
      mvfderiv 𝓘(ℝ, E) (fun p => B p (Y p) (Z p)) x X -
        B x (LeviCivita g Y x X) (Z x) - B x (Y x) (LeviCivita g Z x X) := by
  let X' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x X, smoothExtensionTangent_contMDiff x X⟩
  have hX : X' x = X := smoothExtensionTangent_eq x X
  rw [nablaBilinear_eq_totalNabla g B A hA]
  have h := totalNabla_eval_two g A X' Y Z x
  simpa only [hX, hA] using h

/-- The derivative of a symmetric tensor retains symmetry in its two tensor slots. -/
theorem nablaBilinear_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : BilinearField (E := E) (M := M)) (hB : ∀ x Y Z, B x Y Z = B x Z Y)
    (x : M) (X Y Z : TangentSpace 𝓘(ℝ, E) x) :
    nablaBilinear g B x X Y Z = nablaBilinear g B x X Z Y := by
  have hf : (fun p => B p (smoothExtensionTangent x Y p) (smoothExtensionTangent x Z p)) =
      fun p => B p (smoothExtensionTangent x Z p) (smoothExtensionTangent x Y p) :=
    funext fun p => hB p _ _
  unfold nablaBilinear
  dsimp only
  rw [hf, hB x (LeviCivita g (smoothExtensionTangent x Y) x X) Z,
    hB x Y (LeviCivita g (smoothExtensionTangent x Z) x X)]
  ring

private theorem nablaBilinear_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (B : BilinearField (E := E) (M := M))
    (A : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2)
    (hA : ∀ x Y Z, A x ![Y, Z] = B x Y Z)
    (hB : ∀ x Y Z, B x (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) = B x Y Z)
    (x : M) (X Y Z : TangentSpace 𝓘(ℝ, E) x) :
    nablaBilinear g B x X (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) = nablaBilinear g B x X Y Z := by
  let Y' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Y, smoothExtensionTangent_contMDiff x Y⟩
  let Z' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Z, smoothExtensionTangent_contMDiff x Z⟩
  let JY : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨fun p => ComplexManifold.canonicalRealTangentJ p (Y' p),
      fun p => CanonicalKahler.canonicalJ_apply_contMDiffAt Y' p (Y'.contMDiff p)⟩
  let JZ : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨fun p => ComplexManifold.canonicalRealTangentJ p (Z' p),
      fun p => CanonicalKahler.canonicalJ_apply_contMDiffAt Z' p (Z'.contMDiff p)⟩
  have hY : Y' x = Y := smoothExtensionTangent_eq x Y
  have hZ : Z' x = Z := smoothExtensionTangent_eq x Z
  have hJY : JY x = ComplexManifold.canonicalRealTangentJ x Y := by
    change ComplexManifold.canonicalRealTangentJ x (Y' x) = _
    rw [hY]
  have hJZ : JZ x = ComplexManifold.canonicalRealTangentJ x Z := by
    change ComplexManifold.canonicalRealTangentJ x (Z' x) = _
    rw [hZ]
  have h0 := nablaBilinear_eval_sections g B A hA Y' Z' x X
  have h1 := nablaBilinear_eval_sections g B A hA JY JZ x X
  have hf : (fun p => B p (JY p) (JZ p)) = fun p => B p (Y' p) (Z' p) :=
    funext fun p => hB p _ _
  have hcY : LeviCivita g JY x X =
      ComplexManifold.canonicalRealTangentJ x (LeviCivita g Y' x X) :=
    CanonicalKahler.localParallel_of_closed g hg.1 hg.2 Y' x (Y'.contMDiff x) X
  have hcZ : LeviCivita g JZ x X =
      ComplexManifold.canonicalRealTangentJ x (LeviCivita g Z' x X) :=
    CanonicalKahler.localParallel_of_closed g hg.1 hg.2 Z' x (Z'.contMDiff x) X
  rw [hJY, hJZ, hf, hcY, hcZ, hB, hB] at h1
  rw [hY, hZ] at h0
  exact h1.trans h0.symm

open TensorLieDeriv

omit [T2Space M] in
private def formTensor (α : DifferentialForm 𝓘(ℝ, E) M 2) :
    Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2 :=
  ⟨fun x => (α x).toContinuousMultilinearMap, by
    exact @ContMDiff.alternating_bundle_toMultilinear ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ _
      E _ _ E _ 𝓘(ℝ, E) M _ _ E _ _ (TangentSpace 𝓘(ℝ, E)) _
      (normedAddCommGroupTangentSpace 𝓘(ℝ, E) M)
      (normedSpaceTangentSpace 𝓘(ℝ, E) M)
      (TangentSpace.fiberBundle (I := 𝓘(ℝ, E)) (M := M))
      (TangentSpace.vectorBundle (I := 𝓘(ℝ, E)) (M := M)) ∞ 2 id (fun x => α x)
      α.contMDiff_toFun⟩

omit [T2Space M] in
private theorem formTensor_model (α : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) (z : E)
    (slots : Fin 2 → E) :
    tensor0SModelInChart 2 x (fun p => formTensor α p) z slots =
      CanonicalKahler.formInChart α x z slots := by
  rw [tensor0SModelInChart, tensor0SModelAt_apply]
  rfl

private theorem connection_model_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (X Y : E) :
    connectionEndomorphismInChartL (LeviCivita g) x (extChartAt 𝓘(ℝ, E) x x) X Y =
      Geometry.Riemannian.Geodesic.chartChristoffelContraction (E := E) (I := 𝓘(ℝ, E)) g x X Y
        (extChartAt 𝓘(ℝ, E) x x) := by
  have h := connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x) X Y
  rw [CovariantDerivative.connectionForm_apply (I := 𝓘(ℝ, E)) (LeviCivita g)
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)
    (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) X Y] at h
  have ht : Geometry.Connection.trivToE (I := 𝓘(ℝ, E)) x x X = X :=
    congrArg (fun L => L X) (CanonicalKahler.tangent_coordinates_center x)
  rw [ht] at h
  rw [connectionEndomorphismInChartL_apply_of_mem _ _ (mem_extChartAt_target x),
    extChartAt_to_inv, CanonicalKahler.tangent_inverse_coordinates_center]
  exact h

omit [T2Space M] in
private theorem model_tensor_differentiable
    (A : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2) (x : M) :
    DifferentiableAt ℝ (tensor0SModelInChart 2 x (fun p => A p))
      (extChartAt 𝓘(ℝ, E) x x) := by
  have h := tensor0SModelInChart_contMDiffWithinAt ∞ 2 x A
  have hr : Set.range (𝓘(ℝ, E) : E → E) = Set.univ := Set.range_id
  have hc : ContDiffAt ℝ ∞ (tensor0SModelInChart 2 x (fun p => A p))
      (extChartAt 𝓘(ℝ, E) x x) := by
    simpa only [Set.preimage_univ, Set.univ_inter, hr,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] using h
  exact hc.differentiableAt (by simp)

private theorem totalNabla_model_two (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (A : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2)
    (x : M) (X Y Z : E) :
    totalNabla0SFun 2 (LeviCivita g) A x ![X, Y, Z] =
      fderiv ℝ (fun z => tensor0SModelInChart 2 x (fun p => A p) z ![Y, Z])
        (extChartAt 𝓘(ℝ, E) x x) X -
      A x ![Geometry.Riemannian.Geodesic.chartChristoffelContraction
        (E := E) (I := 𝓘(ℝ, E)) g x X Y
        (extChartAt 𝓘(ℝ, E) x x), Z] -
      A x ![Y, Geometry.Riemannian.Geodesic.chartChristoffelContraction
        (E := E) (I := 𝓘(ℝ, E)) g x X Z
        (extChartAt 𝓘(ℝ, E) x x)] := by
  have hr : Set.range (𝓘(ℝ, E) : E → E) = Set.univ := Set.range_id
  have h := totalNabla0SFun_apply_tangentConstInChart 2 (LeviCivita g) A x X ![Y, Z]
  simp only [tangentConstInChart_apply, CanonicalKahler.tangent_inverse_coordinates_center] at h
  have hu0 (W : E) : Function.update ![Y, Z] 0 W = ![W, Z] := by
    ext i
    fin_cases i <;> simp
  have hu1 (W : E) : Function.update ![Y, Z] 1 W = ![Y, W] := by
    ext i
    fin_cases i <;> simp
  rw [TensorLieDeriv.covariantDeriv_tensor0SModelAt_apply_slots] at h
  simp only [hr, fderivWithin_univ, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hu0, hu1, tensor0SModelAt_apply,
    CanonicalKahler.tangent_inverse_coordinates_center, connection_model_eq] at h
  rw [← fderiv_continuousMultilinear_apply_const_apply (model_tensor_differentiable A x)] at h
  change totalNabla0SFun 2 (LeviCivita g) A x (Fin.cons X ![Y, Z]) = _
  erw [h]
  change fderiv ℝ (fun z => tensor0SModelInChart 2 x (fun p => A p) z ![Y, Z])
    (extChartAt 𝓘(ℝ, E) x x) X -
    (A x ![Geometry.Riemannian.Geodesic.chartChristoffelContraction
      (E := E) (I := 𝓘(ℝ, E)) g x X Y (extChartAt 𝓘(ℝ, E) x x), Z] +
    A x ![Y, Geometry.Riemannian.Geodesic.chartChristoffelContraction
      (E := E) (I := 𝓘(ℝ, E)) g x X Z (extChartAt 𝓘(ℝ, E) x x)]) = _
  ring

private theorem formTensor_cyclic (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) (X Y Z : E) :
    totalNabla0SFun 2 (LeviCivita g) (formTensor α) x ![X, Y, Z] -
      totalNabla0SFun 2 (LeviCivita g) (formTensor α) x ![Y, X, Z] +
      totalNabla0SFun 2 (LeviCivita g) (formTensor α) x ![Z, X, Y] =
      DifferentialForm.exteriorDerivative α x ![X, Y, Z] := by
  have hd := CanonicalKahler.extDeriv_two (CanonicalKahler.formInChart α x)
    (extChartAt 𝓘(ℝ, E) x x)
    (CanonicalKahler.formInChart_differentiableAt α x (mem_extChartAt_target x)) X Y Z
  erw [← CanonicalKahler.exteriorDerivative_center α x] at hd
  erw [totalNabla_model_two, totalNabla_model_two, totalNabla_model_two, hd]
  simp only [formTensor_model]
  let C := fun U V : E => Geometry.Riemannian.Geodesic.chartChristoffelContraction
    (E := E) (I := 𝓘(ℝ, E)) g x U V (extChartAt 𝓘(ℝ, E) x x)
  have hs (U V : E) : C U V = C V U :=
    Geometry.Riemannian.Geodesic.chartChristoffelContraction_symm g x U V _
  have ha : formTensor α x ![Y, C X Z] = -formTensor α x ![C X Z, Y] := by
    change α x ![Y, C X Z] = -α x ![C X Z, Y]
    have h := α.toBilinear_skew x Y (C X Z)
    erw [DifferentialForm.toBilinear_apply, DifferentialForm.toBilinear_apply] at h
    exact h
  change _ - formTensor α x ![C X Y, Z] - formTensor α x ![Y, C X Z] -
    (_ - formTensor α x ![C Y X, Z] - formTensor α x ![X, C Y Z]) +
    (_ - formTensor α x ![C Z X, Y] - formTensor α x ![X, C Z Y]) = _
  rw [hs Y X, hs Z X, hs Z Y, ha]
  ring

private theorem totalNabla_twistedTensor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (α : DifferentialForm 𝓘(ℝ, E) M 2) (x : M)
    (X Y Z : TangentSpace 𝓘(ℝ, E) x) :
    totalNabla0SFun 2 (LeviCivita g) (twistedTensor α) x ![X, Y, Z] =
      totalNabla0SFun 2 (LeviCivita g) (formTensor α) x
        ![X, Y, ComplexManifold.canonicalRealTangentJ x Z] := by
  let X' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x X, smoothExtensionTangent_contMDiff x X⟩
  let Y' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Y, smoothExtensionTangent_contMDiff x Y⟩
  let Z' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Z, smoothExtensionTangent_contMDiff x Z⟩
  let JZ : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨fun p => ComplexManifold.canonicalRealTangentJ p (Z' p),
      fun p => CanonicalKahler.canonicalJ_apply_contMDiffAt Z' p (Z'.contMDiff p)⟩
  have hX : X' x = X := smoothExtensionTangent_eq x X
  have hY : Y' x = Y := smoothExtensionTangent_eq x Y
  have hZ : Z' x = Z := smoothExtensionTangent_eq x Z
  have hJZ : JZ x = ComplexManifold.canonicalRealTangentJ x Z := by
    change ComplexManifold.canonicalRealTangentJ x (Z' x) = _
    rw [hZ]
  have hcZ : LeviCivita g JZ x (X' x) =
      ComplexManifold.canonicalRealTangentJ x (LeviCivita g Z' x (X' x)) :=
    CanonicalKahler.localParallel_of_closed g hg.1 hg.2 Z' x (Z'.contMDiff x) (X' x)
  have h0 := totalNabla_eval_two g (twistedTensor α) X' Y' Z' x
  have h1 := totalNabla_eval_two g (formTensor α) X' Y' JZ x
  rw [hcZ] at h1
  simp only [twistedTensor_apply] at h0
  change _ = mvfderiv 𝓘(ℝ, E)
    (fun p => α p ![Y' p, ComplexManifold.canonicalRealTangentJ p (Z' p)]) x (X' x) -
      α x ![LeviCivita g Y' x (X' x), JZ x] -
      α x ![Y' x, ComplexManifold.canonicalRealTangentJ x
        (LeviCivita g Z' x (X' x))] at h1
  have hh := h0.trans h1.symm
  simpa only [hX, hY, hZ, hJZ] using hh

omit [T2Space M] [FiniteDimensional ℂ E] in
private theorem tensor3_neg_last {x : M} (K : Tensor0SSpace 3 𝓘(ℝ, E) x)
    (X Y Z : TangentSpace 𝓘(ℝ, E) x) : K ![X, Y, -Z] = -K ![X, Y, Z] := by
  have hu (W : TangentSpace 𝓘(ℝ, E) x) :
      Function.update ![X, Y, Z] 2 W = ![X, Y, W] := by
    ext i
    fin_cases i <;> simp
  have h := K.map_update_smul ![X, Y, Z] 2 (-1 : ℝ) Z
  simpa only [neg_one_smul, hu] using h

private theorem nabla_hermitian_cyclic_pair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (X Y : TangentSpace 𝓘(ℝ, E) x) :
    nablaBilinear g (hermitianHessian g v) x X X Y +
      nablaBilinear g (hermitianHessian g v) x
        (ComplexManifold.canonicalRealTangentJ x X)
        (ComplexManifold.canonicalRealTangentJ x X) Y =
      nablaBilinear g (hermitianHessian g v) x Y X X := by
  let α := DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v)
  let A := twistedTensor α
  let K := totalNabla0SFun 2 (LeviCivita g) A x
  let L := totalNabla0SFun 2 (LeviCivita g) (formTensor α) x
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  have ht (U V W : TangentSpace 𝓘(ℝ, E) x) :
      nablaBilinear g (hermitianHessian g v) x U V W = K ![U, V, W] :=
    nablaBilinear_eq_totalNabla g _ A (twistedTensor_dc g hg v) x U V W
  have hc : L ![X, Y, J X] - L ![Y, X, J X] + L ![J X, X, Y] = 0 := by
    have h := formTensor_cyclic g α x X Y (J X)
    rw [show DifferentialForm.exteriorDerivative α = 0 from
      DifferentialForm.exteriorDerivative_sq (ComplexManifold.canonicalDC v)] at h
    exact h
  have htw (U V W : TangentSpace 𝓘(ℝ, E) x) : K ![U, V, W] = L ![U, V, J W] :=
    totalNabla_twistedTensor g hg α x U V W
  have hJ : J (J Y) = -Y := ComplexManifold.canonicalRealTangentJ_sq x Y
  have hj := nablaBilinear_canonicalJ g hg (hermitianHessian g v) A
    (twistedTensor_dc g hg v) (hermitianHessian_canonicalJ g v) x (J X) X (J Y)
  simp only [ht] at hj
  change K ![J X, J X, J (J Y)] = K ![J X, X, J Y] at hj
  rw [hJ, tensor3_neg_last] at hj
  have hn := htw (J X) X (J Y)
  rw [hJ, tensor3_neg_last] at hn
  rw [← htw X Y X, ← htw Y X X] at hc
  have hs := nablaBilinear_symm g (hermitianHessian g v)
    (hermitianHessian_symm g v) x X Y X
  simp only [ht] at hs
  simp only [ht]
  linarith

/-- Closedness of the canonical ddᶜ tensor and parallel J cancel the curvature
contribution: the physical Hermitian-Hessian divergence is exactly one half dΔ. -/
theorem tensorDiv_hermitianHessian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (Y : TangentSpace 𝓘(ℝ, E) x) :
    tensorDiv g (hermitianHessian g v) x Y =
      mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x Y / 2 := by
  classical
  let e := smoothOrthoFrameBasis g x
  let Je := e.map (canonicalJEquiv x)
  have he := frame_orthonormal g x
  have hJe : ∀ i j, g.inner x (Je i) (Je j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    change g.inner x (ComplexManifold.canonicalRealTangentJ x (e i))
      (ComplexManifold.canonicalRealTangentJ x (e j)) = _
    rw [hg.1 x]
    exact he i j
  let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v))
  let K := totalNabla0SFun 2 (LeviCivita g) A x
  have ht (U V W : TangentSpace 𝓘(ℝ, E) x) :
      nablaBilinear g (hermitianHessian g v) x U V W = K ![U, V, W] :=
    nablaBilinear_eq_totalNabla g _ A (twistedTensor_dc g hg v) x U V W
  have hj : (∑ i, nablaBilinear g (hermitianHessian g v) x (Je i) (Je i) Y) =
      ∑ i, nablaBilinear g (hermitianHessian g v) x (e i) (e i) Y := by
    simp only [ht]
    exact (trace_first_two_eq_sum g x K Je hJe Y).symm.trans
      (trace_first_two_eq_sum g x K e he Y)
  have hc := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => nabla_hermitian_cyclic_pair g hg v x (e i) Y)
  change (∑ i, (nablaBilinear g (hermitianHessian g v) x (e i) (e i) Y +
    nablaBilinear g (hermitianHessian g v) x (Je i) (Je i) Y)) = _ at hc
  rw [Finset.sum_add_distrib, hj] at hc
  have htrace := trace_nabla_hermitianHessian g hg v x Y
  change (∑ i, nablaBilinear g (hermitianHessian g v) x Y (e i) (e i)) = _ at htrace
  rw [htrace] at hc
  unfold tensorDiv
  change (∑ i, nablaBilinear g (hermitianHessian g v) x (e i) (e i) Y) = _
  linarith

omit [T2Space M] in
private theorem metricFlat_isInvertible (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    (g.inner x).IsInvertible := by
  let e : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
    (metricFlatMap g x).trans LinearMap.toContinuousLinearMap
  let c := e.toContinuousLinearEquiv
  refine ⟨c, ?_⟩
  ext Y Z
  rfl

private theorem raised_hermitian_eq_inverse (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (Y : TangentSpace 𝓘(ℝ, E) x) :
    raised g (hermitianHessian g v) x Y = (g.inner x).inverse
      ((DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v)).twistedBilinear
        ComplexManifold.canonicalRealTangentJ x Y) := by
  apply (metricFlatMap g x).injective
  ext Z
  rw [metricFlatMap_apply, inner_raised, metricFlatMap_apply]
  rw [(metricFlat_isInvertible g x).self_apply_inverse]
  rw [DifferentialForm.twistedBilinear_apply]
  simpa only [twistedTensor_apply] using (twistedTensor_dc g hg v x Y Z).symm

/-- Raising the actual Hermitian Hessian and applying it to a smooth vector field
produces a smooth section of the original tangent bundle. -/
theorem raised_hermitian_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (T% fun x => raised g (hermitianHessian g v) x (Y x)) := by
  have hi := g.contMDiff.clm_bundle_inverse (metricFlat_isInvertible g)
  have hA := hi.clm_bundle_comp
    ((DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v)).contMDiff_twistedBilinear
      ComplexManifold.canonicalRealTangentJ)
  have h := hA.clm_bundle_apply Y.contMDiff
  convert h using 1
  funext x
  congr 1
  exact raised_hermitian_eq_inverse g hg v x (Y x)

/-- The physical Dirichlet flux is genuinely smooth; no flux field is supplied. -/
theorem fluxValue_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (fluxValue g v)) := by
  let V : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨gradientFun g v, gradientFun_smooth g v.contMDiff⟩
  exact (((Δ_g_contMDiff g v).div_const 2).smul_section V.contMDiff).sub_section
    (raised_hermitian_smooth g hg v V)

private theorem cov_raised_hermitian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (U : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯)
    (x : M) (X Z : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (LeviCivita g (fun p => raised g (hermitianHessian g v) p (U p)) x X) Z =
      nablaBilinear g (hermitianHessian g v) x X (U x) Z +
        hermitianHessian g v x (LeviCivita g U x X) Z := by
  let Z' : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨smoothExtensionTangent x Z, smoothExtensionTangent_contMDiff x Z⟩
  have hZ : Z' x = Z := smoothExtensionTangent_eq x Z
  let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v))
  have hn := nablaBilinear_eval_sections g (hermitianHessian g v) A
    (twistedTensor_dc g hg v) U Z' x X
  have hm := (LeviCivita_isMetricCompatible g).mvfderiv_inner X
    ((raised_hermitian_smooth g hg v U).mdifferentiable (by simp) x)
    (Z'.contMDiff.mdifferentiable (by simp) x)
  have hf : (fun p => g.inner p (raised g (hermitianHessian g v) p (U p)) (Z' p)) =
      fun p => hermitianHessian g v p (U p) (Z' p) :=
    funext fun p => inner_raised g _ p _ _
  rw [hf, hZ, inner_raised] at hm
  rw [hZ] at hn
  linarith

omit [T2Space M] in
private theorem divergence_eq_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) :
    divergence (LeviCivita g) X x = ∑ i : Fin (Module.finrank ℝ E),
      g.inner x (LeviCivita g X x (smoothOrthoFrameBasis g x i))
        (smoothOrthoFrameBasis g x i) := by
  rw [divergence_eq, ortho_trace g x (smoothOrthoFrameBasis g x) (frame_orthonormal g x)]
  apply Finset.sum_congr rfl
  intro i _
  exact g.symm x _ _

private theorem raised_grad_hessian_contraction (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E), hermitianHessian g v x
      (LeviCivita g (gradientFun g v) x (smoothOrthoFrameBasis g x i))
      (smoothOrthoFrameBasis g x i)) =
      tensorPair g (hermitianHessian g v) (hessFun g v) x := by
  classical
  let e := smoothOrthoFrameBasis g x
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  let W := LeviCivita g (gradientFun g v) x (e i)
  change hermitianHessian g v x W (e i) = _
  conv_lhs => rw [← e.sum_repr W]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [ortho_repr g x e (frame_orthonormal g x) W j]
  have hw : g.inner x W (e j) = hessFun g v x (e i) (e j) :=
    (hessFun_eq_cov_grad g v.contMDiff x (e i) (e j)).symm
  rw [g.symm x (e j) W, hw, hermitianHessian_symm g v x (e j) (e i)]
  ring

/-- The divergence of the raised Hermitian Hessian applied to grad v is the
physical dΔ/2 pairing plus its squared Hilbert–Schmidt norm. -/
theorem divergence_raised_hermitian_gradient (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    divergence (LeviCivita g)
      (fun p => raised g (hermitianHessian g v) p (gradientFun g v p)) x =
      mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x (gradientFun g v x) / 2 +
        tensorSq g (hermitianHessian g v) x := by
  let V : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨gradientFun g v, gradientFun_smooth g v.contMDiff⟩
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E),
        (nablaBilinear g (hermitianHessian g v) x (smoothOrthoFrameBasis g x i)
          (V x) (smoothOrthoFrameBasis g x i) +
        hermitianHessian g v x (LeviCivita g V x (smoothOrthoFrameBasis g x i))
          (smoothOrthoFrameBasis g x i)) := by
      rw [divergence_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact cov_raised_hermitian g hg v V x _ _
    _ = tensorDiv g (hermitianHessian g v) x (V x) +
        tensorPair g (hermitianHessian g v) (hessFun g v) x := by
      rw [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        exact nablaBilinear_symm g _ (hermitianHessian_symm g v) x _ _ _
      · exact raised_grad_hessian_contraction g v x
    _ = _ := by
      rw [tensorDiv_hermitianHessian g hg, hermitianHessian_pair g hg.1]
      rfl

/-- The smooth physical flux has precisely the bulk-gap divergence. -/
theorem divergence_flux (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    divergenceG g ⟨fluxValue g v, fluxValue_smooth g hg v⟩ x = bulkGap g v x := by
  let V : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨gradientFun g v, gradientFun_smooth g v.contMDiff⟩
  have hV := V.contMDiff.mdifferentiable (by simp) x
  have hB := (raised_hermitian_smooth g hg v V).mdifferentiable (by simp) x
  have hf := ((Δ_g_contMDiff g v).div_const 2).mdifferentiable (by simp) x
  have hfV := (((Δ_g_contMDiff g v).div_const 2).smul_section V.contMDiff).mdifferentiable
    (by simp) x
  rw [← divergence_levi_eq]
  change divergence (LeviCivita g) ((fun p => ΔG g v p / 2) • V -
    (fun p => raised g (hermitianHessian g v) p (V p))) x = _
  rw [divergence_sub _ hfV hB, divergence_smul _ inferInstance hf hV]
  have hdiv : divergence (LeviCivita g) V x = ΔG g v x :=
    laplacian_levi_eq g v.contMDiff x
  rw [hdiv]
  have hd : mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p / 2) x (V x) =
      mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x (V x) / 2 := by
    have h := ((Δ_g_contMDiff g v).mdifferentiable (by simp) x).hasMFDerivAt.const_smul
      (1 / 2 : ℝ)
    have hh := congrArg (fun T => T (V x)) h.mfderiv
    change mvfderiv 𝓘(ℝ, E) (fun p => (1 / 2 : ℝ) * ΔG g v p) x (V x) =
      (1 / 2 : ℝ) * mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x (V x) at hh
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hh
  rw [hd]
  change _ - divergence (LeviCivita g)
    (fun p => raised g (hermitianHessian g v) p (gradientFun g v p)) x = _
  rw [divergence_raised_hermitian_gradient g hg]
  unfold bulkGap
  change (ΔG g v x / 2) * ΔG g v x +
    mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x (gradientFun g v x) / 2 -
    (mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x (gradientFun g v x) / 2 + _) = _
  ring

/-- The full local physical tensor and flux contract, with no boundary hypotheses. -/
theorem localContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    LocalContract g := by
  refine ⟨fun B C x _ e he => tensorPair_basis g B C x e he,
    fun B C x => ⟨tensorSq_nonneg g B x, abs_tensorPair_le g B C x⟩,
    fun B C x hB _ => tensorPair_eq_trace g B C x hB, ?_⟩
  intro v
  exact ⟨hermitianHessian_symm g v, hermitianHessian_canonicalJ g v,
    trace_hermitianHessian g hg v, hermitianHessian_pair g hg.1 v,
    tensorDiv_hermitianHessian g hg v,
    ⟨⟨fluxValue g v, fluxValue_smooth g hg v⟩, fun _ => rfl, divergence_flux g hg v⟩⟩

/-- Smallness follows from the original second-countable T₁ topology; it is not
an extra premise in the boundary theorem. -/
private theorem small_of_secondCountable_T1 (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [T1Space X] : Small.{0} X := by
  classical
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis X
  apply small_of_injective (f := fun x : X => {n : ℕ | x ∈ b n})
  intro x y hxy
  by_contra hne
  obtain ⟨s, ⟨n, rfl⟩, hx, hy⟩ := hb.exists_mem_of_ne hne
  exact hy ((Set.ext_iff.mp hxy n).mp hx)

omit [T2Space M] in
/-- Positivity of the true gradient square is derived from regularity. -/
theorem normGradSq_pos_of_regular (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : M → ℝ) (a : ℝ) (hreg : RegularLevel (E := E) rho a) (x : M)
    (hx : rho x = a) : 0 < normGradSqFun g rho x := by
  refine lt_of_le_of_ne (normGradSqFun_nonneg g rho x) ?_
  intro hz
  exact hreg x hx (normGradSqFun_eq_zero_iff.mp hz.symm)

/-- The zero-rank Hessian and its actual physical Laplacian vanish. -/
theorem zero_rank_hessian_laplacian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hz : Module.finrank ℂ E = 0) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    hermitianHessian g v x = 0 ∧ ΔG g v x = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hz
  let : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (Subsingleton E)
  constructor
  · ext Y Z
    rw [Subsingleton.elim Y 0]
    simp
  · change ΔG g ⟨v, v.contMDiff⟩ x = 0
    rw [← laplacian_levi_eq g v.contMDiff x]
    change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      ((LeviCivita g) (gradientFun g v) x).toLinearMap = 0
    rw [Subsingleton.elim ((LeviCivita g) (gradientFun g v) x).toLinearMap 0, map_zero]

omit [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- In zero rank every point is critical, so a regular level is genuinely empty. -/
theorem zero_rank_regular_level_empty (hz : Module.finrank ℂ E = 0)
    (rho : M → ℝ) (a : ℝ) (hreg : RegularLevel (E := E) rho a) :
    IsEmpty (Level rho a) := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hz
  refine ⟨fun y => hreg y.val y.property ?_⟩
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) rho y.val = 0
  let : Subsingleton (TangentSpace 𝓘(ℝ, E) y.val) := inferInstanceAs (Subsingleton E)
  ext Y
  rw [Subsingleton.elim Y 0, map_zero]
  rfl

omit [T2Space M] in
/-- The normal formula has unit physical length at every genuine regular point. -/
theorem normalValue_unit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : M → ℝ) (x : M) (hx : 0 < normGradSqFun g rho x) :
    g.inner x (normalValue g rho x) (normalValue g rho x) = 1 := by
  have hs := (Real.sqrt_pos.mpr hx).ne'
  have hsq := Real.sq_sqrt hx.le
  unfold normalValue
  simp only [map_smul, smul_apply, smul_eq_mul]
  change (Real.sqrt (normGradSqFun g rho x))⁻¹ *
    ((Real.sqrt (normGradSqFun g rho x))⁻¹ * normGradSqFun g rho x) = 1
  field_simp
  nlinarith [hsq]

omit [T2Space M] in
/-- The outward direction has positive defining derivative. -/
theorem normalValue_derivative (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : M → ℝ) (x : M) (hx : 0 < normGradSqFun g rho x) :
    mvfderiv 𝓘(ℝ, E) rho x (normalValue g rho x) =
      Real.sqrt (normGradSqFun g rho x) := by
  have hs := (Real.sqrt_pos.mpr hx).ne'
  have hsq := Real.sq_sqrt hx.le
  have hr : mvfderiv 𝓘(ℝ, E) rho x (gradientFun g rho x) = normGradSqFun g rho x := by
    rw [← inner_gradientFun]
    rfl
  rw [normalValue, map_smul, smul_eq_mul, hr]
  field_simp
  nlinarith [hsq]

/-- The physical Ricci tensor also vanishes in real rank zero. -/
theorem zero_rank_ricci (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hz : Module.finrank ℂ E = 0) (x : M) : ricciTensor g x = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hz
  let : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (Subsingleton E)
  ext Y Z
  change ricciTensorBilin g x Y Z = 0
  rw [Subsingleton.elim Y 0, map_zero, LinearMap.zero_apply]

section ModelChange
variable {R F N : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  [ChartedSpace R N] [IsManifold 𝓘(ℝ, R) ∞ N]

/-- The original topology is unchanged when the real chart model is replaced. -/
@[instance_reducible] private def realModelCharts (e : R ≃L[ℝ] F) : ChartedSpace F N :=
  ChartedSpace.transHomeomorph (M := N) e.toHomeomorph

private theorem realModelSmooth (e : R ≃L[ℝ] F) :
    letI := realModelCharts (N := N) e
    IsManifold 𝓘(ℝ, F) ∞ N := by
  let J := (𝓘(ℝ, R)).transContinuousLinearEquiv e
  let : IsManifold J ∞ N := inferInstance
  exact ChartedSpace.isManifold_transHomeomorph (I := J) (J := 𝓘(ℝ, F))
    e.toHomeomorph (fun _ => rfl)

/-- The model change is the identity on original points, with both smooth directions. -/
private def realModelDiffeomorph (e : R ≃L[ℝ] F) :
    letI := realModelCharts (N := N) e
    N ≃ₘ⟮𝓘(ℝ, R), 𝓘(ℝ, F)⟯ N := by
  let J := (𝓘(ℝ, R)).transContinuousLinearEquiv e
  let d := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) 𝓘(ℝ, R) N e
  let d' := ChartedSpace.transHomeomorphDiffeomorph (M := N) J 𝓘(ℝ, F)
    e.toHomeomorph (fun _ => rfl) ∞
  let : ChartedSpace F N := realModelCharts e
  exact d.trans d'

end ModelChange

/-- A type-zero presentation is constructed internally; the public boundary stays
on its literal original subtype. -/
private structure SmallRealModel (n : ℕ) where
  carrier : Type
  topology : TopologicalSpace carrier
  charts : letI := topology; ChartedSpace (Fin n → ℝ) carrier
  smooth : letI := topology; letI := charts;
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ carrier
  separated : letI := topology; T2Space carrier
  sigmaCompact : letI := topology; SigmaCompactSpace carrier
  equiv : letI := topology; letI := charts;
    carrier ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, E)⟯ M

private def smallRealModel (n : ℕ) (hn : Module.finrank ℝ E = n) :
    SmallRealModel (E := E) (M := M) n := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : Small.{0} M := small_of_secondCountable_T1 M
  let F := Fin n → ℝ
  let e : E ≃L[ℝ] F := (Module.finBasisOfFinrankEq ℝ E hn).equivFunL
  let c := realModelCharts (N := M) e
  let d := realModelDiffeomorph (N := M) e
  let : ChartedSpace F M := c
  let : IsManifold 𝓘(ℝ, F) ∞ M := realModelSmooth e
  let h : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let c' := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := F) h
  let : ChartedSpace F (Shrink.{0} M) := c'
  let : IsManifold 𝓘(ℝ, F) ∞ (Shrink.{0} M) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback h
  let d' := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := 𝓘(ℝ, F)) (n := ∞) h
  exact ⟨Shrink.{0} M, inferInstance, c', inferInstance,
    h.isEmbedding.t2Space, h.isClosedEmbedding.sigmaCompactSpace, d'.trans d.symm⟩

private theorem range_eq_ker_codim_one {R F : Type*} [AddCommGroup R] [Module ℝ R]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (i : R →ₗ[ℝ] F) (d : F →ₗ[ℝ] ℝ) (hi : Function.Injective i) (hd : d ≠ 0)
    (hcomp : d.comp i = 0) (hdim : Module.finrank ℝ R + 1 = Module.finrank ℝ F) :
    LinearMap.range i = LinearMap.ker d := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact congrArg (fun T : R →ₗ[ℝ] ℝ => T v) hcomp
  · rw [LinearMap.finrank_range_of_inj hi]
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hd
    omega

/-- Genuine regular-level geometry, constructed from the pinned finite-dimensional
level atlas and transported to the original subtype and original topology. -/
private def boundaryData (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (hreg : RegularLevel (E := E) rho a)
    (hpos : 0 < Module.finrank ℝ E) : BoundaryData g rho a := by
  classical
  let m := Module.finrank ℝ E - 1
  have hm : Module.finrank ℝ E = m + 1 := (Nat.sub_add_cancel hpos).symm
  let Q := smallRealModel (E := E) (M := M) (m + 1) hm
  let N := Q.carrier
  let : TopologicalSpace N := Q.topology
  let : ChartedSpace (Topology.Morse.MorseModel (m + 1)) N := Q.charts
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel (m + 1)) ∞ N := Q.smooth
  let : T2Space N := Q.separated
  let I := 𝓘(ℝ, Topology.Morse.MorseModel (m + 1))
  let Phi : N ≃ₘ⟮I, 𝓘(ℝ, E)⟯ M := Q.equiv
  let r : N → ℝ := rho ∘ Phi
  have hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r := rho.contMDiff.comp Phi.contMDiff
  have hregular : ∀ x : N, r x = a → ¬ Topology.Morse.IsCriticalPointAt I r x := by
    intro x hx hz
    apply hreg (Phi x) hx
    change mfderiv I 𝓘(ℝ, ℝ) r x = 0 at hz
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) rho (Phi x) = 0
    have hs : Function.Surjective (mfderiv I 𝓘(ℝ, E) Phi x) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x) (by simp)]
      exact (Phi.mfderivToContinuousLinearEquiv (by simp) x).surjective
    rw [mfderiv_comp x (rho.contMDiff.mdifferentiable (by simp) _)
      (Phi.contMDiff.mdifferentiable (by simp) _)] at hz
    ext Z
    obtain ⟨Y, rfl⟩ := hs Z
    exact congrArg (fun T => T Y) hz
  let LC := Topology.Morse.manifoldLevelSetChartedSpace I r a hr hregular
  let : ChartedSpace (Topology.Morse.MorseModel m) (Level r a) := LC
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel m) ∞ (Level r a) :=
    Topology.Morse.manifoldLevelSetIsManifold I r a hr hregular
  let h : Level rho a ≃ₜ Level r a := Phi.toHomeomorph.symm.subtype
    (fun x => by change rho x = a ↔ rho (Phi (Phi.symm x)) = a; rw [Phi.apply_symm_apply])
  let cb := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := Topology.Morse.MorseModel m) h
  let : ChartedSpace (Topology.Morse.MorseModel m) (Level rho a) := cb
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel m) ∞ (Level rho a) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback h
  let D := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (n := ∞) h
  have hdim : Module.finrank ℝ (Topology.Morse.MorseModel m) =
      Module.finrank ℝ (BoundaryModel (E := E)) := by simp [BoundaryModel, hm]
  let e : Topology.Morse.MorseModel m ≃L[ℝ] BoundaryModel (E := E) :=
    (LinearEquiv.ofFinrankEq _ _ hdim).toContinuousLinearEquiv
  let bc := realModelCharts (N := Level rho a) e
  let de := realModelDiffeomorph (N := Level rho a) e
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := bc
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := realModelSmooth e
  let DB := de.symm.trans D
  let inc : Level rho a → M := fun y => y.val
  have heq : inc = Phi ∘ (fun z : Level r a => z.val) ∘ DB := by
    funext y
    exact (Phi.apply_symm_apply y.val).symm
  have hlevel := Topology.Morse.contMDiff_levelSetInclusion I r a hr hregular
  have hi : ContMDiff 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E) ∞ inc := by
    rw [heq]
    exact Phi.contMDiff.comp (hlevel.comp DB.contMDiff)
  have hinj : ∀ y, Function.Injective
      (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E) inc y) := by
    intro y
    rw [heq, mfderiv_comp y (Phi.contMDiff.mdifferentiable (by simp) _)
      ((hlevel.comp DB.contMDiff).mdifferentiable (by simp) _),
      mfderiv_comp y (hlevel.mdifferentiable (by simp) _)
        (DB.contMDiff.mdifferentiable (by simp) _)]
    have hp : Function.Injective (mfderiv I 𝓘(ℝ, E) Phi ((DB y).val)) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi) (x := (DB y).val) (by simp)]
      exact (Phi.mfderivToContinuousLinearEquiv (by simp) ((DB y).val)).injective
    have hb : Function.Injective (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
        𝓘(ℝ, Topology.Morse.MorseModel m) DB y) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := DB) (x := y) (by simp)]
      exact (DB.mfderivToContinuousLinearEquiv (by simp) y).injective
    exact hp.comp ((Topology.Morse.mfderiv_manifoldLevelSetInclusion_injective
      I r a hr hregular (DB y)).comp hb)
  refine ⟨bc, inferInstance, g.pullback inc hi hinj, hi, hinj, ?_, fun _ _ _ => rfl⟩
  intro y
  let T := mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E) inc y
  let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) rho y.val
  have hd : d.toLinearMap ≠ 0 := by
    intro hz
    apply hreg y.val y.property
    ext Z
    exact congrArg (fun T : TangentSpace 𝓘(ℝ, E) y.val →ₗ[ℝ] ℝ => T Z) hz
  have hc : d.comp T = 0 := by
    rw [← mfderiv_comp y (rho.contMDiff.mdifferentiable (by simp) _) (hi.mdifferentiable
      (by simp) _)]
    have he : (rho ∘ inc) = fun _ : Level rho a => a := funext fun z => z.property
    rw [he, mfderiv_const]
    rfl
  have hdim' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, BoundaryModel (E := E)) y) + 1 =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y.val) := by
    change Module.finrank ℝ (BoundaryModel (E := E)) + 1 = Module.finrank ℝ E
    simp [BoundaryModel, hm]
  have he := range_eq_ker_codim_one T.toLinearMap d.toLinearMap (hinj y) hd
    (congrArg ContinuousLinearMap.toLinearMap hc) hdim'
  exact congrArg (fun U : Submodule ℝ (TangentSpace 𝓘(ℝ, E) y.val) => U.carrier) he

/-- Smoothness can be tested after a finite-dimensional immersed inclusion, provided
continuity into the original submanifold topology is retained. -/
private theorem smooth_of_immersed_comp
    {R F W S T N : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace S] [ChartedSpace R S]
    [TopologicalSpace T] [ChartedSpace F T] [IsManifold 𝓘(ℝ, F) ∞ T]
    [TopologicalSpace N] [ChartedSpace W N] [IsManifold 𝓘(ℝ, W) ∞ N]
    (i : T → N) (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, W) ∞ i)
    (hi' : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, W) i y))
    (f : S → T) (hf : Continuous f)
    (hif : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, W) ∞ (i ∘ f)) :
    ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, F) ∞ f := by
  classical
  rw [contMDiff_infty]
  intro k x
  let n : WithTop ℕ∞ := (max 1 k : ℕ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast le_max_left 1 k
  have hn' : n ≠ ∞ := by dsimp [n]; exact_mod_cast ENat.natCast_ne_top (max 1 k)
  let y := f x
  let A := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, W) i y
  let L : W →L[ℝ] F := A.toLinearMap.leftInverse.toContinuousLinearMap
  have hLA : L.comp A = ContinuousLinearMap.id ℝ F := by
    ext Z
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hi' y)) Z
  let G : T → F := L ∘ extChartAt 𝓘(ℝ, W) (i y) ∘ i
  have hchart : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (extChartAt 𝓘(ℝ, W) (i y)) (i y) :=
    contMDiffAt_extChartAt
  have hG : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ G y :=
    L.contMDiff.contMDiffAt.comp y (hchart.comp y (hi y))
  have hDG : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) G y = ContinuousLinearMap.id ℝ F := by
    rw [mfderiv_comp y ((L.contMDiff (n := ∞)).mdifferentiable (by simp) _)
      ((hchart.comp y (hi y)).mdifferentiableAt (by simp)),
      mfderiv_comp y (hchart.mdifferentiableAt (by simp))
        (hi.mdifferentiable (by simp) y), ContinuousLinearMap.mfderiv_eq,
      mfderiv_extChartAt_self]
    change L.comp ((ContinuousLinearMap.id ℝ W).comp A) = ContinuousLinearMap.id ℝ F
    ext Z
    exact congrArg (fun T => T Z) hLA
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) n G y :=
    DifferentialGeometry.Coordinates.contMDiffAt_isLocalDiffeomorphAt_of_mfderiv
      hn hn' (hG.of_le (by simp [n])) (by rw [hDG]; exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩)
  have hGf : ContMDiffAt 𝓘(ℝ, R) 𝓘(ℝ, F) n (G ∘ f) x :=
    (L.contMDiff.contMDiffAt.comp x (hchart.comp x (hif x))).of_le (by simp [n])
  have heq : hloc.localInverse ∘ (G ∘ f) =ᶠ[𝓝 x] f := by
    filter_upwards [(hf.continuousAt.preimage_mem_nhds
      (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target))] with z hz
    exact hloc.localInverse_left_inv hz
  exact ((hloc.contMDiffAt_localInverse.comp x hGf).congr_of_eventuallyEq heq.symm).of_le
    (by dsimp [n]; exact_mod_cast le_max_right 1 k)

omit [T2Space M] in
/-- The identity between any two induced level atlases is smooth; no choice of
atlas enters the Dirichlet statement. -/
private theorem boundary_id_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {rho : M → ℝ} {a : ℝ} (B C : BoundaryData g rho a) :
    @ContMDiff ℝ _ (BoundaryModel (E := E)) _ _
      (BoundaryModel (E := E)) _ 𝓘(ℝ, BoundaryModel (E := E))
      (Level rho a) _ B.charts
      (BoundaryModel (E := E)) _ _ (BoundaryModel (E := E)) _
      𝓘(ℝ, BoundaryModel (E := E)) (Level rho a) _ C.charts ∞ id := by
  exact @smooth_of_immersed_comp
    (BoundaryModel (E := E)) (BoundaryModel (E := E)) E
    (Level rho a) (Level rho a) M
    _ _ _ _ _ _ _ _
    _ B.charts _ C.charts C.smooth _ _ _
    (fun y => y.val) C.inclusion_smooth C.inclusion_injective_derivative
    id continuous_id B.inclusion_smooth

end LocalCalculus

/-- The induced physical surface measure is independent of the regular-level atlas. -/
theorem surfaceMeasure_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {rho : M → ℝ} {a : ℝ} (B C : BoundaryData g rho a) :
    surfaceMeasure g B = surfaceMeasure g C := by
  let hBC := boundary_id_smooth g B C
  let hCB := boundary_id_smooth g C B
  let d := @Diffeomorph.mk ℝ _
    (BoundaryModel (E := E)) _ _ (BoundaryModel (E := E)) _ _
    (BoundaryModel (E := E)) _ (BoundaryModel (E := E)) _
    𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, BoundaryModel (E := E))
    (Level rho a) _ B.charts (Level rho a) _ C.charts ∞
    (Equiv.refl (Level rho a)) hBC hCB
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := B.charts
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := B.smooth
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : LocallyCompactSpace (Level rho a) :=
    ChartedSpace.locallyCompactSpace (BoundaryModel (E := E)) (Level rho a)
  let : SecondCountableTopology (Level rho a) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SigmaCompactSpace (Level rho a) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let gB := @Diffeomorph.pullbackMetricCross _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ B.charts B.smooth _ _ C.charts C.smooth _ C.metric d
  have hmetric : gB = B.metric := by
    ext y Y Z
    simp only [gB, Diffeomorph.pullbackMetricCross, Diffeomorph.pullbackInnerCross,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
    rw [C.induced_inner, B.induced_inner]
    have hchain := @mfderiv_comp ℝ _
      _ _ _ _ _ _ _ _ B.charts _ _ _ _ _ _ _ _ C.charts
      E _ _ E _ 𝓘(ℝ, E) M _ _ d y (fun y => y.val)
      (@ContMDiff.mdifferentiable ℝ _ _ _ _ _ _ _ _ _ C.charts
        _ _ _ _ _ _ _ _ _ _ ∞ C.inclusion_smooth (by simp) _)
      (@ContMDiff.mdifferentiable ℝ _ _ _ _ _ _ _ _ _ B.charts
        _ _ _ _ _ _ _ _ C.charts _ ∞ hBC (by simp) y)
    have hY := congrArg (fun T => T Y) hchain
    have hZ := congrArg (fun T => T Z) hchain
    change g.inner y.val _ _ = g.inner y.val _ _
    exact congrArg₂ (fun U V : E => g.inner y.val U V) hY.symm hZ.symm
  have hvol := @riemannianVolumeMeasure_pullback_cross
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ B.charts B.smooth _ _ C.charts C.smooth _ _ _ _ _ C.metric d
  dsimp only [gB] at hmetric
  rw [hmetric] at hvol
  exact hvol.trans (Measure.map_id)

/-- Full intrinsic boundary uniqueness, including the original physical measure. -/
theorem boundaryUniqueness (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    BoundaryUniqueness g := by
  intro rho a _ B C
  exact ⟨surfaceMeasure_eq g B C, boundary_id_smooth g B C, boundary_id_smooth g C B⟩

section RealTransport
variable {R F S T : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [FiniteDimensional ℝ R] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace S] [ChartedSpace R S]
  [IsManifold 𝓘(ℝ, R) ∞ S] [T2Space S] [SigmaCompactSpace S]
  [TopologicalSpace T] [ChartedSpace F T] [IsManifold 𝓘(ℝ, F) ∞ T]
  [T2Space T] [SigmaCompactSpace T]
private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : MeasurableSpace T := borel T
private local instance : BorelSpace T := ⟨rfl⟩

private theorem setIntegral_pullback_metric (g : SmoothRiemannianMetric 𝓘(ℝ, F) T)
    (Phi : S ≃ₘ⟮𝓘(ℝ, R), 𝓘(ℝ, F)⟯ T) (f : T → ℝ) (A : Set T) :
    (∫ x in Phi ⁻¹' A, f (Phi x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, R) S (Diffeomorph.pullbackMetricCross g Phi)) =
      ∫ x in A, f x ∂riemannianVolumeMeasure 𝓘(ℝ, F) T g := by
  rw [riemannianVolumeMeasure_pullback_cross]
  have h := setIntegral_map_equiv (μ := riemannianVolumeMeasure 𝓘(ℝ, F) T g)
    Phi.toHomeomorph.symm.toMeasurableEquiv (fun x => f (Phi x)) (Phi ⁻¹' A)
  simpa only [Homeomorph.toMeasurableEquiv_coe, Diffeomorph.coe_toHomeomorph_symm,
    Set.preimage_preimage, Function.comp_def, Diffeomorph.apply_symm_apply,
    Set.preimage_id'] using h

omit [SigmaCompactSpace S] [T2Space T] [SigmaCompactSpace T] in
private theorem normGradSq_pullback_metric (g : SmoothRiemannianMetric 𝓘(ℝ, F) T)
    (Phi : S ≃ₘ⟮𝓘(ℝ, R), 𝓘(ℝ, F)⟯ T) (f : T → ℝ)
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (x : S) :
    normGradSqFun (Diffeomorph.pullbackMetricCross g Phi) (f ∘ Phi) x =
      normGradSqFun g f (Phi x) := by
  change (Diffeomorph.pullbackMetricCross g Phi).inner x
    (gradientFun (Diffeomorph.pullbackMetricCross g Phi) (f ∘ Phi) x)
    (gradientFun (Diffeomorph.pullbackMetricCross g Phi) (f ∘ Phi) x) =
    g.inner (Phi x) (gradientFun g f (Phi x)) (gradientFun g f (Phi x))
  rw [gradientFun_pullbackCross g Phi f x (hf.mdifferentiable (by simp) _),
    Diffeomorph.pullbackMetricCross_inner,
    ← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x) (by simp)]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

omit [SigmaCompactSpace S] [SigmaCompactSpace T] [T2Space S] [T2Space T] in
private theorem pushFwd_symm_cancel
    (Phi : S ≃ₘ⟮𝓘(ℝ, R), 𝓘(ℝ, F)⟯ T)
    (X : Cₛ^∞⟮𝓘(ℝ, F); F, (TangentSpace 𝓘(ℝ, F) : T → Type _)⟯) :
    pushFwdSectionCross Phi (pushFwdSectionCross Phi.symm X) = X := by
  ext y
  obtain ⟨x, rfl⟩ := Phi.surjective y
  change pushFwdSectionCross Phi (pushFwdSectionCross Phi.symm X) (Phi x) = X (Phi x)
  rw [pushFwdSectionCross_apply_at_image]
  have hx : pushFwdSectionCross Phi.symm X x =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) Phi.symm (Phi x) (X (Phi x)) := by
    exact (congrArg (fun z : S => (pushFwdSectionCross Phi.symm X z : R))
      (Phi.symm_apply_apply x)).symm.trans
        (pushFwdSectionCross_apply_at_image Phi.symm X (Phi x))
  rw [hx]
  have hc := mfderiv_comp (Phi x) (Phi.contMDiff.mdifferentiable (by simp) _)
    (Phi.symm.contMDiff.mdifferentiable (by simp) _)
  have he : (Phi ∘ Phi.symm : T → T) = id := funext Phi.apply_symm_apply
  rw [he, mfderiv_id] at hc
  have hb := congrArg (fun z : S =>
    ((mfderiv 𝓘(ℝ, R) 𝓘(ℝ, F) Phi z)
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) Phi.symm (Phi x)) (X (Phi x))) : F))
    (Phi.symm_apply_apply x)
  exact hb.symm.trans (congrArg (fun A => A (X (Phi x))) hc.symm)

omit [SigmaCompactSpace S] [SigmaCompactSpace T] in
private theorem divergence_pullback_metric (g : SmoothRiemannianMetric 𝓘(ℝ, F) T)
    (Phi : S ≃ₘ⟮𝓘(ℝ, R), 𝓘(ℝ, F)⟯ T)
    (X : Cₛ^∞⟮𝓘(ℝ, F); F, (TangentSpace 𝓘(ℝ, F) : T → Type _)⟯) (x : S) :
    divergenceG (Diffeomorph.pullbackMetricCross g Phi)
      (pushFwdSectionCross Phi.symm X) x = divergenceG g X (Phi x) := by
  rw [← divergence_levi_eq, ← divergence_levi_eq]
  have h := divergence_metricCov_pullbackCross g Phi (pushFwdSectionCross Phi.symm X) x
  rw [pushFwd_symm_cancel] at h
  exact h

omit [SigmaCompactSpace S] [SigmaCompactSpace T] [T2Space S] [T2Space T] in
private theorem derivative_pullback_section
    (Phi : S ≃ₘ⟮𝓘(ℝ, R), 𝓘(ℝ, F)⟯ T)
    (X : Cₛ^∞⟮𝓘(ℝ, F); F, (TangentSpace 𝓘(ℝ, F) : T → Type _)⟯)
    (f : T → ℝ) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (x : S) :
    mvfderiv 𝓘(ℝ, R) (f ∘ Phi) x (pushFwdSectionCross Phi.symm X x) =
      mvfderiv 𝓘(ℝ, F) f (Phi x) (X (Phi x)) := by
  rw [mvfderiv_comp_apply x (hf.mdifferentiable (by simp) _)
    (Phi.contMDiff.mdifferentiable (by simp) _) _]
  have h := congrArg (fun Y => Y (Phi x)) (pushFwd_symm_cancel Phi X)
  rw [pushFwdSectionCross_apply_at_image] at h
  exact congrArg (mvfderiv 𝓘(ℝ, F) f (Phi x)) h

end RealTransport

/-- The original boundary volume is transported from the actual native regular level.
The equality is proved from the induced metrics, not built into the surface measure. -/
private theorem boundary_volume_transport (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Topology.Morse.MorseModel (n + 1)) N]
    [IsManifold 𝓘(ℝ, Topology.Morse.MorseModel (n + 1)) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (Phi : N ≃ₘ⟮𝓘(ℝ, Topology.Morse.MorseModel (n + 1)), 𝓘(ℝ, E)⟯ M)
    (hr : ContMDiff 𝓘(ℝ, Topology.Morse.MorseModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (rho ∘ Phi))
    (hreg : ∀ x : N, rho (Phi x) = a →
      ¬ Topology.Morse.IsCriticalPointAt
        𝓘(ℝ, Topology.Morse.MorseModel (n + 1)) (rho ∘ Phi) x) :
    letI := B.charts
    letI := B.smooth
    let I := 𝓘(ℝ, Topology.Morse.MorseModel (n + 1))
    let r : N → ℝ := rho ∘ Phi
    letI := Topology.Morse.manifoldLevelSetChartedSpace I r a hr hreg
    letI := Topology.Morse.manifoldLevelSetIsManifold I r a hr hreg
    letI : SigmaCompactSpace (Level r a) :=
      (isClosed_eq hr.continuous continuous_const).sigmaCompactSpace
    ∃ D : Level rho a ≃ₘ⟮𝓘(ℝ, BoundaryModel (E := E)),
        𝓘(ℝ, Topology.Morse.MorseModel n)⟯ Level r a,
      (∀ y, (D y).val = Phi.symm y.val) ∧
      surfaceMeasure g B = Measure.map (D.symm : Level r a → Level rho a)
        (riemannianVolumeMeasure 𝓘(ℝ, Topology.Morse.MorseModel n) (Level r a)
          (Topology.Morse.levelSetMetric I
            (Diffeomorph.pullbackMetricCross g Phi) r a hr hreg)) := by
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := B.charts
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := B.smooth
  let I := 𝓘(ℝ, Topology.Morse.MorseModel (n + 1))
  let r : N → ℝ := rho ∘ Phi
  let : ChartedSpace (Topology.Morse.MorseModel n) (Level r a) :=
    Topology.Morse.manifoldLevelSetChartedSpace I r a hr hreg
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel n) ∞ (Level r a) :=
    Topology.Morse.manifoldLevelSetIsManifold I r a hr hreg
  let : SigmaCompactSpace (Level r a) :=
    (isClosed_eq hr.continuous continuous_const).sigmaCompactSpace
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : LocallyCompactSpace (Level rho a) :=
    ChartedSpace.locallyCompactSpace (BoundaryModel (E := E)) (Level rho a)
  let : SecondCountableTopology (Level rho a) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SigmaCompactSpace (Level rho a) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let h : Level rho a ≃ₜ Level r a := Phi.toHomeomorph.symm.subtype
    (fun x => by change rho x = a ↔ rho (Phi (Phi.symm x)) = a; rw [Phi.apply_symm_apply])
  have hi := Topology.Morse.contMDiff_levelSetInclusion I r a hr hreg
  have hinj := Topology.Morse.mfderiv_manifoldLevelSetInclusion_injective I r a hr hreg
  have hh : ContMDiff 𝓘(ℝ, BoundaryModel (E := E))
      𝓘(ℝ, Topology.Morse.MorseModel n) ∞ h := by
    apply smooth_of_immersed_comp (fun y : Level r a => y.val) hi hinj h h.continuous
    exact Phi.symm.contMDiff.comp B.inclusion_smooth
  have hh' : ContMDiff 𝓘(ℝ, Topology.Morse.MorseModel n)
      𝓘(ℝ, BoundaryModel (E := E)) ∞ h.symm := by
    apply smooth_of_immersed_comp (fun y : Level rho a => y.val)
      B.inclusion_smooth B.inclusion_injective_derivative h.symm h.symm.continuous
    exact Phi.contMDiff.comp hi
  let D : Level rho a ≃ₘ⟮𝓘(ℝ, BoundaryModel (E := E)),
      𝓘(ℝ, Topology.Morse.MorseModel n)⟯ Level r a := ⟨h.toEquiv, hh, hh'⟩
  let gN := Diffeomorph.pullbackMetricCross g Phi
  let gC := Topology.Morse.levelSetMetric I gN r a hr hreg
  have hm : Diffeomorph.pullbackMetricCross gC D = B.metric := by
    ext y Y Z
    rw [Diffeomorph.pullbackMetricCross_inner]
    change gN.inner (D y).val
      (mfderiv 𝓘(ℝ, Topology.Morse.MorseModel n) I (fun z : Level r a => z.val)
        (D y) (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
          𝓘(ℝ, Topology.Morse.MorseModel n) D y Y))
      (mfderiv 𝓘(ℝ, Topology.Morse.MorseModel n) I (fun z : Level r a => z.val)
        (D y) (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
          𝓘(ℝ, Topology.Morse.MorseModel n) D y Z)) = _
    rw [Diffeomorph.pullbackMetricCross_inner, B.induced_inner]
    have he : Phi ∘ (fun z : Level r a => z.val) ∘ D =
        (fun y : Level rho a => y.val) := funext fun y => Phi.apply_symm_apply y.val
    have hc := mfderiv_comp y (Phi.contMDiff.mdifferentiable (by simp) _)
      ((hi.comp D.contMDiff).mdifferentiable (by simp) _)
    rw [mfderiv_comp y (hi.mdifferentiable (by simp) _)
      (D.contMDiff.mdifferentiable (by simp) _), he] at hc
    have hY := congrArg (fun A : BoundaryModel (E := E) →L[ℝ] E => A Y) hc
    have hZ := congrArg (fun A : BoundaryModel (E := E) →L[ℝ] E => A Z) hc
    have hp : Phi (D y).val = y.val := Phi.apply_symm_apply y.val
    have hb := congrArg (fun x : M => fun U V : E => g.inner x U V) hp
    calc
      _ = g.inner y.val _ _ := congrArg (fun A : E → E → ℝ => A _ _) hb
      _ = _ := congrArg₂ (fun U V : E => g.inner y.val U V) hY.symm hZ.symm
  refine ⟨D, fun _ => rfl, ?_⟩
  have hvol := riemannianVolumeMeasure_pullback_cross gC D
  rw [hm] at hvol
  exact hvol

/-- Stokes on the literal original level subtype, with its actual induced volume. -/
private theorem integral_divergence_boundary (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hcompact : IsCompact (domain rho a)) (hreg : RegularLevel (E := E) rho a)
    (hpos : 0 < Module.finrank ℝ E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯) :
    (∫ x in domain rho a, divergenceG g X x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
      ∫ y : Level rho a, g.inner y.val (X y.val) (normalValue g rho y.val)
        ∂surfaceMeasure g B := by
  classical
  let m := Module.finrank ℝ E - 1
  have hm : Module.finrank ℝ E = m + 1 := (Nat.sub_add_cancel hpos).symm
  let Q := smallRealModel (E := E) (M := M) (m + 1) hm
  let N := Q.carrier
  let : TopologicalSpace N := Q.topology
  let : ChartedSpace (Topology.Morse.MorseModel (m + 1)) N := Q.charts
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel (m + 1)) ∞ N := Q.smooth
  let : T2Space N := Q.separated
  let : SigmaCompactSpace N := Q.sigmaCompact
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let I := 𝓘(ℝ, Topology.Morse.MorseModel (m + 1))
  let Phi : N ≃ₘ⟮I, 𝓘(ℝ, E)⟯ M := Q.equiv
  let r : N → ℝ := rho ∘ Phi
  have hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r := rho.contMDiff.comp Phi.contMDiff
  have hregular : ∀ x : N, r x = a → ¬ Topology.Morse.IsCriticalPointAt I r x := by
    intro x hx hz
    apply hreg (Phi x) hx
    change mfderiv I 𝓘(ℝ, ℝ) r x = 0 at hz
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) rho (Phi x) = 0
    have hs : Function.Surjective (mfderiv I 𝓘(ℝ, E) Phi x) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x) (by simp)]
      exact (Phi.mfderivToContinuousLinearEquiv (by simp) x).surjective
    rw [mfderiv_comp x (rho.contMDiff.mdifferentiable (by simp) _)
      (Phi.contMDiff.mdifferentiable (by simp) _)] at hz
    ext Z
    obtain ⟨Y, rfl⟩ := hs Z
    exact congrArg (fun T => T Y) hz
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := B.charts
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := B.smooth
  let : ChartedSpace (Topology.Morse.MorseModel m) (Level r a) :=
    Topology.Morse.manifoldLevelSetChartedSpace I r a hr hregular
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel m) ∞ (Level r a) :=
    Topology.Morse.manifoldLevelSetIsManifold I r a hr hregular
  let : SigmaCompactSpace (Level r a) :=
    (isClosed_eq hr.continuous continuous_const).sigmaCompactSpace
  let gN := Diffeomorph.pullbackMetricCross g Phi
  let XN := pushFwdSectionCross Phi.symm X
  have hc : IsCompact {x : N | r x ≤ a} :=
    Phi.toHomeomorph.isCompact_preimage.mpr hcompact
  have hs := Topology.Morse.integral_sublevel_divergence_eq_levelSet_flux_of_isCompact
    I gN r a hr hregular hc XN
  obtain ⟨D, hD, hvol⟩ := boundary_volume_transport g rho a B Phi hr hregular
  have hv : (∫ x in {x : N | r x ≤ a}, divergenceG gN XN x
      ∂riemannianVolumeMeasure I N gN) =
      ∫ x in domain rho a, divergenceG g X x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
    calc
      _ = ∫ x in Phi ⁻¹' domain rho a, divergenceG g X (Phi x)
          ∂riemannianVolumeMeasure I N gN := by
        apply setIntegral_congr_fun
          (hcompact.measurableSet.preimage Phi.continuous.measurable)
        intro x _
        exact divergence_pullback_metric g Phi X x
      _ = _ := setIntegral_pullback_metric g Phi (divergenceG g X) (domain rho a)
  rw [hv] at hs
  refine hs.trans ?_
  rw [hvol]
  have hmap := integral_map_equiv
    (μ := riemannianVolumeMeasure 𝓘(ℝ, Topology.Morse.MorseModel m) (Level r a)
      (Topology.Morse.levelSetMetric I gN r a hr hregular))
    D.toHomeomorph.symm.toMeasurableEquiv
    (fun y : Level rho a => g.inner y.val (X y.val) (normalValue g rho y.val))
  simp only [Homeomorph.toMeasurableEquiv_coe, Diffeomorph.coe_toHomeomorph_symm] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with z
  have hz : (D.symm z).val = Phi z.val := by
    have h := congrArg Phi (hD (D.symm z))
    simpa only [D.apply_symm_apply, Phi.apply_symm_apply] using h.symm
  change (Real.sqrt (normGradSqFun gN r z.val))⁻¹ * mvfderiv I r z.val (XN z.val) = _
  rw [normGradSq_pullback_metric g Phi rho rho.contMDiff,
    derivative_pullback_section Phi X rho rho.contMDiff]
  change _ = g.inner (D.symm z).val (X (D.symm z).val)
    (normalValue g rho (D.symm z).val)
  rw [hz]
  simp only [normalValue, map_smul, smul_eq_mul]
  rw [g.symm, inner_gradientFun]

omit [SigmaCompactSpace M] in
/-- The acceleration terms cancel when two defining functions are constant on one
curve and their first derivatives have the stated ratio at its base point. -/
private theorem hessian_curve_ratio (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A c d : ℝ) (gamma : ℝ → M)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 gamma 0)
    (hf : ∀ t, f (gamma t) = c) (hh : ∀ t, h (gamma t) = d)
    (hdf : mvfderiv 𝓘(ℝ, E) f (gamma 0) = A • mvfderiv 𝓘(ℝ, E) h (gamma 0)) :
    let Y := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
    hessFun g f (gamma 0) Y Y = A * hessFun g h (gamma 0) Y Y := by
  let I := 𝓘(ℝ, E)
  let base := LeviCivita g
  have hf2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (gamma 0) :=
    f.contMDiff.contMDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
  have hh2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h (gamma 0) :=
    h.contMDiff.contMDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
  have hsf : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% (f : M → ℝ)) (gamma 0) :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (gamma 0)).mpr hf2
  have hsh : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% (h : M → ℝ)) (gamma 0) :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (gamma 0)).mpr hh2
  have Hf := (CovariantDerivative.trivial I M ℝ).derivAlongWithin_derivAlongWithin_section
    inferInstance base (J := Set.univ) Filter.univ_mem hg hsf
  have Hh := (CovariantDerivative.trivial I M ℝ).derivAlongWithin_derivAlongWithin_section
    inferInstance base (J := Set.univ) Filter.univ_mem hg hsh
  dsimp only at Hf Hh ⊢
  simp only [CovariantDerivative.derivAlongWithin_trivial, derivWithin_univ,
    mfderivWithin_univ, CovariantDerivative.trivial_apply] at Hf Hh
  rw [CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf2] at Hf
  rw [CovariantDerivative.hessian_trivial_eq_cotangentCov _ hh2] at Hh
  have ef : (fun t => f (gamma t)) = fun _ => c := funext hf
  have eh : (fun t => h (gamma t)) = fun _ => d := funext hh
  rw [ef] at Hf
  rw [eh] at Hh
  simp only [deriv_const] at Hf Hh
  rw [hdf] at Hf
  simp only [smul_apply, smul_eq_mul] at Hf
  rw [hessFun_eq_abstract g f.contMDiff, hessFun_eq_abstract g h.contMDiff]
  change 0 = abstractHessian g f (gamma 0) _ _ + A * _ at Hf
  change 0 = abstractHessian g h (gamma 0) _ _ + _ at Hh
  linear_combination A * Hh - Hf

omit [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℂ E] in
private theorem dirichlet_derivative_tangent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hv : ∀ x, rho x = a → v x = 0) (y : Level rho a)
    (Y : TangentSpace 𝓘(ℝ, E) y.val) (hY : mvfderiv 𝓘(ℝ, E) rho y.val Y = 0) :
    mvfderiv 𝓘(ℝ, E) v y.val Y = 0 := by
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := B.charts
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := B.smooth
  have hmem : Y ∈ Set.range (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) 𝓘(ℝ, E)
      (fun z : Level rho a => z.val) y) := by
    rw [B.tangent_range]
    exact hY
  obtain ⟨Z, rfl⟩ := hmem
  have hc := mvfderiv_comp_apply y (v.contMDiff.mdifferentiable (by simp) _)
    (B.inclusion_smooth.mdifferentiable (by simp) _) Z
  have he : (v : M → ℝ) ∘ (fun z : Level rho a => z.val) = fun _ => 0 :=
    funext fun z => hv z.val z.property
  rw [he, mvfderiv_const, zero_apply] at hc
  exact hc.symm

omit [SigmaCompactSpace M] [T2Space M] in
private theorem dirichlet_derivative_ratio (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hreg : RegularLevel (E := E) rho a) (hv : ∀ x, rho x = a → v x = 0)
    (y : Level rho a) :
    mvfderiv 𝓘(ℝ, E) v y.val =
      (mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) /
        Real.sqrt (normGradSqFun g rho y.val)) • mvfderiv 𝓘(ℝ, E) rho y.val := by
  have hp := normGradSq_pos_of_regular g rho a hreg y.val y.property
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hn := normalValue_derivative g rho y.val hp
  ext Y
  let Z := Y - (mvfderiv 𝓘(ℝ, E) rho y.val Y /
    Real.sqrt (normGradSqFun g rho y.val)) • normalValue g rho y.val
  have hZ : mvfderiv 𝓘(ℝ, E) rho y.val Z = 0 := by
    simp only [Z, map_sub, map_smul, smul_eq_mul, hn, div_mul_cancel₀ _ hs, sub_self]
  have hvZ := dirichlet_derivative_tangent g rho v a B hv y Z hZ
  simp only [Z, map_sub, map_smul, smul_eq_mul] at hvZ
  change mvfderiv 𝓘(ℝ, E) v y.val Y =
    (mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) /
      Real.sqrt (normGradSqFun g rho y.val)) * mvfderiv 𝓘(ℝ, E) rho y.val Y
  calc
    _ = (mvfderiv 𝓘(ℝ, E) rho y.val Y / Real.sqrt (normGradSqFun g rho y.val)) *
        mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) := sub_eq_zero.mp hvZ
    _ = _ := by ring

omit [SigmaCompactSpace M] in
/-- Tangential second derivatives of genuine Dirichlet data are determined by the
original defining function and the true outward normal derivative. -/
private theorem dirichlet_hessian_tangent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hreg : RegularLevel (E := E) rho a) (hv : ∀ x, rho x = a → v x = 0)
    (y : Level rho a) (Y : TangentSpace 𝓘(ℝ, E) y.val)
    (hY : mvfderiv 𝓘(ℝ, E) rho y.val Y = 0) :
    hessFun g v y.val Y Y =
      (mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) /
        Real.sqrt (normGradSqFun g rho y.val)) * hessFun g rho y.val Y Y := by
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := B.charts
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := B.smooth
  let IB := 𝓘(ℝ, BoundaryModel (E := E))
  let inc : Level rho a → M := fun z => z.val
  have hmem : Y ∈ Set.range (mfderiv IB 𝓘(ℝ, E) inc y) := by
    rw [B.tangent_range]
    exact hY
  obtain ⟨Z, rfl⟩ := hmem
  obtain ⟨eps, heps, gamma, hg, _, hlaunch⟩ :=
    exists_contMDiff_curve_with_velocity (I := IB) (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint Z (U := Set.univ) Filter.univ_mem
  have hg0 : gamma 0 = y := congrArg TotalSpace.proj hlaunch
  have hvel : (mfderiv 𝓘(ℝ, ℝ) IB gamma 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) : BoundaryModel (E := E)) = Z :=
    congrArg (fun z : TangentBundle IB (Level rho a) => (z.2 : BoundaryModel (E := E)))
      hlaunch
  have hI : Icc (-eps) eps ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_neg_of_pos heps) heps
  have hga : ContMDiffAt 𝓘(ℝ, ℝ) IB 2 gamma 0 :=
    (hg.contMDiffAt hI).of_le (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
  let G : ℝ → M := inc ∘ gamma
  have hG : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 G 0 :=
    (B.inclusion_smooth.contMDiffAt.of_le
      (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)).comp 0 hga
  have hG0 : G 0 = y.val := congrArg Subtype.val hg0
  let A := mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) /
    Real.sqrt (normGradSqFun g rho y.val)
  have hd : mvfderiv 𝓘(ℝ, E) v (G 0) = A • mvfderiv 𝓘(ℝ, E) rho (G 0) := by
    rw [hG0]
    exact dirichlet_derivative_ratio g rho v a B hreg hv y
  have H := hessian_curve_ratio g v rho A 0 a G hG
    (fun t => hv (G t) (gamma t).property) (fun t => (gamma t).property) hd
  have hV : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) G 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) : E) =
      mfderiv IB 𝓘(ℝ, E) inc y Z := by
    rw [mfderiv_comp 0 (B.inclusion_smooth.mdifferentiable (by simp) _)
      (hga.mdifferentiableAt (by norm_num))]
    exact (congrArg (fun W : BoundaryModel (E := E) =>
      (mfderiv IB 𝓘(ℝ, E) inc (gamma 0) W : E)) hvel).trans
        (congrArg (fun z : Level rho a =>
          (mfderiv IB 𝓘(ℝ, E) inc z (Z : BoundaryModel (E := E)) : E)) hg0)
  dsimp only at H
  rw [hV, hG0] at H
  exact H

omit [T2Space M] [SigmaCompactSpace M] in
/-- Removing one physical unit direction removes exactly its diagonal contraction. -/
private theorem sum_project_normal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ)
    (nu : TangentSpace 𝓘(ℝ, E) x) (hnu : g.inner x nu nu = 1) :
    (∑ i, B (smoothOrthoFrameBasis g x i -
        g.inner x (smoothOrthoFrameBasis g x i) nu • nu)
      (smoothOrthoFrameBasis g x i - g.inner x (smoothOrthoFrameBasis g x i) nu • nu)) =
      (∑ i, B (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i)) - B nu nu := by
  classical
  let e := smoothOrthoFrameBasis g x
  let c := fun i => e.repr nu i
  have he := frame_orthonormal g x
  have hrepr : (∑ i, c i • e i) = nu := e.sum_repr nu
  have h1 : (∑ i, c i * B (e i) nu) = B nu nu := by
    calc
      _ = B.flip nu (∑ i, c i • e i) := by
        simp only [map_sum, map_smul, smul_eq_mul, LinearMap.flip_apply]
      _ = _ := by rw [hrepr]; rfl
  have h2 : (∑ i, c i * B nu (e i)) = B nu nu := by
    calc
      _ = B nu (∑ i, c i • e i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by rw [hrepr]
  have hc : (∑ i, c i ^ 2) = 1 := by
    have h := congrArg (fun Z => g.inner x nu Z) hrepr
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simp_rw [g.symm x nu, ← ortho_repr g x e he nu] at h
    simpa only [pow_two] using h.trans hnu
  have hp (i : Fin (Module.finrank ℝ E)) :
      B (e i - c i • nu) (e i - c i • nu) =
        B (e i) (e i) - c i * B (e i) nu - c i * B nu (e i) + c i ^ 2 * B nu nu := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  change (∑ i, B (e i - g.inner x (e i) nu • nu)
    (e i - g.inner x (e i) nu • nu)) = (∑ i, B (e i) (e i)) - B nu nu
  simp_rw [← ortho_repr g x e he nu, ← show ∀ i, c i = e.repr nu i from fun _ => rfl]
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    h1, h2, ← Finset.sum_mul, hc]
  ring

omit [SigmaCompactSpace M] [T2Space M] in
private theorem dirichlet_gradient_normal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hreg : RegularLevel (E := E) rho a) (hv : ∀ x, rho x = a → v x = 0)
    (y : Level rho a) :
    gradientFun g v y.val =
      mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) • normalValue g rho y.val := by
  apply (metricFlatMap g y.val).injective
  ext Y
  change g.inner y.val (gradientFun g v y.val) Y =
    g.inner y.val (mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) •
      normalValue g rho y.val) Y
  have hn : g.inner y.val (normalValue g rho y.val) Y =
      (Real.sqrt (normGradSqFun g rho y.val))⁻¹ * mvfderiv 𝓘(ℝ, E) rho y.val Y := by
    rw [normalValue, map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
  rw [map_smul, smul_apply, smul_eq_mul, inner_gradientFun, hn]
  have h := congrArg (fun d => d Y) (dirichlet_derivative_ratio g rho v a B hreg hv y)
  simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc] using h

omit [SigmaCompactSpace M] [T2Space M] in
private theorem canonicalJ_normal_tangent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (rho : M → ℝ) (x : M) (hp : 0 < normGradSqFun g rho x) :
    mvfderiv 𝓘(ℝ, E) rho x
      (ComplexManifold.canonicalRealTangentJ x (normalValue g rho x)) = 0 := by
  let nu := normalValue g rho x
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  have h := ComplexDifferential.CanonicalKahler.inner_canonicalJ g hg x nu nu
  rw [g.symm] at h
  have hz : g.inner x nu (J nu) = 0 := by linarith
  change g.inner x (normalValue g rho x) (J nu) = 0 at hz
  simp only [normalValue, map_smul, smul_apply, smul_eq_mul, inner_gradientFun] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')

omit [SigmaCompactSpace M] in
private theorem dirichlet_trace_gap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hreg : RegularLevel (E := E) rho a) (hv : ∀ x, rho x = a → v x = 0)
    (y : Level rho a) :
    ΔG g v y.val / 2 - hermitianHessian g v y.val
      (normalValue g rho y.val) (normalValue g rho y.val) =
    (mvfderiv 𝓘(ℝ, E) v y.val (normalValue g rho y.val) /
      Real.sqrt (normGradSqFun g rho y.val)) *
      (ΔG g rho y.val / 2 - hermitianHessian g rho y.val
        (normalValue g rho y.val) (normalValue g rho y.val)) := by
  classical
  let x := y.val
  let nu := normalValue g rho x
  let e := smoothOrthoFrameBasis g x
  let A := mvfderiv 𝓘(ℝ, E) v x nu / Real.sqrt (normGradSqFun g rho x)
  let P := fun i => e i - g.inner x (e i) nu • nu
  have hp := normGradSq_pos_of_regular g rho a hreg x y.property
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hn := normalValue_unit g rho x hp
  have hdn : mvfderiv 𝓘(ℝ, E) rho x nu = Real.sqrt (normGradSqFun g rho x) :=
    normalValue_derivative g rho x hp
  have hcoef (Y : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x Y nu = mvfderiv 𝓘(ℝ, E) rho x Y / Real.sqrt (normGradSqFun g rho x) := by
    rw [g.symm]
    simp only [nu, normalValue, map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
    ring
  have hP (i : Fin (Module.finrank ℝ E)) : mvfderiv 𝓘(ℝ, E) rho x (P i) = 0 := by
    simp only [P, map_sub, map_smul, smul_eq_mul, hcoef, hdn,
      div_mul_cancel₀ _ hs, sub_self]
  have htv := sum_project_normal g x (hessFun g v x) nu hn
  have htr := sum_project_normal g x (hessFun g rho x) nu hn
  have hlv : (∑ i, hessFun g v x (e i) (e i)) = ΔG g v x :=
    (laplacian_eq_sum_hessFun g v v.contMDiff x e (frame_orthonormal g x)).symm.trans
      (laplacian_levi_eq g v.contMDiff x)
  have hlr : (∑ i, hessFun g rho x (e i) (e i)) = ΔG g rho x :=
    (laplacian_eq_sum_hessFun g rho rho.contMDiff x e (frame_orthonormal g x)).symm.trans
      (laplacian_levi_eq g rho.contMDiff x)
  have hsum : (∑ i, hessFun g v x (P i) (P i)) =
      A * ∑ i, hessFun g rho x (P i) (P i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      dirichlet_hessian_tangent g rho v a B hreg hv y (P i) (hP i)
  change (∑ i, hessFun g v x (P i) (P i)) = _ at htv
  change (∑ i, hessFun g rho x (P i) (P i)) = _ at htr
  rw [htv, htr, hlv, hlr] at hsum
  have hJ := dirichlet_hessian_tangent g rho v a B hreg hv y
    (ComplexManifold.canonicalRealTangentJ x nu) (canonicalJ_normal_tangent g hg rho x hp)
  simp only [hermitianHessian_apply]
  change ΔG g v x / 2 - (hessFun g v x nu nu +
    hessFun g v x (ComplexManifold.canonicalRealTangentJ x nu)
      (ComplexManifold.canonicalRealTangentJ x nu)) / 2 = _
  linear_combination hsum / 2 - hJ / 2

omit [SigmaCompactSpace M] in
/-- Exact outward flux for original Dirichlet data, with the physical normal and
all real/complex factors unchanged. -/
theorem flux_boundaryDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g)
    (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (B : BoundaryData g rho a)
    (hreg : RegularLevel (E := E) rho a) (hv : ∀ x, rho x = a → v x = 0)
    (y : Level rho a) :
    g.inner y.val (fluxValue g v y.val) (normalValue g rho y.val) =
      boundaryDensity g rho v y.val := by
  let x := y.val
  let nu := normalValue g rho x
  let q := mvfderiv 𝓘(ℝ, E) v x nu
  have hgrad := dirichlet_gradient_normal g rho v a B hreg hv y
  calc
    _ = q * (ΔG g v x / 2 - hermitianHessian g v x nu nu) := by
      rw [g.symm, fluxValue, map_sub, map_smul, smul_eq_mul,
        g.symm x nu (gradientFun g v x), inner_gradientFun,
        g.symm x nu (raised g (hermitianHessian g v) x (gradientFun g v x)), inner_raised,
        hgrad, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ = q * (q / Real.sqrt (normGradSqFun g rho x) *
        (ΔG g rho x / 2 - hermitianHessian g rho x nu nu)) := by
      rw [dirichlet_trace_gap g hg rho v a B hreg hv y]
    _ = _ := by unfold boundaryDensity; dsimp [q, nu, x]; ring

omit [SigmaCompactSpace M] in
/-- Smoothness of the genuine bulk density follows from its physical flux divergence. -/
private theorem bulkGap_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (bulkGap g v) := by
  let X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨fluxValue g v, fluxValue_smooth g hg v⟩
  have he : bulkGap g v = divergence (LeviCivita g) X := by
    funext x
    exact (divergence_flux g hg v x).symm.trans (divergence_levi_eq g X x).symm
  rw [he]
  exact divergence_contMDiff (LeviCivita g) inferInstance X

omit [SigmaCompactSpace M] in
private theorem tensorSq_hermitianHessian_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (tensorSq g (hermitianHessian g v)) := by
  have he : tensorSq g (hermitianHessian g v) =
      fun x => (ΔG g v x) ^ 2 / 2 - bulkGap g v x := by
    funext x
    unfold bulkGap
    ring
  rw [he]
  exact (((Δ_g_contMDiff g v).pow 2).div_const 2).sub (bulkGap_smooth g hg v)

private theorem boundaryDensity_integrable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ)
    (B : BoundaryData g rho a) (hc : IsCompact (domain rho a))
    (hreg : RegularLevel (E := E) rho a) (hv : ∀ x, rho x = a → v x = 0) :
    Integrable (fun y : Level rho a => boundaryDensity g rho v y.val)
      (surfaceMeasure g B) := by
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := B.charts
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := B.smooth
  have hlevel : IsCompact {x : M | rho x = a} :=
    hc.of_isClosed_subset (isClosed_eq rho.contMDiff.continuous continuous_const)
      (fun _ hx => le_of_eq hx)
  let : CompactSpace (Level rho a) := isCompact_iff_compactSpace.mp hlevel
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      𝓘(ℝ, BoundaryModel (E := E)) (Level rho a) B.metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts B.metric
  let X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨fluxValue g v, fluxValue_smooth g hg v⟩
  have he : (fun y : Level rho a => boundaryDensity g rho v y.val) =
      fun y => (Real.sqrt (normGradSqFun g rho y.val))⁻¹ *
        tangentSectionAction X rho y.val := by
    funext y
    rw [← flux_boundaryDensity g hg.1 rho v a B hreg hv y]
    simp only [normalValue, map_smul, smul_eq_mul]
    rw [g.symm, inner_gradientFun]
    rfl
  rw [he]
  change Integrable _ (riemannianVolumeMeasure
    𝓘(ℝ, BoundaryModel (E := E)) (Level rho a) B.metric)
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply Continuous.mul
  · apply Continuous.inv₀
    · exact Real.continuous_sqrt.comp
        ((normGradSqFun_continuous g rho.contMDiff).comp continuous_subtype_val)
    · intro y
      exact (Real.sqrt_pos.mpr (normGradSq_pos_of_regular g rho a hreg y.val y.property)).ne'
  · exact (tangentSectionAction_contMDiff X rho.contMDiff).continuous.comp continuous_subtype_val

/-- The full original-subtype boundary theorem: the induced geometry is produced
before the datum, followed by all integrability and physical Stokes identities. -/
theorem boundaryContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    BoundaryContract g := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  intro rho a hc hreg hpos
  let B := boundaryData g rho a hreg hpos
  refine ⟨B, ?_, ?_⟩
  · intro y
    have hp := normGradSq_pos_of_regular g rho a hreg y.val y.property
    exact ⟨hp, normalValue_unit g rho y.val hp, normalValue_derivative g rho y.val hp⟩
  · intro v hv
    refine ⟨(tensorSq_hermitianHessian_smooth g hg v).continuous.continuousOn
        |>.integrableOn_compact hc,
      ((Δ_g_contMDiff g v).continuous.pow 2).continuousOn.integrableOn_compact hc,
      (bulkGap_smooth g hg v).continuous.continuousOn.integrableOn_compact hc,
      boundaryDensity_integrable g hg rho v a B hc hreg hv,
      flux_boundaryDensity g hg.1 rho v a B hreg hv, ?_⟩
    have hs := integral_divergence_boundary g rho a B hc hreg hpos
      ⟨fluxValue g v, fluxValue_smooth g hg v⟩
    calc
      _ = ∫ x in domain rho a,
          divergenceG g ⟨fluxValue g v, fluxValue_smooth g hg v⟩ x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
        apply setIntegral_congr_fun hc.measurableSet
        intro x _
        exact (divergence_flux g hg v x).symm
      _ = _ := hs
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with y
        exact flux_boundaryDensity g hg.1 rho v a B hreg hv y

omit [T2Space M] [SigmaCompactSpace M] in
private theorem complex_tangent_trace_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g) (x : M)
    (B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ)
    (hB : ∀ Y Z, B (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) = B Y Z)
    (nu : TangentSpace 𝓘(ℝ, E) x) (hnu : g.inner x nu nu = 1)
    (hpos : ∀ Y, g.inner x Y nu = 0 →
      g.inner x Y (ComplexManifold.canonicalRealTangentJ x nu) = 0 → 0 ≤ B Y Y) :
    0 ≤ (∑ i, B (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i)) -
      2 * B nu nu := by
  classical
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  let e := smoothOrthoFrameBasis g x
  have hJ : g.inner x (J nu) (J nu) = 1 := (hg x nu nu).trans hnu
  have horth : g.inner x nu (J nu) = 0 := by
    have h := ComplexDifferential.CanonicalKahler.inner_canonicalJ g hg x nu nu
    rw [g.symm] at h
    linarith
  let P : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    LinearMap.id - (g.inner x nu).toLinearMap.smulRight nu
  have hP (Y : TangentSpace 𝓘(ℝ, E) x) : P Y = Y - g.inner x Y nu • nu := by
    change Y - g.inner x nu Y • nu = _
    rw [g.symm]
  have hPJ : P (J nu) = J nu := by rw [hP, g.symm, horth]; simp
  have hPnu (Y : TangentSpace 𝓘(ℝ, E) x) : g.inner x (P Y) nu = 0 := by
    rw [g.symm, hP, map_sub, map_smul, smul_eq_mul, hnu, g.symm x nu Y]
    ring
  have hPj (Y : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x (P Y) (J nu) = g.inner x Y (J nu) := by
    rw [g.symm, hP, map_sub, map_smul, smul_eq_mul, g.symm x (J nu) nu, horth]
    rw [mul_zero, sub_zero, g.symm]
  let C := B.compl₁₂ P P
  let W := fun i => P (e i - g.inner x (e i) (J nu) • J nu)
  have hc : (∑ i, C (e i) (e i)) = (∑ i, B (e i) (e i)) - B nu nu := by
    simpa only [C, LinearMap.compl₁₂_apply, hP] using sum_project_normal g x B nu hnu
  have hs := sum_project_normal g x C (J nu) hJ
  change (∑ i, B (W i) (W i)) = (∑ i, C (e i) (e i)) - B (P (J nu)) (P (J nu)) at hs
  rw [hc, hPJ, hB] at hs
  have hnonneg : 0 ≤ ∑ i, B (W i) (W i) := by
    apply Finset.sum_nonneg
    intro i _
    apply hpos
    · exact hPnu _
    · change g.inner x (P _) (J nu) = 0
      rw [hPj, g.symm, map_sub, map_smul, smul_eq_mul, hJ, g.symm]
      ring
  rw [hs] at hnonneg
  linarith

omit [SigmaCompactSpace M] in
/-- Levi nonnegativity controls precisely the complex-tangential boundary trace. -/
theorem boundaryDensity_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ)
    (hreg : RegularLevel (E := E) rho a) (hlevi : LeviNonnegative g rho a)
    (x : M) (hx : rho x = a) : 0 ≤ boundaryDensity g rho v x := by
  let nu := normalValue g rho x
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  have hp := normGradSq_pos_of_regular g rho a hreg x hx
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hcoef (Y : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) rho x Y = Real.sqrt (normGradSqFun g rho x) * g.inner x Y nu := by
    rw [g.symm]
    simp only [nu, normalValue, map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
    field_simp
  have hpos : ∀ Y : TangentSpace 𝓘(ℝ, E) x,
      g.inner x Y nu = 0 → g.inner x Y (J nu) = 0 →
      0 ≤ hermitianHessian g rho x Y Y := by
    intro Y h1 h2
    apply hlevi x hx Y
    · rw [hcoef, h1, mul_zero]
    · rw [hcoef, ComplexDifferential.CanonicalKahler.inner_canonicalJ g hg.1, h2,
        neg_zero, mul_zero]
  have ht := complex_tangent_trace_nonneg g hg.1 x (hermitianHessian g rho x)
    (hermitianHessian_canonicalJ g rho x) nu (normalValue_unit g rho x hp) hpos
  have htrace : (∑ i, hermitianHessian g rho x
      (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i)) = ΔG g rho x := by
    rw [← trace_hermitianHessian g hg rho x, ortho_trace g x
      (smoothOrthoFrameBasis g x) (frame_orthonormal g x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm, inner_raised]
  rw [htrace] at ht
  unfold boundaryDensity
  apply mul_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  linarith

omit [T2Space M] [SigmaCompactSpace M] in
private theorem rank_one_invariant_tensor_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ComplexDifferential.CanonicalKahler.Hermitian g) (hrank : Module.finrank ℂ E = 1)
    (B : BilinearField (E := E) (M := M)) (x : M)
    (hB : ∀ Y Z, B x Y Z = B x Z Y)
    (hJ : ∀ Y Z, B x (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) = B x Y Z) :
    tensorSq g B x =
      (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (raised g B x)) ^ 2 / 2 := by
  classical
  have hdim : Module.finrank ℝ E = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hrank]
  let j : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let nu := smoothOrthoFrameBasis g x j
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  have hn : g.inner x nu nu = 1 := by simpa only [ite_true] using frame_orthonormal g x j j
  have hJn : g.inner x (J nu) (J nu) = 1 := (hg x nu nu).trans hn
  have ho : g.inner x nu (J nu) = 0 := by
    have h := ComplexDifferential.CanonicalKahler.inner_canonicalJ g hg x nu nu
    rw [g.symm] at h
    linarith
  let f : Fin 2 → TangentSpace 𝓘(ℝ, E) x := ![nu, J nu]
  have hf (i k : Fin 2) : g.inner x (f i) (f k) = if i = k then (1 : ℝ) else 0 := by
    fin_cases i <;> fin_cases k <;> simp [f, hn, hJn, ho, g.symm x (J nu) nu]
  have hind : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (fun Y => g.inner x (f i) Y) hc
    simpa only [map_sum, map_smul, smul_eq_mul, hf, map_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  let b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    basisOfLinearIndependentOfCardEqFinrank hind (by
      change 2 = Module.finrank ℝ E
      exact hdim.symm)
  have hb : (b : Fin 2 → TangentSpace 𝓘(ℝ, E) x) = f :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbon (i k : Fin 2) : g.inner x (b i) (b k) = if i = k then (1 : ℝ) else 0 := by
    rw [hb]
    exact hf i k
  have hcross : B x nu (J nu) = 0 := by
    have h := hJ nu (J nu)
    rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg, hB (J nu) nu] at h
    linarith
  have hdiag : B x (J nu) (J nu) = B x nu nu := hJ nu nu
  have hcoeff (i k : Fin 2) : B x (b i) (b k) =
      if i = k then B x nu nu else 0 := by
    rw [hb]
    fin_cases i <;> fin_cases k <;>
      simp [f, hcross, hB (J nu) nu, hdiag]
  have htrace : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (raised g B x) =
      2 * B x nu nu := by
    rw [ortho_trace g x b hbon]
    calc
      _ = ∑ i, B x (b i) (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [g.symm, inner_raised]
      _ = _ := by simp only [hcoeff, ite_true, Fin.sum_univ_two]; ring
  rw [tensorSq, tensorPair_basis g B B x b hbon, htrace]
  simp only [hcoeff, Fin.sum_univ_two]
  norm_num
  ring

omit [SigmaCompactSpace M] in
/-- In complex rank one every Hermitian Hessian is its scalar trace part. -/
theorem rank_one_hessian_norm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (hrank : Module.finrank ℂ E = 1) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    tensorSq g (hermitianHessian g v) x = (ΔG g v x) ^ 2 / 2 := by
  rw [rank_one_invariant_tensor_sq g hg.1 hrank _ x (hermitianHessian_symm g v x)
    (hermitianHessian_canonicalJ g v x), trace_hermitianHessian g hg v x]

/-- The sharp physical Dirichlet estimate and both dimensional edges. -/
theorem dirichletContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    DirichletContract g := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨?_, fun hr v x => rank_one_hessian_norm g hg hr v x, ?_⟩
  · intro rho v a hc hreg hlevi hv
    have hS := (tensorSq_hermitianHessian_smooth g hg v).continuous.continuousOn
      |>.integrableOn_compact (μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g) hc
    have hD := ((Δ_g_contMDiff g v).continuous.pow 2).continuousOn
      |>.integrableOn_compact (μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g) hc
    change IntegrableOn (fun x => (ΔG g v x) ^ 2) (domain rho a)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) at hD
    refine ⟨hS, hD, fun x hx => boundaryDensity_nonneg g hg rho v a hreg hlevi x hx, ?_⟩
    by_cases hpos : 0 < Module.finrank ℝ E
    · obtain ⟨B, _, hB⟩ := boundaryContract g hg rho a hc hreg hpos
      obtain ⟨_, _, _, _, _, hstokes⟩ := hB v hv
      have hn : 0 ≤ ∫ y : Level rho a, boundaryDensity g rho v y.val
          ∂surfaceMeasure g B := integral_nonneg fun y =>
        boundaryDensity_nonneg g hg rho v a hreg hlevi y.val y.property
      rw [← hstokes] at hn
      have hi : (∫ x in domain rho a, bulkGap g v x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
          (∫ x in domain rho a, (ΔG g v x) ^ 2
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) / 2 -
          ∫ x in domain rho a, tensorSq g (hermitianHessian g v) x
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
        unfold bulkGap
        rw [integral_sub (hD.div_const 2) hS, integral_div]
      rw [hi] at hn
      linarith
    · have hz : Module.finrank ℂ E = 0 := by
        have hr : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hpos
        rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex] at hr
        omega
      have hd (x : M) : ΔG g v x = 0 := (zero_rank_hessian_laplacian g hz v x).2
      have hs (x : M) : tensorSq g (hermitianHessian g v) x = 0 := by
        have hh := (zero_rank_hessian_laplacian g hz v x).1
        simp only [tensorSq, tensorPair, hh, LinearMap.zero_apply, mul_zero,
          Finset.sum_const_zero]
      simp only [hs, hd, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero,
        mul_zero, le_refl]
  · intro hz
    exact ⟨fun v x => ⟨(zero_rank_hessian_laplacian g hz v x).1,
      (zero_rank_hessian_laplacian g hz v x).2, zero_rank_ricci g hz x⟩,
      fun rho a hreg => zero_rank_regular_level_empty hz rho a hreg⟩

omit [SigmaCompactSpace M] in
private theorem raised_ricci (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    raised g (ricciBilinear g) x = (ricciSharp g x).toLinearMap := by
  ext Y
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro Z
  rw [inner_raised]
  exact (inner_ricciSharp g x Y Z).symm

omit [SigmaCompactSpace M] in
/-- The squared physical Ricci norm is smooth in the original tangent topology. -/
theorem tensorSq_ricci_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (tensorSq g (ricciBilinear g)) := by
  have hR := ricciSharp_contMDiff g
  have h := contMDiff_linearMap_trace (fun x => (ricciSharp g x).comp (ricciSharp g x))
    (hR.clm_bundle_comp hR)
  convert h using 1
  funext x
  rw [tensorSq, tensorPair_eq_trace g (ricciBilinear g) (ricciBilinear g) x
    (by intro Y Z; exact ricciTensor_symm g x Y Z),
    raised_ricci]
  rfl

omit [SigmaCompactSpace M] in
/-- The physical Ricci--Hermitian-Hessian contraction is genuinely smooth. -/
theorem ricci_pair_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (tensorPair g (ricciBilinear g) (hessFun g v)) := by
  let A (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    (raised g (hermitianHessian g v) x).toContinuousLinearMap
  have hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E) x (A x)) := by
    apply contMDiff_continuousLinearMap_section_of_apply
    intro Y
    exact raised_hermitian_smooth g hg v Y
  have h := contMDiff_linearMap_trace (fun x => (ricciSharp g x).comp (A x))
    ((ricciSharp_contMDiff g).clm_bundle_comp hA)
  convert h using 1
  funext x
  rw [ricci_pair_hermitianHessian g hg,
    tensorPair_eq_trace g (ricciBilinear g) (hermitianHessian g v) x
    (by intro Y Z; exact ricciTensor_symm g x Y Z), raised_ricci]
  rfl

private theorem integral_sqrt_mul_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {R S : α → ℝ} (hR : Integrable R μ) (hS : Integrable S μ)
    (hmR : AEStronglyMeasurable (fun x => Real.sqrt (R x)) μ)
    (hmS : AEStronglyMeasurable (fun x => Real.sqrt (S x)) μ)
    (hnR : ∀ x, 0 ≤ R x) (hnS : ∀ x, 0 ≤ S x) :
    Integrable (fun x => Real.sqrt (R x) * Real.sqrt (S x)) μ ∧
      (∫ x, Real.sqrt (R x) * Real.sqrt (S x) ∂μ) ≤
        Real.sqrt (∫ x, R x ∂μ) * Real.sqrt (∫ x, S x ∂μ) := by
  have hpR : MemLp (fun x => Real.sqrt (R x)) 2 μ :=
    (memLp_two_iff_integrable_sq hmR).mpr (by simpa only [Real.sq_sqrt (hnR _)] using hR)
  have hpS : MemLp (fun x => Real.sqrt (S x)) 2 μ :=
    (memLp_two_iff_integrable_sq hmS).mpr (by simpa only [Real.sq_sqrt (hnS _)] using hS)
  refine ⟨hpR.integrable_mul hpS, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (R x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (S x))
    (show MemLp (fun x => Real.sqrt (R x)) (ENNReal.ofReal 2) μ by simpa using hpR)
    (show MemLp (fun x => Real.sqrt (S x)) (ENNReal.ofReal 2) μ by simpa using hpS)
  simpa only [Real.rpow_two, Real.sq_sqrt (hnR _), Real.sq_sqrt (hnS _),
    ← Real.sqrt_eq_rpow] using h

/-- The actual weighted Ricci pairing, with the sharp Dirichlet coefficient. -/
theorem ricciContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    RicciContract g := by
  refine ⟨fun _ _ _ => rfl, fun v x => ricci_pair_hermitianHessian g hg v x, ?_⟩
  intro rho v a hc hreg hlevi hv psi C hm hC hb
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let R := tensorSq g (ricciBilinear g)
  let S := tensorSq g (hermitianHessian g v)
  let Q := tensorPair g (ricciBilinear g) (hessFun g v)
  have hRc : Continuous R := (tensorSq_ricci_smooth g).continuous
  have hSc : Continuous S := (tensorSq_hermitianHessian_smooth g hg v).continuous
  have hQc : Continuous Q := (ricci_pair_smooth g hg v).continuous
  have hR : IntegrableOn R (domain rho a) μ := hRc.continuousOn.integrableOn_compact hc
  obtain ⟨hS, hD, _, hest⟩ := (dirichletContract g hg).1 rho v a hc hreg hlevi hv
  have hnR (x : M) : 0 ≤ R x := tensorSq_nonneg g _ x
  have hnS (x : M) : 0 ≤ S x := tensorSq_nonneg g _ x
  obtain ⟨hprod, hcs⟩ := integral_sqrt_mul_bound hR hS
    hRc.sqrt.aestronglyMeasurable.restrict hSc.sqrt.aestronglyMeasurable.restrict hnR hnS
  have hq (x : M) : |Q x| ≤ Real.sqrt (R x) * Real.sqrt (S x) := by
    dsimp only [Q]
    rw [ricci_pair_hermitianHessian g hg]
    exact abs_tensorPair_le g _ _ x
  have hbound : ∀ᵐ x ∂μ.restrict (domain rho a),
      |psi x * Q x| ≤ C * (Real.sqrt (R x) * Real.sqrt (S x)) := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    rw [abs_mul]
    exact mul_le_mul (hb x hx) (hq x) (abs_nonneg _) hC
  have hint : Integrable (fun x => psi x * Q x) (μ.restrict (domain rho a)) :=
    (hprod.const_mul C).mono' (hm.aestronglyMeasurable.restrict.mul
      hQc.aestronglyMeasurable.restrict) (by simpa only [Real.norm_eq_abs] using hbound)
  refine ⟨hR, hD, hint, ?_⟩
  have hdn : 0 ≤ ∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have hsqrt := Real.sqrt_le_sqrt hest
  change Real.sqrt (∫ x in domain rho a, S x ∂μ) ≤ _ at hsqrt
  rw [show (1 / 2 : ℝ) * (∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ) =
      (∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ) / 2 by ring,
    Real.sqrt_div hdn] at hsqrt
  calc
    _ ≤ ∫ x in domain rho a, |psi x * Q x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x in domain rho a, C * (Real.sqrt (R x) * Real.sqrt (S x)) ∂μ :=
      integral_mono_ae hint.abs (hprod.const_mul C) hbound
    _ = C * ∫ x in domain rho a, Real.sqrt (R x) * Real.sqrt (S x) ∂μ :=
      integral_const_mul _ _
    _ ≤ C * (Real.sqrt (∫ x in domain rho a, R x ∂μ) *
        Real.sqrt (∫ x in domain rho a, S x ∂μ)) := mul_le_mul_of_nonneg_left hcs hC
    _ ≤ C / Real.sqrt 2 * Real.sqrt (∫ x in domain rho a, R x ∂μ) *
        Real.sqrt (∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ) := by
      have h := mul_le_mul_of_nonneg_left hsqrt
        (mul_nonneg hC (Real.sqrt_nonneg (∫ x in domain rho a, R x ∂μ)))
      convert h using 1 <;> ring

/-- All five original geometric contracts, on the unchanged native universes. -/
theorem geometricFamily : GeometricFamily.{uE, uM} := by
  intro E _ _ _ M _ _ _ _ _ g hg
  exact ⟨localContract g hg, boundaryContract g hg, boundaryUniqueness g,
    dirichletContract g hg, ricciContract g hg⟩

section EuclideanModels

/-- The original finite-dimensional complex Euclidean model is Kähler, including rank zero. -/
theorem euclidean_isKahler (n : ℕ) :
    IsKahler (euclideanMetric (E := EuclideanSpace ℂ (Fin n))) := by
  let E := EuclideanSpace ℂ (Fin n)
  let g := euclideanMetric (E := E)
  have hg : CanonicalKahler.Hermitian g := by
    change ∀ (x Y Z : E), g.inner x (ComplexManifold.canonicalRealTangentJ x Y)
      (ComplexManifold.canonicalRealTangentJ x Z) = g.inner x Y Z
    intro x Y Z
    erw [CanonicalKahler.canonicalJ_model, CanonicalKahler.canonicalJ_model,
      euclideanMetric_inner, euclideanMetric_inner]
    change inner ℝ (Complex.I • (Y : E)) (Complex.I • (Z : E)) = inner ℝ (Y : E) (Z : E)
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  refine ⟨hg, ?_⟩
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  change DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x v = 0
  rw [hv]
  have hd := CanonicalKahler.exteriorDerivative_model g hg x (show E from v 0)
    (show E from v 1) (show E from v 2)
  rw [hd]
  change (fderiv ℝ (fun _ : E => inner ℝ (Complex.I • (show E from v 1)) (v 2)) x) (v 0) +
    (fderiv ℝ (fun _ : E => inner ℝ (Complex.I • (show E from v 2)) (v 0)) x) (v 1) +
    (fderiv ℝ (fun _ : E => inner ℝ (Complex.I • (show E from v 0)) (v 1)) x) (v 2) = 0
  simp only [fderiv_const_apply]
  change (0 : ℝ) + 0 + 0 = 0
  norm_num

/-- One actual smooth quadratic family supplies all ball, disk and empty-domain models. -/
def quadraticAffine (n : ℕ) (a b : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n); ℝ⟯ :=
  (4 * b) • Geometry.gaussianPotential + ⟨fun _ => a, contMDiff_const⟩

/-- Literal scalar realization of the model datum. -/
theorem quadraticAffine_apply (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    quadraticAffine n a b x = b * ‖x‖ ^ 2 + a := by
  change 4 * b * (‖x‖ ^ 2 / 4) + a = _
  ring

/-- The actual covariant Hessian is computed from the pinned Gaussian producer. -/
theorem quadraticAffine_hessian (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n))
    (Y Z : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x) :
    hessFun (euclideanMetric (E := EuclideanSpace ℂ (Fin n))) (quadraticAffine n a b) x Y Z =
      2 * b * inner ℝ (Y : EuclideanSpace ℂ (Fin n)) (Z : EuclideanSpace ℂ (Fin n)) := by
  let f : C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n); ℝ⟯ :=
    (4 * b) • Geometry.gaussianPotential
  change hessFun _ (fun y => f y + a) x Y Z = _
  rw [Operator.hessFun_add_const]
  change hessFun _ ((4 * b) • (Geometry.gaussianPotential : EuclideanSpace ℂ (Fin n) → ℝ))
    x Y Z = _
  rw [hessFun_smul]
  change (4 * b) * hessFun _ Geometry.gaussianPotential x Y Z = _
  rw [Geometry.gaussianPotential_hessian, euclideanMetric_inner]
  ring

/-- Its J-averaged Hessian is the same genuine scalar metric tensor. -/
theorem quadraticAffine_hermitianHessian (n : ℕ) (a b : ℝ)
    (x : EuclideanSpace ℂ (Fin n))
    (Y Z : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x) :
    hermitianHessian (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
      (quadraticAffine n a b) x Y Z =
      2 * b * (euclideanMetric (E := EuclideanSpace ℂ (Fin n))).inner x Y Z := by
  rw [hermitianHessian_apply, quadraticAffine_hessian, quadraticAffine_hessian]
  rw [← euclideanMetric_inner x Y Z, ← euclideanMetric_inner x
    (ComplexManifold.canonicalRealTangentJ x Y) (ComplexManifold.canonicalRealTangentJ x Z),
    (euclidean_isKahler n).1]
  ring

/-- The actual physical model Laplacian, with real dimension twice complex dimension. -/
theorem quadraticAffine_laplacian (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    ΔG (euclideanMetric (E := EuclideanSpace ℂ (Fin n))) (quadraticAffine n a b) x =
      4 * b * n := by
  let g := euclideanMetric (E := EuclideanSpace ℂ (Fin n))
  have ht := laplacian_eq_sum_hessFun g (quadraticAffine n a b)
    (quadraticAffine n a b).contMDiff x (smoothOrthoFrameBasis g x) (frame_orthonormal g x)
  rw [laplacian_levi_eq g (quadraticAffine n a b).contMDiff x] at ht
  change ΔG g (quadraticAffine n a b) x = _ at ht
  change ΔG g (quadraticAffine n a b) x = _
  rw [ht]
  have he (i : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) :
      hessFun g (quadraticAffine n a b) x (smoothOrthoFrameBasis g x i)
        (smoothOrthoFrameBasis g x i) = 2 * b := by
    have h := quadraticAffine_hessian n a b x (smoothOrthoFrameBasis g x i)
      (smoothOrthoFrameBasis g x i)
    change hessFun g (quadraticAffine n a b) x _ _ =
      2 * b * g.inner x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i) at h
    simpa only [frame_orthonormal, ite_true, mul_one] using h
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]
  push_cast
  ring

/-- The model squared physical Hilbert--Schmidt norm is computed in the actual metric frame. -/
theorem quadraticAffine_tensorSq (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    tensorSq (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
      (hermitianHessian (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
        (quadraticAffine n a b)) x = 8 * b ^ 2 * n := by
  classical
  unfold tensorSq tensorPair
  simp only [quadraticAffine_hermitianHessian, frame_orthonormal, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]
  push_cast
  ring

/-- The gradient of the same quadratic datum in the original Euclidean model. -/
theorem quadraticAffine_mvfderiv (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n))
    (Y : EuclideanSpace ℂ (Fin n)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (quadraticAffine n a b) x Y =
      2 * b * inner ℝ x (Y : EuclideanSpace ℂ (Fin n)) := by
  let E := EuclideanSpace ℂ (Fin n)
  let f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := (4 * b) • Geometry.gaussianPotential
  change mvfderiv 𝓘(ℝ, E) ((f : E → ℝ) + fun _ => a) x Y = _
  rw [mvfderiv_add (f.contMDiff.mdifferentiable (by simp) x) mdifferentiableAt_const,
    mvfderiv_const, add_zero]
  change mvfderiv 𝓘(ℝ, E) (fun y : E => 4 * b * Geometry.gaussianPotential y) x Y = _
  rw [DifferentialGeometry.mvfderiv_const_mul 𝓘(ℝ, E) (4 * b)
    (Geometry.gaussianPotential.contMDiff.mdifferentiable (by simp) x)]
  have hi := inner_gradFun (euclideanMetric (E := E)) Geometry.gaussianPotential x Y
  change inner ℝ (show E from gradFun (euclideanMetric (E := E))
    Geometry.gaussianPotential x) (Y : E) = mvfderiv 𝓘(ℝ, E) Geometry.gaussianPotential x Y at hi
  rw [Geometry.gaussianPotential_gradFun, real_inner_smul_left] at hi
  change 4 * b * mvfderiv 𝓘(ℝ, E) Geometry.gaussianPotential x Y = _
  rw [← hi]
  ring

/-- The quadratic gradient is computed against the actual positive Euclidean metric. -/
theorem quadraticAffine_gradient (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (gradientFun (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
      (quadraticAffine n a b) x : EuclideanSpace ℂ (Fin n)) = (2 * b) • x := by
  change @Eq (EuclideanSpace ℂ (Fin n)) _ _
  apply ext_inner_right ℝ
  intro Y
  let E := EuclideanSpace ℂ (Fin n)
  let g := euclideanMetric (E := E)
  calc
    _ = g.inner x (gradientFun g (quadraticAffine n a b) x) Y :=
      (euclideanMetric_inner (E := E) x _ _).symm
    _ = mvfderiv 𝓘(ℝ, E) (quadraticAffine n a b) x Y := inner_gradientFun g _ x Y
    _ = 2 * b * inner ℝ x Y := quadraticAffine_mvfderiv n a b x Y
    _ = _ := (real_inner_smul_left x Y (2 * b)).symm

/-- The model gradient energy, including its value at the origin. -/
theorem quadraticAffine_normGradSq (n : ℕ) (a b : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    normGradSqFun (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
      (quadraticAffine n a b) x = 4 * b ^ 2 * ‖x‖ ^ 2 := by
  rw [normGradSqFun_def]
  change inner ℝ (show EuclideanSpace ℂ (Fin n) from gradientFun _ (quadraticAffine n a b) x)
    (show EuclideanSpace ℂ (Fin n) from gradientFun _ (quadraticAffine n a b) x) = _
  rw [quadraticAffine_gradient, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- The level zero sublevel of the same quadratic is the actual closed unit ball. -/
theorem quadraticAffine_ball_domain (n : ℕ) :
    domain (quadraticAffine n (-1) 1) 0 =
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  ext x
  simp only [domain, Set.mem_ofPred_eq, quadraticAffine_apply, one_mul,
    Metric.mem_closedBall, dist_zero_right]
  constructor <;> intro h
  · nlinarith [norm_nonneg x]
  · nlinarith [norm_nonneg x]

/-- Compactness and regularity of the actual complex unit-ball boundary. -/
theorem quadraticAffine_ball_geometry (n : ℕ) :
    IsCompact (domain (quadraticAffine n (-1) 1) 0) ∧
      RegularLevel (E := EuclideanSpace ℂ (Fin n)) (quadraticAffine n (-1) 1) 0 ∧
      LeviNonnegative (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
        (quadraticAffine n (-1) 1) 0 := by
  refine ⟨by rw [quadraticAffine_ball_domain]; exact isCompact_closedBall _ _, ?_, ?_⟩
  · intro x hx hz
    have h := congrArg (fun D => D x) hz
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (quadraticAffine n (-1) 1) x x = 0 at h
    rw [quadraticAffine_mvfderiv] at h
    simp only [quadraticAffine_apply, one_mul] at hx
    simp only [real_inner_self_eq_norm_sq] at h
    nlinarith
  · intro x _ Y _ _
    rw [quadraticAffine_hermitianHessian]
    exact mul_nonneg (by norm_num) (metric_inner_self_nonneg _ _ _)

/-- The physical volume of this nonempty ball is strictly positive, including rank zero. -/
theorem quadraticAffine_ball_volume_pos (n : ℕ) :
    0 < (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n)) (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))).real
      (domain (quadraticAffine n (-1) 1) 0) := by
  let g := euclideanMetric (E := EuclideanSpace ℂ (Fin n))
  let μ := riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  rw [quadraticAffine_ball_domain]
  have hp : 0 < μ (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    (Metric.measure_ball_pos μ (0 : EuclideanSpace ℂ (Fin n)) (by norm_num : (0 : ℝ) < 1)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hp.ne'
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).measure_ne_top

/-- Noncompact ambient C² with an actual compact, strictly pseudoconvex ball.
The exact positive bulk gap and outward density exclude a vacuous equality model. -/
def PositiveGapBall : Prop :=
  let E := EuclideanSpace ℂ (Fin 2)
  letI : IsManifold 𝓘(ℝ, E) ∞ E := ComplexManifold.realIsManifold
  let g := euclideanMetric (E := E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) E g
  IsKahler g ∧
  ∃ rho v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯,
    (∀ x, rho x = ‖x‖ ^ 2 - 1) ∧ (∀ x, v x = 1 - ‖x‖ ^ 2) ∧
    IsCompact (domain rho 0) ∧ RegularLevel (E := E) rho 0 ∧ LeviNonnegative g rho 0 ∧
    (∀ x, rho x = 0 → v x = 0) ∧
    (∀ x, ΔG g v x = -8 ∧ tensorSq g (hermitianHessian g v) x = 16 ∧
      bulkGap g v x = 16) ∧
    0 < μ.real (domain rho 0) ∧
    IntegrableOn (bulkGap g v) (domain rho 0) μ ∧
    (∫ x in domain rho 0, bulkGap g v x ∂μ) = 16 * μ.real (domain rho 0) ∧
    (∫ x in domain rho 0, tensorSq g (hermitianHessian g v) x ∂μ) <
      (1 / 2 : ℝ) * ∫ x in domain rho 0, (ΔG g v x) ^ 2 ∂μ ∧
    ∃ B : BoundaryData g rho 0,
      (∀ y : Level rho 0, boundaryDensity g rho v y.val = 4) ∧
      Integrable (fun y : Level rho 0 => boundaryDensity g rho v y.val) (surfaceMeasure g B) ∧
      (∫ y : Level rho 0, boundaryDensity g rho v y.val ∂surfaceMeasure g B) =
        16 * μ.real (domain rho 0)

/-- Complex rank one has equality even for the nonconstant disk Dirichlet datum. -/
def RankOneDisk : Prop :=
  let E := EuclideanSpace ℂ (Fin 1)
  letI : IsManifold 𝓘(ℝ, E) ∞ E := ComplexManifold.realIsManifold
  let g := euclideanMetric (E := E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) E g
  IsKahler g ∧
  ∃ rho v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯,
    (∀ x, rho x = ‖x‖ ^ 2 - 1) ∧ (∀ x, v x = 1 - ‖x‖ ^ 2) ∧
    IsCompact (domain rho 0) ∧ RegularLevel (E := E) rho 0 ∧ LeviNonnegative g rho 0 ∧
    (∀ x, rho x = 0 → v x = 0) ∧
    (∀ x, ΔG g v x = -4 ∧ tensorSq g (hermitianHessian g v) x = 8 ∧
      bulkGap g v x = 0) ∧
    0 < μ.real (domain rho 0) ∧
    IntegrableOn (tensorSq g (hermitianHessian g v)) (domain rho 0) μ ∧
    IntegrableOn (fun x => (ΔG g v x) ^ 2) (domain rho 0) μ ∧
    (∫ x in domain rho 0, tensorSq g (hermitianHessian g v) x ∂μ) =
      (1 / 2 : ℝ) * ∫ x in domain rho 0, (ΔG g v x) ^ 2 ∂μ

/-- A nonempty zero-dimensional domain and nonzero scalar datum. No unit normal is produced. -/
def RankZeroPoint : Prop :=
  let E := EuclideanSpace ℂ (Fin 0)
  letI : IsManifold 𝓘(ℝ, E) ∞ E := ComplexManifold.realIsManifold
  let g := euclideanMetric (E := E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) E g
  IsKahler g ∧
  ∃ rho v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯,
    (∀ x, rho x = 0) ∧ (∀ x, v x = 2) ∧
    domain rho 1 = Set.univ ∧ (domain rho 1).Nonempty ∧
    IsCompact (domain rho 1) ∧ RegularLevel (E := E) rho 1 ∧ IsEmpty (Level rho 1) ∧
    LeviNonnegative g rho 1 ∧
    (∀ x, hermitianHessian g v x = 0 ∧ ΔG g v x = 0 ∧ ricciTensor g x = 0) ∧
    (∫ x in domain rho 1, tensorSq g (hermitianHessian g v) x ∂μ) = 0 ∧
    (∫ x in domain rho 1, (ΔG g v x) ^ 2 ∂μ) = 0

/-- An empty domain in positive complex dimension is separate from rank zero. -/
def EmptyPositiveRank : Prop :=
  let E := EuclideanSpace ℂ (Fin 2)
  letI : IsManifold 𝓘(ℝ, E) ∞ E := ComplexManifold.realIsManifold
  let g := euclideanMetric (E := E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) E g
  IsKahler g ∧
  ∃ rho v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯,
    (∀ x, rho x = ‖x‖ ^ 2 + 1) ∧ (∀ x, v x = 2 + ‖x‖ ^ 2) ∧
    domain rho 0 = ∅ ∧ IsEmpty (Level rho 0) ∧
    IsCompact (domain rho 0) ∧ RegularLevel (E := E) rho 0 ∧ LeviNonnegative g rho 0 ∧
    (∫ x in domain rho 0, tensorSq g (hermitianHessian g v) x ∂μ) = 0 ∧
    ∃ B : BoundaryData g rho 0, surfaceMeasure g B = 0 ∧
      (∫ y : Level rho 0, boundaryDensity g rho v y.val ∂surfaceMeasure g B) = 0

/-- The actual outward density of the unit ball for its nonconstant Dirichlet quadratic. -/
theorem quadraticAffine_ball_boundaryDensity (n : ℕ) (x : EuclideanSpace ℂ (Fin n))
    (hx : quadraticAffine n (-1) 1 x = 0) :
    boundaryDensity (euclideanMetric (E := EuclideanSpace ℂ (Fin n)))
      (quadraticAffine n (-1) 1) (quadraticAffine n 1 (-1)) x = 4 * (n - 1 : ℝ) := by
  let E := EuclideanSpace ℂ (Fin n)
  let g := euclideanMetric (E := E)
  have hx' : ‖x‖ ^ 2 = 1 := by
    rw [quadraticAffine_apply] at hx
    linarith
  have hn : normGradSqFun g (quadraticAffine n (-1) 1) x = 4 := by
    rw [quadraticAffine_normGradSq, hx']
    norm_num
  have hs : Real.sqrt (4 : ℝ) = 2 := by norm_num
  have hnu : (normalValue g (quadraticAffine n (-1) 1) x : E) = x := by
    change @Eq E _ x
    unfold normalValue
    rw [hn, hs]
    change (2 : ℝ)⁻¹ • (show E from gradientFun g (quadraticAffine n (-1) 1) x) = x
    rw [quadraticAffine_gradient, smul_smul]
    norm_num
  unfold boundaryDensity
  change (mvfderiv 𝓘(ℝ, E) (quadraticAffine n 1 (-1)) x
    (show E from normalValue g (quadraticAffine n (-1) 1) x)) ^ 2 /
    Real.sqrt (normGradSqFun g (quadraticAffine n (-1) 1) x) *
    (ΔG g (quadraticAffine n (-1) 1) x / 2 -
      hermitianHessian g (quadraticAffine n (-1) 1) x
        (show E from normalValue g (quadraticAffine n (-1) 1) x)
        (show E from normalValue g (quadraticAffine n (-1) 1) x)) = _
  rw [hnu, hn, hs, quadraticAffine_mvfderiv, quadraticAffine_laplacian]
  erw [quadraticAffine_hermitianHessian]
  change (2 * (-1) * inner ℝ x x) ^ 2 / 2 *
    (4 * 1 * n / 2 - 2 * 1 * inner ℝ x x) = _
  rw [real_inner_self_eq_norm_sq, hx']
  ring

/-- The actual complex two-ball has positive bulk gap and outward density four. -/
theorem positiveGapBall : PositiveGapBall := by
  let E := EuclideanSpace ℂ (Fin 2)
  let g := euclideanMetric (E := E)
  let mu := riemannianVolumeMeasure 𝓘(ℝ, E) E g
  let rho := quadraticAffine 2 (-1) 1
  let v := quadraticAffine 2 1 (-1)
  obtain ⟨hc, hr, hl⟩ := quadraticAffine_ball_geometry 2
  have hv (x : E) (hx : rho x = 0) : v x = 0 := by
    change quadraticAffine 2 (-1) 1 x = 0 at hx
    rw [quadraticAffine_apply] at hx
    change quadraticAffine 2 1 (-1) x = 0
    rw [quadraticAffine_apply]
    linarith
  obtain ⟨B, _, hB⟩ := boundaryContract g (euclidean_isKahler 2) rho 0 hc hr (by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    norm_num [E])
  obtain ⟨hS, hD, hG, hBd, _, hSt⟩ := hB v hv
  have hvals (x : E) : ΔG g v x = -8 ∧ tensorSq g (hermitianHessian g v) x = 16 ∧
      bulkGap g v x = 16 := by
    have hd := quadraticAffine_laplacian 2 1 (-1) x
    have hs := quadraticAffine_tensorSq 2 1 (-1) x
    norm_num at hd hs
    refine ⟨hd, hs, ?_⟩
    change (ΔG g v x) ^ 2 / 2 - tensorSq g (hermitianHessian g v) x = 16
    change ΔG g v x = (-8 : ℝ) at hd
    change tensorSq g (hermitianHessian g v) x = (16 : ℝ) at hs
    rw [hd, hs]
    norm_num
  have hiG : (∫ x in domain rho 0, bulkGap g v x ∂mu) = 16 * mu.real (domain rho 0) := by
    simp only [(hvals _).2.2, setIntegral_const, smul_eq_mul, mul_comm]
  have hvol := quadraticAffine_ball_volume_pos 2
  refine ⟨euclidean_isKahler 2, rho, v, ?_, ?_, hc, hr, hl, hv, hvals, hvol, hG, hiG, ?_,
    B, ?_, hBd, hSt.symm.trans hiG⟩
  · intro x
    change quadraticAffine 2 (-1) 1 x = _
    rw [quadraticAffine_apply]
    ring
  · intro x
    change quadraticAffine 2 1 (-1) x = _
    rw [quadraticAffine_apply]
    ring
  · change (∫ x in domain rho 0, tensorSq g (hermitianHessian g v) x ∂mu) <
      (1 / 2 : ℝ) * ∫ x in domain rho 0, (ΔG g v x) ^ 2 ∂mu
    simp only [(hvals _).2.1, (hvals _).1, setIntegral_const, smul_eq_mul]
    change 0 < mu.real (domain rho 0) at hvol
    nlinarith
  · intro y
    have h := quadraticAffine_ball_boundaryDensity 2 y.val y.property
    norm_num at h
    exact h

/-- Complex rank one attains equality on the actual nonconstant disk datum. -/
theorem rankOneDisk : RankOneDisk := by
  let E := EuclideanSpace ℂ (Fin 1)
  let g := euclideanMetric (E := E)
  let rho := quadraticAffine 1 (-1) 1
  let v := quadraticAffine 1 1 (-1)
  obtain ⟨hc, hr, hl⟩ := quadraticAffine_ball_geometry 1
  have hv (x : E) (hx : rho x = 0) : v x = 0 := by
    change quadraticAffine 1 (-1) 1 x = 0 at hx
    rw [quadraticAffine_apply] at hx
    change quadraticAffine 1 1 (-1) x = 0
    rw [quadraticAffine_apply]
    linarith
  obtain ⟨hS, hD, _, _⟩ := (dirichletContract g (euclidean_isKahler 1)).1 rho v 0 hc hr hl hv
  have hvals (x : E) : ΔG g v x = -4 ∧ tensorSq g (hermitianHessian g v) x = 8 ∧
      bulkGap g v x = 0 := by
    have hd := quadraticAffine_laplacian 1 1 (-1) x
    have hs := quadraticAffine_tensorSq 1 1 (-1) x
    norm_num at hd hs
    refine ⟨hd, hs, ?_⟩
    change (ΔG g v x) ^ 2 / 2 - tensorSq g (hermitianHessian g v) x = 0
    change ΔG g v x = (-4 : ℝ) at hd
    change tensorSq g (hermitianHessian g v) x = (8 : ℝ) at hs
    rw [hd, hs]
    norm_num
  refine ⟨euclidean_isKahler 1, rho, v, ?_, ?_, hc, hr, hl, hv, hvals,
    quadraticAffine_ball_volume_pos 1, hS, hD, ?_⟩
  · intro x
    change quadraticAffine 1 (-1) 1 x = _
    rw [quadraticAffine_apply]
    ring
  · intro x
    change quadraticAffine 1 1 (-1) x = _
    rw [quadraticAffine_apply]
    ring
  · change (∫ x in domain rho 0, tensorSq g (hermitianHessian g v) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) E g) =
      (1 / 2 : ℝ) * ∫ x in domain rho 0, (ΔG g v x) ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) E g
    simp only [(hvals _).2.1, (hvals _).1, setIntegral_const, smul_eq_mul]
    ring

/-- The zero-rank example has an inhabited domain and a nonzero scalar datum. -/
theorem rankZeroPoint : RankZeroPoint := by
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  let rho := quadraticAffine 0 0 0
  let v := quadraticAffine 0 2 0
  have hrho (x : E) : rho x = 0 := by simp [rho, quadraticAffine_apply]
  have hv (x : E) : v x = 2 := by simp [v, quadraticAffine_apply]
  have he : domain rho 1 = Set.univ := by ext x; simp [domain, hrho]
  have hb : domain rho 1 = Metric.closedBall (0 : E) 1 := by
    rw [he]
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  have hreg : RegularLevel (E := E) rho 1 := by intro x hx; simp [hrho] at hx
  have hlevel : IsEmpty (Level rho 1) := ⟨fun x => by have h := x.property; simp [hrho] at h⟩
  have hlevi : LeviNonnegative g rho 1 := by intro x hx; simp [hrho] at hx
  have hz : Module.finrank ℂ E = 0 := by simp [E]
  have hh (x : E) := zero_rank_hessian_laplacian g hz v x
  have hs (x : E) : tensorSq g (hermitianHessian g v) x = 0 := by
    simp only [tensorSq, tensorPair, (hh x).1, LinearMap.zero_apply, mul_zero,
      Finset.sum_const_zero]
  refine ⟨euclidean_isKahler 0, rho, v, hrho, hv, he, ?_, ?_, hreg, hlevel, hlevi,
    fun x => ⟨(hh x).1, (hh x).2, zero_rank_ricci g hz x⟩, ?_, ?_⟩
  · rw [he]
    exact Set.univ_nonempty
  · rw [hb]
    exact isCompact_closedBall _ _
  · change (∫ x in domain rho 1, tensorSq g (hermitianHessian g v) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) E g) = 0
    simp only [hs, integral_zero]
  · change (∫ x in domain rho 1, (ΔG g v x) ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) E g) = 0
    simp only [(hh _).2, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]

/-- Empty positive-rank domains retain the genuine induced zero boundary measure. -/
theorem emptyPositiveRank : EmptyPositiveRank := by
  let E := EuclideanSpace ℂ (Fin 2)
  let g := euclideanMetric (E := E)
  let rho := quadraticAffine 2 1 1
  let v := quadraticAffine 2 2 1
  have hrho (x : E) : rho x = ‖x‖ ^ 2 + 1 := by simp [rho, quadraticAffine_apply]
  have he : domain rho 0 = ∅ := by
    ext x
    simp only [domain, Set.mem_ofPred_eq, hrho, Set.mem_empty_iff_false, iff_false]
    nlinarith [sq_nonneg ‖x‖]
  have hlevel : IsEmpty (Level rho 0) := ⟨fun x => by
    have h := x.property
    rw [hrho] at h
    nlinarith [sq_nonneg ‖x.val‖]⟩
  have hreg : RegularLevel (E := E) rho 0 := by
    intro x hx
    exact (hlevel.false ⟨x, hx⟩).elim
  have hlevi : LeviNonnegative g rho 0 := by
    intro x hx
    exact (hlevel.false ⟨x, hx⟩).elim
  let B := boundaryData g rho 0 hreg (by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    norm_num [E])
  let : IsEmpty (Level rho 0) := hlevel
  have hmu : surfaceMeasure g B = 0 := Subsingleton.elim _ _
  refine ⟨euclidean_isKahler 2, rho, v, hrho, ?_, he, hlevel, ?_, hreg, hlevi, ?_,
    B, hmu, ?_⟩
  · intro x
    change quadraticAffine 2 2 1 x = _
    rw [quadraticAffine_apply]
    ring
  · rw [he]
    exact isCompact_empty
  · rw [he]
    exact setIntegral_empty
  · rw [hmu]
    exact integral_zero_measure _

end EuclideanModels

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- Constant positive scaling preserves the genuine canonical Kähler structure. -/
theorem isKahler_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (c : ℝ) (hc : 0 < c) : IsKahler (scaleMetric c hc g) := by
  have hgc : CanonicalKahler.Hermitian (scaleMetric c hc g) := by
    intro x Y Z
    rw [scaleMetric_inner, scaleMetric_inner, hg.1]
  refine ⟨hgc, ?_⟩
  have hf : ComplexManifold.canonicalFundamentalForm (scaleMetric c hc g) =
      c • ComplexManifold.canonicalFundamentalForm g := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    change ComplexManifold.canonicalFundamentalForm (scaleMetric c hc g) x ![v 0, v 1] =
      c * ComplexManifold.canonicalFundamentalForm g x ![v 0, v 1]
    rw [ComplexManifold.canonicalFundamentalForm_apply _ hgc,
      ComplexManifold.canonicalFundamentalForm_apply _ hg.1, scaleMetric_inner]
  rw [hf, DifferentialForm.exteriorDerivative_smul, hg.2, smul_zero]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Raising by a constantly scaled metric supplies the inverse scalar factor. -/
theorem raised_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℝ) (hc : 0 < c) (B : BilinearField (E := E) (M := M)) (x : M) :
    raised (scaleMetric c hc g) B x = c⁻¹ • raised g B x := by
  ext Y
  apply SmoothRiemannianMetric.eq_of_inner_eq (scaleMetric c hc g)
  intro Z
  rw [inner_raised, scaleMetric_inner]
  simp only [LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul, inner_raised]
  field_simp

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual covariant Hermitian Hessian is unchanged by constant metric scaling. -/
theorem hermitianHessian_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℝ) (hc : 0 < c) (v : M → ℝ) :
    hermitianHessian (scaleMetric c hc g) v = hermitianHessian g v := by
  funext x
  simp only [hermitianHessian, hessFun_scaleMetric]

omit [SigmaCompactSpace M] in
/-- The physical Laplacian and squared Hermitian Hessian have their actual scaling weights. -/
theorem hessian_laplacian_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (c : ℝ) (hc : 0 < c) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    ΔG (scaleMetric c hc g) v x = c⁻¹ * ΔG g v x ∧
      tensorSq (scaleMetric c hc g) (hermitianHessian (scaleMetric c hc g) v) x =
        c⁻¹ ^ 2 * tensorSq g (hermitianHessian g v) x := by
  have hgc := isKahler_scaleMetric g hg c hc
  constructor
  · rw [← trace_hermitianHessian _ hgc v x, hermitianHessian_scaleMetric, raised_scaleMetric,
      map_smul, smul_eq_mul, trace_hermitianHessian g hg]
  · rw [hermitianHessian_scaleMetric]
    unfold tensorSq
    rw [tensorPair_eq_trace _ _ _ x (hermitianHessian_symm g v x), raised_scaleMetric,
      tensorPair_eq_trace _ _ _ x (hermitianHessian_symm g v x)]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, smul_eq_mul]
    ring

/-- The physical volume scaling and the degree-minus-two density scale together. -/
theorem scaled_quadratic_integral (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (c : ℝ) (hc : 0 < c) (f : M → ℝ) (s : Set M) :
    (∫ x in s, c⁻¹ ^ 2 * f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (scaleMetric c hc g)) =
      c ^ ((Module.finrank ℂ E : ℤ) - 2) *
        ∫ x in s, f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  rw [volume_scaleMetric, Measure.restrict_smul, integral_smul_measure,
    integral_const_mul]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
    pow_mul, Real.sq_sqrt hc.le, zpow_sub₀ hc.ne']
  simp only [zpow_natCast, zpow_ofNat, div_eq_mul_inv, inv_pow]
  ring

/-- The metric and physical measure scale together.
The exponent is integral, never Nat subtraction. -/
def ScalingConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (c : ℝ) (hc : 0 < c),
    let gc := scaleMetric c hc g
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let μc := riemannianVolumeMeasure 𝓘(ℝ, E) M gc
    IsKahler gc ∧
    (∀ (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M),
      hermitianHessian gc v x = hermitianHessian g v x ∧
      ΔG gc v x = c⁻¹ * ΔG g v x ∧
      tensorSq gc (hermitianHessian gc v) x = c⁻¹ ^ 2 * tensorSq g (hermitianHessian g v) x) ∧
    (∀ (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ), IsCompact (domain rho a) →
      (∫ x in domain rho a, tensorSq gc (hermitianHessian gc v) x ∂μc) =
        c ^ ((Module.finrank ℂ E : ℤ) - 2) *
          ∫ x in domain rho a, tensorSq g (hermitianHessian g v) x ∂μ) ∧
    (∀ (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ), IsCompact (domain rho a) →
      (∫ x in domain rho a, (ΔG gc v x) ^ 2 ∂μc) =
        c ^ ((Module.finrank ℂ E : ℤ) - 2) *
          ∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ)

/-- The exact finite-domain Ricci-Hessian term in the physical-adjoint energy identity.
This produces its estimate, without assuming an adjoint,
an energy inequality, or time-uniform Ricci. -/
def AdjointRicciConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (rho v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a C : ℝ),
    IsCompact (domain rho a) → RegularLevel (E := E) rho a → LeviNonnegative g rho a →
    (∀ x, rho x = a → v x = 0) → 0 ≤ C → (∀ x ∈ domain rho a, |v x| ≤ C) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    IntegrableOn (fun x => v x * tensorPair g (ricciBilinear g) (hessFun g v) x)
      (domain rho a) μ ∧
    (∀ x, tensorPair g (ricciBilinear g) (hessFun g v) x =
      tensorPair g (ricciBilinear g) (hermitianHessian g v) x) ∧
    |2 * ∫ x in domain rho a, v x * tensorPair g (ricciBilinear g) (hessFun g v) x ∂μ| ≤
      Real.sqrt 2 * C * Real.sqrt (∫ x in domain rho a, tensorSq g (ricciBilinear g) x ∂μ) *
        Real.sqrt (∫ x in domain rho a, (ΔG g v x) ^ 2 ∂μ)
/-- The complete physical scaling model, with the integral exponent unchanged in rank zero. -/
theorem scalingConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    ScalingConsumer g := by
  intro c hc
  refine ⟨isKahler_scaleMetric g hg c hc, fun v x =>
    ⟨congrFun (hermitianHessian_scaleMetric g c hc v) x,
      hessian_laplacian_scaleMetric g hg c hc v x⟩, ?_, ?_⟩
  · intro rho v a _
    calc
      _ = ∫ x in domain rho a, c⁻¹ ^ 2 * tensorSq g (hermitianHessian g v) x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (scaleMetric c hc g) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => (hessian_laplacian_scaleMetric g hg c hc v x).2
      _ = _ := scaled_quadratic_integral g c hc _ _
  · intro rho v a _
    calc
      _ = ∫ x in domain rho a, c⁻¹ ^ 2 * (ΔG g v x) ^ 2
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (scaleMetric c hc g) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        change (ΔG (scaleMetric c hc g) v x) ^ 2 = c⁻¹ ^ 2 * (ΔG g v x) ^ 2
        rw [(hessian_laplacian_scaleMetric g hg c hc v x).1, mul_pow]
      _ = _ := scaled_quadratic_integral g c hc _ _

/-- The physical scalar-adjoint Ricci term has the required coefficient after its factor two. -/
theorem adjointRicciConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g) :
    AdjointRicciConsumer g := by
  intro rho v a C hc hr hl hv hC hb
  obtain ⟨_, _, hi, hbound⟩ := (ricciContract g hg).2.2 rho v a hc hr hl hv
    v C v.contMDiff.continuous.measurable hC hb
  refine ⟨hi, fun x => ricci_pair_hermitianHessian g hg v x, ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    apply (div_eq_iff hs).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (2 / Real.sqrt 2) * C *
      Real.sqrt (∫ x in domain rho a, tensorSq g (ricciBilinear g) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) *
      Real.sqrt (∫ x in domain rho a, (ΔG g v x) ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by ring
    _ = _ := by rw [he]

/-- Exact compatibility with the pinned native levelSetMetric, on its Type0 scope.
The regularity and smoothness after model change are produced. The headline geometry
remains at independent arbitrary universes. The equality is of physical measures on
exactly the original level subtype, not a replacement space or a declared measure. -/
def PinnedBoundaryConsumer : Prop :=
  ∀ (n : ℕ),
    let E := EuclideanSpace ℂ (Fin (n + 1))
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M],
      letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M), IsKahler g →
      ∀ (e : E ≃L[ℝ] Topology.Morse.MorseModel (2 * n + 2))
        (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ),
        IsCompact (domain rho a) → RegularLevel (E := E) rho a →
        let J := (𝓘(ℝ, E)).transContinuousLinearEquiv e
        let gJ := g.transContinuousLinearEquiv e
        ∃ hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ (rho : M → ℝ),
        ∃ hreg : ∀ x : M, rho x = a → ¬ Topology.Morse.IsCriticalPointAt J rho x,
        ∃ B : BoundaryData g rho a,
          letI : MeasurableSpace (Level rho a) := borel (Level rho a)
          letI : BorelSpace (Level rho a) := ⟨rfl⟩
          surfaceMeasure g B =
            (letI := Topology.Morse.manifoldLevelSetChartedSpace J rho a hf hreg
             letI := Topology.Morse.manifoldLevelSetIsManifold J rho a hf hreg
             letI : SigmaCompactSpace (Topology.Morse.LevelSetSpace rho a) :=
               (isClosed_eq rho.2.continuous continuous_const).sigmaCompactSpace
             riemannianVolumeMeasure 𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1))
               (Topology.Morse.LevelSetSpace rho a)
               (Topology.Morse.levelSetMetric J gJ rho a hf hreg))

/-- Exact native-level compatibility, proved by the induced metric and identity model change. -/
theorem pinnedBoundaryConsumer : PinnedBoundaryConsumer := by
  intro n
  dsimp only
  intro M _ _ _ _ _ g _ e rho a _ hreg
  classical
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let I := 𝓘(ℝ, E)
  let J := I.transContinuousLinearEquiv e
  let d : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e
  have hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ (rho : M → ℝ) := rho.contMDiff.comp d.symm.contMDiff
  have hr : ∀ x : M, rho x = a → ¬ Topology.Morse.IsCriticalPointAt J rho x := by
    intro x hx hz
    apply hreg x hx
    have hc := mfderiv_comp x (hf.mdifferentiable (by simp) x)
      (d.contMDiff.mdifferentiable (by simp) x)
    change mfderiv I 𝓘(ℝ, ℝ) rho x = (mfderiv J 𝓘(ℝ, ℝ) rho x).comp (mfderiv I J d x) at hc
    rw [show mfderiv J 𝓘(ℝ, ℝ) rho x = 0 from hz] at hc
    change mfderiv I 𝓘(ℝ, ℝ) rho x = 0
    ext Y
    exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ => A Y) hc
  refine ⟨hf, hr, ?_⟩
  let LC := Topology.Morse.manifoldLevelSetChartedSpace J rho a hf hr
  let : ChartedSpace (Topology.Morse.MorseModel (2 * n + 1)) (Level rho a) := LC
  let : IsManifold 𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) ∞ (Level rho a) :=
    Topology.Morse.manifoldLevelSetIsManifold J rho a hf hr
  let : SigmaCompactSpace (Level rho a) :=
    (isClosed_eq rho.contMDiff.continuous continuous_const).sigmaCompactSpace
  let gJ := g.transContinuousLinearEquiv e
  let gC := Topology.Morse.levelSetMetric J gJ rho a hf hr
  have hd : Module.finrank ℝ (Topology.Morse.MorseModel (2 * n + 1)) =
      Module.finrank ℝ (BoundaryModel (E := E)) := by
    simp only [Topology.Morse.MorseModel, BoundaryModel, Module.finrank_pi,
      Fintype.card_fin, finrank_euclideanSpace]
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    simp only [E, finrank_euclideanSpace, Fintype.card_fin]
    omega
  let eb : Topology.Morse.MorseModel (2 * n + 1) ≃L[ℝ] BoundaryModel (E := E) :=
    (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let BC := realModelCharts (N := Level rho a) eb
  let de := realModelDiffeomorph (N := Level rho a) eb
  let D := de.symm
  let : ChartedSpace (BoundaryModel (E := E)) (Level rho a) := BC
  let : IsManifold 𝓘(ℝ, BoundaryModel (E := E)) ∞ (Level rho a) := realModelSmooth eb
  let inc : Level rho a → M := fun y => y.val
  have hiJ := Topology.Morse.contMDiff_levelSetInclusion J rho a hf hr
  have he : d.symm ∘ (fun y : Level rho a => y.val) ∘ D = inc := rfl
  have hi : ContMDiff 𝓘(ℝ, BoundaryModel (E := E)) I ∞ inc := by
    rw [← he]
    exact d.symm.contMDiff.comp (hiJ.comp D.contMDiff)
  have hdi (y : Level rho a) :
      mfderiv 𝓘(ℝ, BoundaryModel (E := E)) I inc y =
      (mfderiv J I d.symm (D y).val).comp
        ((mfderiv 𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) J
          (fun z : Level rho a => z.val) (D y)).comp
          (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
            𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) D y)) := by
    rw [← he, mfderiv_comp y (d.symm.contMDiff.mdifferentiable (by simp) _)
      ((hiJ.comp D.contMDiff).mdifferentiable (by simp) _),
      mfderiv_comp y (hiJ.mdifferentiable (by simp) _) (D.contMDiff.mdifferentiable (by simp) _)]
    rfl
  have hinj (y : Level rho a) : Function.Injective
      (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) I inc y) := by
    rw [hdi]
    have h1 : Function.Injective (mfderiv J I d.symm (D y).val) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := d.symm) (x := (D y).val) (by simp)]
      exact (d.symm.mfderivToContinuousLinearEquiv (by simp) (D y).val).injective
    have h2 := Topology.Morse.mfderiv_manifoldLevelSetInclusion_injective J rho a hf hr (D y)
    have h3 : Function.Injective (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
        𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) D y) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := D) (x := y) (by simp)]
      exact (D.mfderivToContinuousLinearEquiv (by simp) y).injective
    exact h1.comp (h2.comp h3)
  let bm := Diffeomorph.pullbackMetricCross gC D
  have hind (y : Level rho a) (Y Z : TangentSpace 𝓘(ℝ, BoundaryModel (E := E)) y) :
      bm.inner y Y Z = g.inner y.val
        (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) I inc y Y)
        (mfderiv 𝓘(ℝ, BoundaryModel (E := E)) I inc y Z) := by
    rw [Diffeomorph.pullbackMetricCross_inner]
    change (Diffeomorph.pullbackMetricCross g d.symm).inner (D y).val
      (mfderiv 𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) J
        (fun z : Level rho a => z.val) (D y)
        (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
          𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) D y Y))
      (mfderiv 𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) J
        (fun z : Level rho a => z.val) (D y)
        (mfderiv 𝓘(ℝ, BoundaryModel (E := E))
          𝓘(ℝ, Topology.Morse.MorseModel (2 * n + 1)) D y Z)) = _
    rw [Diffeomorph.pullbackMetricCross_inner, hdi]
    rfl
  let B : BoundaryData g rho a := {
    charts := BC
    smooth := inferInstance
    metric := bm
    inclusion_smooth := hi
    inclusion_injective_derivative := hinj
    tangent_range := by
      intro y
      let T := mfderiv 𝓘(ℝ, BoundaryModel (E := E)) I inc y
      let r := mfderiv I 𝓘(ℝ, ℝ) rho y.val
      have hd : r.toLinearMap ≠ 0 := by
        intro hz
        apply hreg y.val y.property
        ext Z
        exact congrArg (fun A : TangentSpace I y.val →ₗ[ℝ] ℝ => A Z) hz
      have ht : r.comp T = 0 := by
        rw [← mfderiv_comp y (rho.contMDiff.mdifferentiable (by simp) _)
          (hi.mdifferentiable (by simp) _)]
        have heq : rho ∘ inc = fun _ : Level rho a => a := funext fun z => z.property
        rw [heq, mfderiv_const]
        rfl
      have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, BoundaryModel (E := E)) y) + 1 =
          Module.finrank ℝ (TangentSpace I y.val) := by
        change Module.finrank ℝ (BoundaryModel (E := E)) + 1 = Module.finrank ℝ E
        simp only [BoundaryModel, finrank_euclideanSpace, Fintype.card_fin]
        rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
        simp only [E, finrank_euclideanSpace, Fintype.card_fin]
        omega
      have heq := range_eq_ker_codim_one T.toLinearMap r.toLinearMap (hinj y) hd
        (congrArg ContinuousLinearMap.toLinearMap ht) hdim
      exact congrArg (fun U : Submodule ℝ (TangentSpace I y.val) => U.carrier) heq
    induced_inner := hind }
  refine ⟨B, ?_⟩
  have hv := riemannianVolumeMeasure_pullback_cross gC D
  change surfaceMeasure g B = _ at hv
  have hD : (D.symm : Level rho a → Level rho a) = id := rfl
  rw [hD, Measure.map_id] at hv
  exact hv

/-- Full consumer family: all seven bodies,
including independent universes in the two general consumers. -/
def ConsumerFamily : Prop :=
  PositiveGapBall ∧ RankOneDisk ∧ RankZeroPoint ∧ EmptyPositiveRank ∧
  PinnedBoundaryConsumer ∧
  (∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M],
    letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, IsKahler g →
      ScalingConsumer g ∧ AdjointRicciConsumer g)

/-- Literal complete family; no producer or consumer is omitted or specialized in universe. -/
def CompleteFamily : Prop := GeometricFamily.{uE, uM} ∧ ConsumerFamily.{uE, uM}

/-- All seven concrete and general models, retaining the independent universe parameters. -/
theorem consumerFamily : ConsumerFamily.{uE, uM} := by
  refine ⟨positiveGapBall, rankOneDisk, rankZeroPoint, emptyPositiveRank,
    pinnedBoundaryConsumer, ?_⟩
  intro E _ _ _ M _ _ _ _ _ g hg
  exact ⟨scalingConsumer g hg, adjointRicciConsumer g hg⟩

/-- The complete original geometric and genuine-consumer family. -/
theorem completeFamily : CompleteFamily.{uE, uM} := ⟨geometricFamily, consumerFamily⟩

end DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
