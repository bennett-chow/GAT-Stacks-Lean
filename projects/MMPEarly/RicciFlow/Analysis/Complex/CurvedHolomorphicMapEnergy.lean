/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.HolomorphicMapEnergy
import DifferentialGeometry.Geometry.Connection.ConnectionForm
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Connector
import DifferentialGeometry.Bundle.PartialMfderiv.Composition
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LaplacianCalculus
import DifferentialGeometry.Geometry.Curvature.ConformalPlane
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Operator.MetricTraceTimeDerivative
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.OperatorNorm

/-!
Intrinsic curved holomorphic-map energy and the real Levi-Civita pullback derivative.
The approved complete family is retained below while its shared proof forest is constructed.
Actual real manifolds, their Levi-Civita connections and the actual differential of f.
Kähler geometry is expressed by a smooth orthogonal parallel complex structure;
this is the intrinsic real characterization, not a supplied Hessian/Bochner identity.
-/
noncomputable section
open Bundle Set Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.ComplexDifferential.CurvedMapEnergy

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N]

/-- Primitive Kähler geometry; no map or energy conclusions are fields. -/
structure ParallelComplexStructure (g : SmoothRiemannianMetric I M) where
  /-- The actual real tangent endomorphism. -/
  field : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- The square is minus the identity. -/
  square : ∀ x v, field x (field x v) = -v
  /-- The endomorphism preserves the given metric. -/
  isometry : ∀ x v w, g.inner x (field x v) (field x w) = g.inner x v w
  /-- Smoothness as an actual tangent-bundle map. -/
  smooth : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : TangentBundle I M => (⟨p.1, field p.1 p.2⟩ : TangentBundle I M))
  /-- Parallelism for the metric Levi-Civita connection. -/
  parallel : ∀ (Y : ∀ x, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle I M)) →
    ∀ x v, LeviCivita g (fun y => field y (Y y)) x v =
      field x (LeviCivita g Y x v)

/-- Cauchy--Riemann equation for the actual manifold differential. -/
def IsHolomorphicFor (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ x v,
    mfderiv I J f x (JM.field x v) = JN.field (f x) (mfderiv I J f x v)

/-- The genuine pullback connection applied to a section along f, in the
native target trivialization. Coordinate independence is a conclusion below. -/
def alongMap (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ x, TangentSpace J (f x)) (x : M) (v : TangentSpace I x) :
    TangentSpace J (f x) :=
  let e := trivializationAt F (TangentSpace J) (f x)
  e.symmL ℝ (f x)
    (mvfderiv I (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) x v +
      (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v)
        (e.continuousLinearMapAt ℝ (f x) (Z x)))

/-- Actual covariant Hessian of the map, using a native smooth extension. -/
def mapJet (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) (v w : TangentSpace I x) : TangentSpace J (f x) :=
  let W := smoothExtensionTangent (I := I) x w
  alongMap h f (fun y => mfderiv I J f y (W y)) x v -
    mfderiv I J f x (LeviCivita g W x v)

/-- Covariant derivative of that actual Hessian, including both source slots. -/
def mapThirdJet (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) (v w u : TangentSpace I x) : TangentSpace J (f x) :=
  let W := smoothExtensionTangent (I := I) x w
  let U := smoothExtensionTangent (I := I) x u
  alongMap h f (fun y => mapJet g h f y (W y) (U y)) x v -
    mapJet g h f x (LeviCivita g W x v) u -
    mapJet g h f x w (LeviCivita g U x v)

/-- Native orthonormal basis vectors, with empty sum in real dimension zero. -/
def frame (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) : TangentSpace I x := smoothOrthoFrame g x i x

/-- Half of actual real Hilbert--Schmidt energy, the complex trace. -/
def energy (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, h.inner (f x)
    (mfderiv I J f x (frame g x i)) (mfderiv I J f x (frame g x i))

/-- Squared norm of the actual real covariant Hessian, with no factor of 1/2. -/
def jetEnergy (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) : ℝ :=
  ∑ i, ∑ j, h.inner (f x)
    (mapJet g h f x (frame g x i) (frame g x j))
    (mapJet g h f x (frame g x i) (frame g x j))

/-- Actual tension, not a hypothesis or supplied witness. -/
def tension (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) : TangentSpace J (f x) :=
  ∑ i, mapJet g h f x (frame g x i) (frame g x i)

/-- Source Ricci contraction against the same map differential. -/
def sourceRicci (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) : ℝ :=
  ∑ i, ∑ j, ricciTensorBilin g x (frame g x i) (frame g x j) *
    h.inner (f x) (mfderiv I J f x (frame g x i)) (mfderiv I J f x (frame g x j))

/-- Target curvature with native R(X,Y)Z = ∇X∇Y Z - ∇Y∇X Z - ∇[X,Y]Z. -/
def targetCurvature (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) : ℝ :=
  ∑ i, ∑ j, h.inner (f x)
    (riemannOp (LeviCivita h) (f x)
      (mfderiv I J f x (frame g x i)) (mfderiv I J f x (frame g x j))
      (mfderiv I J f x (frame g x j))) (mfderiv I J f x (frame g x i))

/-- Actual physical squared differential norm. -/
def differentialNormSq (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) : ℝ :=
  g.inner x (gradientFun g u x) (gradientFun g u x)

/-- A natural upper curvature hypothesis on the fixed target, before f is chosen. -/
def TargetCurvatureBound (h : SmoothRiemannianMetric J N) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ y v w, h.inner y (riemannOp (LeviCivita h) y v w w) v ≤
    κ * h.inner y v v * h.inner y w w

/-- Actual real Ricci evolution of metric pairings; no energy evolution input. -/
def MetricEvolution (g : ℝ → SmoothRiemannianMetric I M) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x v w, HasDerivAt (fun s => (g s).inner x v w)
    (-2 * ricciTensorBilin (g t) x v w) t

/-- Source Ricci matrix in the fixed native chart basis used by chartGramMatrix. -/
def chartRicci (g : SmoothRiemannianMetric I M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  fun i j => ricciTensorBilin g x
    (chartBasisVecFiber (I := I) x i x) (chartBasisVecFiber (I := I) x j x)

/-- Connection, covariant jet and uncontracted curvature commutator. -/
def JetContract : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N), ContMDiff I J ∞ f →
  (∀ (Z : ∀ x, TangentSpace J (f x)),
    ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨f x, Z x⟩ : TangentBundle J N)) →
    ∀ (e : Trivialization F (Bundle.TotalSpace.proj : TangentBundle J N → N))
      [_he : MemTrivializationAtlas e] (x : M), f x ∈ e.baseSet →
      ∀ v, e.continuousLinearMapAt ℝ (f x) (alongMap h f Z x v) =
        mvfderiv I (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) x v +
        (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v)
          (e.continuousLinearMapAt ℝ (f x) (Z x))) ∧
  (∀ (Y : ∀ x, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle I M)) →
    ∀ x v, mapJet g h f x v (Y x) =
      alongMap h f (fun y => mfderiv I J f y (Y y)) x v -
      mfderiv I J f x (LeviCivita g Y x v)) ∧
  (∀ x, ∃ B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace J (f x), ∀ v w, B v w = mapJet g h f x v w) ∧
  (∀ x v w, mapJet g h f x v w = mapJet g h f x w v) ∧
  (∀ x v w u, mapThirdJet g h f x v w u - mapThirdJet g h f x w v u =
    riemannOp (LeviCivita h) (f x)
      (mfderiv I J f x v) (mfderiv I J f x w) (mfderiv I J f x u) -
    mfderiv I J f x (riemannOp (LeviCivita g) x v w u))

/-- Full static Bochner identity for arbitrary smooth maps; then holomorphic Kato. -/
def StaticContract : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N), ContMDiff I J ∞ f →
  ContMDiff I 𝓘(ℝ, ℝ) ∞ (energy g h f) ∧
  ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (1 + energy g h f x)) ∧
  (∀ x, 0 ≤ energy g h f x ∧ 0 ≤ jetEnergy g h f x) ∧
  (∀ x v, mvfderiv I (energy g h f) x v =
    ∑ i, h.inner (f x) (mapJet g h f x v (frame g x i))
      (mfderiv I J f x (frame g x i))) ∧
  (∀ x, laplacian (LeviCivita g) g (energy g h f) x = jetEnergy g h f x + sourceRicci g h f x -
    targetCurvature g h f x + ∑ i, h.inner (f x)
      (alongMap h f (tension g h f) x (frame g x i))
      (mfderiv I J f x (frame g x i))) ∧
  (∀ (JM : ParallelComplexStructure g) (JN : ParallelComplexStructure h),
    IsHolomorphicFor g h JM JN f →
    (∀ x v w, mapJet g h f x v (JM.field x w) =
      JN.field (f x) (mapJet g h f x v w)) ∧
    (∀ x, tension g h f x = 0) ∧
    (∀ x, differentialNormSq g (energy g h f) x ≤ energy g h f x * jetEnergy g h f x) ∧
    (∀ x, energy g h f x = 0 → differentialNormSq g (energy g h f) x = 0) ∧
    (∃ (ωM : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
       (ωN : ∀ y, TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x v w, ωM x ![v,w] = g.inner x (JM.field x v) w) ∧
      (∀ y v w, ωN y ![v,w] = h.inner y (JN.field y v) w) ∧
      (∀ x, (1 / 2 : ℝ) * ∑ i, ωN (f x)
        ![mfderiv I J f x (frame g x i), mfderiv I J f x (JM.field x (frame g x i))] =
        energy g h f x)))

/-- Native inverse-metric differentiation, exact cancellation, and rank-safe Schwarz. -/
def EvolutionContract : Prop :=
  ∀ (a b : ℝ) (_hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N)
    (JM : ∀ t ∈ Ioo a b, ParallelComplexStructure (g t)) (JN : ParallelComplexStructure h),
  MetricEvolution g (Ioo a b) →
  (∀ t (ht : t ∈ Ioo a b), IsHolomorphicFor (g t) h (JM t ht) JN f) →
  (∀ t ∈ Ioo a b, ∀ x i j,
    HasDerivAt (fun s => ((chartGramMatrix (g s) x x)⁻¹) i j)
      ((2 : ℝ) * (((chartGramMatrix (g t) x x)⁻¹ * chartRicci (g t) x *
        (chartGramMatrix (g t) x x)⁻¹) i j)) t) ∧
  (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => energy (g s) h f x)
    (sourceRicci (g t) h f x) t) ∧
  (∀ t ∈ Ioo a b, ∀ x,
    deriv (fun s => energy (g s) h f x) t -
      laplacian (LeviCivita (g t)) (g t) (energy (g t) h f) x =
      -jetEnergy (g t) h f x + targetCurvature (g t) h f x) ∧
  (∀ t ∈ Ioo a b, ∀ x,
    deriv (fun s => Real.log (1 + energy (g s) h f x)) t -
      laplacian (LeviCivita (g t)) (g t) (fun y => Real.log (1 + energy (g t) h f y)) x =
      (-jetEnergy (g t) h f x + targetCurvature (g t) h f x) / (1 + energy (g t) h f x) +
      differentialNormSq (g t) (energy (g t) h f) x / (1 + energy (g t) h f x)^2) ∧
  (∀ κ, TargetCurvatureBound h κ → ∀ t ∈ Ioo a b, ∀ x,
    targetCurvature (g t) h f x ≤ 4 * κ * (energy (g t) h f x)^2 ∧
    deriv (fun s => Real.log (1 + energy (g s) h f x)) t -
      laplacian (LeviCivita (g t)) (g t) (fun y => Real.log (1 + energy (g t) h f y)) x ≤
      4 * κ * energy (g t) h f x - jetEnergy (g t) h f x / (1 + energy (g t) h f x)^2)

/-- A curvature constant is produced from a compact fixed target, before any map. -/
def CompactTargetContract [_hBoundaryless : J.Boundaryless] : Prop :=
  ∀ (_ : CompactSpace N) (h : SmoothRiemannianMetric J N),
    ∃ κ : ℝ, TargetCurvatureBound h κ

/-- Every finite dimension, including zero, on the original real tangent carriers. -/
def NativeContract : Prop := JetContract (I := I) (J := J) (M := M) (N := N) ∧
  StaticContract (I := I) (J := J) (M := M) (N := N) ∧
  EvolutionContract (I := I) (J := J) (M := M) (N := N)


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The actual derivative along the map is linear in the source tangent vector. -/
theorem alongMap_add (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ x, TangentSpace J (f x)) (x : M) (v w : TangentSpace I x) :
    alongMap h f Z x (v + w) = alongMap h f Z x v + alongMap h f Z x w := by
  dsimp only [alongMap]
  simp only [map_add, add_apply]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Scalar linearity of the actual derivative along the map. -/
theorem alongMap_smul (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ x, TangentSpace J (f x)) (x : M) (v : TangentSpace I x) (c : ℝ) :
    alongMap h f Z x (c • v) = c • alongMap h f Z x v := by
  dsimp only [alongMap]
  simp only [map_smul, smul_apply]
  rw [← smul_add, map_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- In the defining native trivialization, the actual fibre derivative has the
usual derivative-plus-connection form. -/
theorem alongMap_coord_at (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ x, TangentSpace J (f x)) (x : M) (v : TangentSpace I x) :
    let e := trivializationAt F (TangentSpace J) (f x)
    e.continuousLinearMapAt ℝ (f x) (alongMap h f Z x v) =
      mvfderiv I (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) x v +
      (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v)
        (e.continuousLinearMapAt ℝ (f x) (Z x)) := by
  dsimp only [alongMap]
  exact Trivialization.continuousLinearMapAt_symmL _
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x)) _

omit [T2Space M] [BoundarylessManifold I M] in
/-- For the identity base map, the constructed derivative is the original
Levi-Civita derivative on every smooth field. -/
theorem alongMap_id (g : SmoothRiemannianMetric I M)
    (Y : ∀ x, TangentSpace I x)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle I M)))
    (x : M) (v : TangentSpace I x) :
    alongMap (I := I) g id Y x v = LeviCivita g Y x v := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have he := (LeviCivita g).covariant_derivative_coord e hx
    (hY.mdifferentiable (by simp)).mdifferentiableAt v
  have he' := congrArg (e.symmL ℝ x) he
  rw [e.symmL_continuousLinearMapAt hx] at he'
  simpa only [alongMap, id_eq, mfderiv_id, ContinuousLinearMap.id_apply, e] using he'.symm


omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Actual coordinate change between two target tangent trivializations. -/
theorem tangent_coordChange_apply
    (e e' : Trivialization F (TotalSpace.proj : TangentBundle J N → N))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {y : N} (he : y ∈ e.baseSet) (he' : y ∈ e'.baseSet) (v : F) :
    e.coordChangeL ℝ e' y v = e'.continuousLinearMapAt ℝ y (e.symmL ℝ y v) := by
  rw [e.coordChangeL_apply e' ⟨he, he'⟩,
    e'.continuousLinearMapAt_apply_of_mem ℝ he', e.symmL_apply he]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The coordinates of a tangent vector transform by the actual transition map. -/
theorem tangent_coordChange_coords
    (e e' : Trivialization F (TotalSpace.proj : TangentBundle J N → N))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {y : N} (he : y ∈ e.baseSet) (he' : y ∈ e'.baseSet) (v : TangentSpace J y) :
    e.coordChangeL ℝ e' y (e.continuousLinearMapAt ℝ y v) =
      e'.continuousLinearMapAt ℝ y v := by
  rw [tangent_coordChange_apply e e' he he', e.symmL_continuousLinearMapAt he]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] in
/-- Vector-valued manifold differentiation depends only on the local germ. -/
theorem mvfderiv_congr_germ {u v : M → F} {x : M} (h : u =ᶠ[𝓝 x] v) :
    mvfderiv I u x = mvfderiv I v x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Smooth sections along a map have differentiable coordinates in the preferred
trivialization at the image point. -/
theorem alongMap_coords_differentiable
    (f : M → N) (Z : ∀ x, TangentSpace J (f x)) (x : M)
    (hZ : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => (trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt
        ℝ (f y) (Z y)) x := by
  have hz := (mdifferentiableAt_totalSpace J
    (fun y => (⟨f y, Z y⟩ : TangentBundle J N))).mp hZ
  apply hz.2.congr_of_eventuallyEq
  filter_upwards [hz.1.continuousAt
    ((trivializationAt F (TangentSpace J) (f x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F (TangentSpace J) (f x)))] with y hy
  exact ((trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt_apply_of_mem
    ℝ hy (Z y))


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The actual pullback covariant derivative is independent of target
trivialization, by the native transition law and the product chain rule. -/
theorem alongMap_coord (h : SmoothRiemannianMetric J N) (f : M → N)
    (hf : MDifferentiable I J f) (Z : ∀ x, TangentSpace J (f x))
    (hZ : MDifferentiable I (J.prod 𝓘(ℝ, F))
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)))
    (e : Trivialization F (TotalSpace.proj : TangentBundle J N → N))
    [MemTrivializationAtlas e] (x : M) (he : f x ∈ e.baseSet)
    (v : TangentSpace I x) :
    e.continuousLinearMapAt ℝ (f x) (alongMap h f Z x v) =
      mvfderiv I (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) x v +
      (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v)
        (e.continuousLinearMapAt ℝ (f x) (Z x)) := by
  let e₀ := trivializationAt F (TangentSpace J) (f x)
  have h₀ : f x ∈ e₀.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  let q : M → F := fun y => e₀.continuousLinearMapAt ℝ (f y) (Z y)
  let A : N → F →L[ℝ] F := fun y => e₀.coordChangeL ℝ e y
  have hq : MDifferentiableAt I 𝓘(ℝ, F) q x :=
    alongMap_coords_differentiable f Z x (hZ x)
  have hA : MDifferentiableAt J 𝓘(ℝ, F →L[ℝ] F) A (f x) :=
    mdifferentiableAt_coordChangeL h₀ he
  have hAf : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (A ∘ f) x :=
    hA.comp x (hf x)
  have hc : (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) =ᶠ[𝓝 x]
      (fun y => A (f y) (q y)) := by
    filter_upwards [(hf x).continuousAt (e₀.open_baseSet.mem_nhds h₀),
      (hf x).continuousAt (e.open_baseSet.mem_nhds he)] with y h₀y hey
    exact (tangent_coordChange_coords e₀ e h₀y hey (Z y)).symm
  have hcx : A (f x) (q x) = e.continuousLinearMapAt ℝ (f x) (Z x) :=
    tangent_coordChange_coords e₀ e h₀ he (Z x)
  have hd := congrArg (fun L => L v) (hAf.mvfderiv_clm_apply hq)
  have hdconst := congrArg (fun L => L v)
    (hAf.mvfderiv_clm_apply (mdifferentiableAt_const (c := q x)))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, mvfderiv_const, zero_apply,
    map_zero, zero_add, Function.comp_apply] at hd hdconst
  have hchain := (hA.clm_apply (mdifferentiableAt_const (c := q x))).mvfderiv_comp_apply
    (hf x) v
  have hderiv : mvfderiv I (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) x v =
      A (f x) (mvfderiv I q x v) +
        mvfderiv J (fun y => A y (q x)) (f x) (mfderiv I J f x v) := by
    rw [mvfderiv_congr_germ hc]
    exact hd.trans (congrArg (fun w => A (f x) (mvfderiv I q x v) + w)
      (hdconst.symm.trans hchain))
  have hconn := (LeviCivita h).connectionForm_coordChange e e₀ he h₀
    (mfderiv I J f x v) (q x)
  rw [hderiv]
  dsimp only [alongMap]
  rw [← tangent_coordChange_apply e₀ e h₀ he, map_add]
  change A (f x) (mvfderiv I q x v) +
      A (f x) ((LeviCivita h).connectionForm e₀ (f x) (mfderiv I J f x v) (q x)) = _
  change A (f x) ((LeviCivita h).connectionForm e₀ (f x)
      (mfderiv I J f x v) (q x)) =
    mvfderiv J (fun y => A y (q x)) (f x) (mfderiv I J f x v) +
      (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v) (A (f x) (q x)) at hconn
  rw [hconn, hcx]
  abel


omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space N] [BoundarylessManifold J N] in
/-- Nonnegativity of the actual half-real energy, including empty tangent sums. -/
theorem energy_nonneg (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) : 0 ≤ energy g h f x := by
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg h _ _)

omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Nonnegativity of the actual squared covariant Hessian norm. -/
theorem jetEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) : 0 ≤ jetEnergy g h f x := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg h _ _

omit [T2Space M] [BoundarylessManifold I M] in
/-- The native upper target curvature bound contracts to the coefficient-four
half-real-energy estimate, without a rank or positivity premise on the map. -/
theorem targetCurvature_le (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (κ : ℝ)
    (hκ : TargetCurvatureBound h κ) (x : M) :
    targetCurvature g h f x ≤ 4 * κ * (energy g h f x)^2 := by
  let a := fun i => h.inner (f x) (mfderiv I J f x (frame g x i))
    (mfderiv I J f x (frame g x i))
  calc
    targetCurvature g h f x ≤ ∑ i, ∑ j, κ * a i * a j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hκ.2 (f x) _ _
    _ = κ * (∑ i, a i)^2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_assoc]
    _ = 4 * κ * (energy g h f x)^2 := by unfold energy; dsimp [a]; ring

/-- A fixed compact target supplies its actual upper curvature constant.
The zero-dimensional target is handled before the positive-dimensional bound. -/
theorem exists_targetCurvatureBound [CompactSpace N] [J.Boundaryless]
    (h : SmoothRiemannianMetric J N) : ∃ κ : ℝ, TargetCurvatureBound h κ := by
  classical
  by_cases hn : Module.finrank ℝ F = 0
  · have : Subsingleton F := Module.finrank_zero_iff.mp hn
    refine ⟨0, le_rfl, ?_⟩
    intro y v w
    have hv : v = 0 := (tangentSpaceModelContinuousLinearEquiv (I := J) y).injective
      (Subsingleton.elim _ _)
    have hz : h.inner y (riemannOp (LeviCivita h) y v w w) v = 0 :=
      (congrArg (h.inner y (riemannOp (LeviCivita h) y v w w)) hv).trans (map_zero _)
    simp only [zero_mul]
    exact le_of_eq hz
  · let : NeZero (Module.finrank ℝ F) := ⟨hn⟩
    obtain ⟨C, hC, hbound⟩ :=
      DifferentialGeometry.Analysis.Elliptic.exists_uniform_riemannOp_LeviCivita_gNorm_bound h
    refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
    intro y v w
    have hv := metric_inner_self_nonneg h y v
    have hw := metric_inner_self_nonneg h y w
    have hc := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq h y
      (riemannOp (LeviCivita h) y v w w) v
    have hb := mul_le_mul_of_nonneg_right (hbound y v w w) hv
    have hs : (Real.sqrt C * h.inner y v v * h.inner y w w)^2 =
        C * h.inner y v v * h.inner y w w * h.inner y w w * h.inner y v v := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC]
      ring
    have hp := mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) hv) hw
    have hsq := hc.trans hb
    rw [← hs] at hsq
    nlinarith


/-- The actual differential expressed in the fixed source and target charts. -/
def mapDifferentialCoords (f : M → N) (x y : M) : E →L[ℝ] F :=
  inTangentCoordinates I J id f (mfderiv I J f) x y

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- The native differentiated coordinate matrix is smooth; it is not a supplied jet. -/
theorem mapDifferentialCoords_contMDiffAt (f : M → N) (hf : ContMDiff I J ∞ f) (x : M) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ (mapDifferentialCoords (I := I) (J := J) f x) x := by
  exact (hf x).mfderiv_const (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- Applying the actual coordinate differential to a vector's source coordinates
recovers the target coordinates of its differential. -/
theorem mapDifferentialCoords_apply (f : M → N) (x y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (w : TangentSpace I y) :
    mapDifferentialCoords (I := I) (J := J) f x y
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y w) =
      (trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt ℝ (f y)
        (mfderiv I J f y w) := by
  dsimp only [mapDifferentialCoords, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    id_eq, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hy]

/-- The extension-free coordinate formula for the actual covariant derivative of df.
All three summands use the original connections and the native derivative. -/
def mapJetCoordinateExpression (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M)
    (v w : TangentSpace I x) : F :=
  let s := trivializationAt E (TangentSpace I) x
  let t := trivializationAt F (TangentSpace J) (f x)
  mvfderiv I (mapDifferentialCoords (I := I) (J := J) f x) x v
      (s.continuousLinearMapAt ℝ x w) +
    (LeviCivita h).connectionForm t (f x) (mfderiv I J f x v)
      (t.continuousLinearMapAt ℝ (f x) (mfderiv I J f x w)) -
    mapDifferentialCoords (I := I) (J := J) f x x
      ((LeviCivita g).connectionForm s x v (s.continuousLinearMapAt ℝ x w))

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The derivatives of the auxiliary source field cancel exactly in the Hessian. -/
theorem mapJetCoordinateExpression_eq (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (Y : ∀ y, TangentSpace I y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle I M))) (x : M) (v : TangentSpace I x) :
    (trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt ℝ (f x)
      (alongMap h f (fun y => mfderiv I J f y (Y y)) x v -
        mfderiv I J f x (LeviCivita g Y x v)) =
      mapJetCoordinateExpression g h f x v (Y x) := by
  let s := trivializationAt E (TangentSpace I) x
  let t := trivializationAt F (TangentSpace J) (f x)
  let A := mapDifferentialCoords (I := I) (J := J) f x
  let q : M → E := fun y => s.continuousLinearMapAt ℝ y (Y y)
  have hs : x ∈ s.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hq : MDifferentiableAt I 𝓘(ℝ, E) q x :=
    alongMap_coords_differentiable id Y x (hY.mdifferentiable (by simp) x)
  have hA : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] F) A x :=
    (mapDifferentialCoords_contMDiffAt f hf x).mdifferentiableAt (by simp)
  have heq : (fun y => t.continuousLinearMapAt ℝ (f y) (mfderiv I J f y (Y y)))
      =ᶠ[𝓝 x] (fun y => A y (q y)) := by
    filter_upwards [s.open_baseSet.mem_nhds hs] with y hy
    exact (mapDifferentialCoords_apply f x y hy (Y y)).symm
  have hd := congrArg (fun L => L v) (hA.mvfderiv_clm_apply hq)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hd
  have hc := (LeviCivita g).covariant_derivative_coord s hs
    (hY.mdifferentiable (by simp) x) v
  rw [map_sub, alongMap_coord_at, mvfderiv_congr_germ heq, hd]
  rw [← mapDifferentialCoords_apply f x x hs (LeviCivita g Y x v), hc, map_add]
  change A x (mvfderiv I q x v) + mvfderiv I A x v (q x) + _ -
    (A x (mvfderiv I q x v) + A x _) = _
  dsimp only [mapJetCoordinateExpression]
  abel


omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The actual Hessian agrees with its extension-free coordinate expression. -/
theorem mapJet_coord (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : ContMDiff I J ∞ f) (x : M) (v w : TangentSpace I x) :
    (trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt ℝ (f x)
      (mapJet g h f x v w) = mapJetCoordinateExpression g h f x v w := by
  have hcoord := mapJetCoordinateExpression_eq g h f hf
    (smoothExtensionTangent (I := I) x w) (smoothExtensionTangent_contMDiff x w) x v
  simpa only [mapJet, smoothExtensionTangent_eq] using hcoord

omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The actual covariant Hessian is independent of every smooth auxiliary extension. -/
theorem mapJet_eq_extension (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (Y : ∀ y, TangentSpace I y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle I M))) (x : M) (v : TangentSpace I x) :
    mapJet g h f x v (Y x) = alongMap h f (fun y => mfderiv I J f y (Y y)) x v -
      mfderiv I J f x (LeviCivita g Y x v) := by
  let t := trivializationAt F (TangentSpace J) (f x)
  have ht : f x ∈ t.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have heq := (mapJet_coord g h f hf x v (Y x)).trans
    (mapJetCoordinateExpression_eq g h f hf Y hY x v).symm
  have heq' := congrArg (t.symmL ℝ (f x)) heq
  simpa only [t, Trivialization.symmL_continuousLinearMapAt _
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x))] using heq' 

/-- The Hessian's continuous bilinear map is constructed from the actual
coordinate derivative and the two native connection forms. -/
def mapJetBilinear (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (f x) :=
  let s := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
  let t := (trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt ℝ (f x)
  let A := mapDifferentialCoords (I := I) (J := J) f x
  let df := mfderiv I J f x
  let Γs := (LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) x) x
  let Γt := (LeviCivita h).connectionForm (trivializationAt F (TangentSpace J) (f x)) (f x)
  let first := ((ContinuousLinearMap.compL ℝ (TangentSpace I x) E F).flip s).comp
    (mvfderiv I A x)
  let second := ((ContinuousLinearMap.compL ℝ (TangentSpace I x) F F).flip (t.comp df)).comp
    (Γt.comp df)
  let third := (ContinuousLinearMap.compL ℝ (TangentSpace I x) E F (A x)).comp
    (((ContinuousLinearMap.compL ℝ (TangentSpace I x) E E).flip s).comp Γs)
  (ContinuousLinearMap.compL ℝ (TangentSpace I x) F (TangentSpace J (f x))
    ((trivializationAt F (TangentSpace J) (f x)).symmL ℝ (f x))).comp (first + second - third)

omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The produced bilinear map realizes precisely the original native map Hessian. -/
theorem mapJetBilinear_apply (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (v w : TangentSpace I x) : mapJetBilinear g h f x v w = mapJet g h f x v w := by
  change (trivializationAt F (TangentSpace J) (f x)).symmL ℝ (f x)
    (mapJetCoordinateExpression g h f x v w) = _
  rw [← mapJet_coord g h f hf]
  exact Trivialization.symmL_continuousLinearMapAt _
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x)) _


omit [T2Space M] [BoundarylessManifold I M] in
/-- Orthogonality and J²=-1 force the actual metric pairing with J to be skew. -/
theorem ParallelComplexStructure.skew (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (x : M) (v w : TangentSpace I x) :
    g.inner x (JM.field x w) v = -g.inner x (JM.field x v) w := by
  have h := JM.isometry x v (JM.field x w)
  rw [JM.square, map_neg] at h
  rw [g.symm x (JM.field x w) v]
  exact h.symm

/-- The actual continuous alternating fundamental form of the primitive Hermitian geometry. -/
def fundamentalForm (g : SmoothRiemannianMetric I M) (JM : ParallelComplexStructure g)
    (x : M) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x)
      (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp ((g.inner x).comp (JM.field x)))

omit [T2Space M] [BoundarylessManifold I M] in
/-- The constructed form has exactly the metric-J normalization. -/
theorem fundamentalForm_apply (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (x : M) (v w : TangentSpace I x) :
    fundamentalForm g JM x ![v,w] = g.inner x (JM.field x v) w := by
  simp only [fundamentalForm, Nat.reduceAdd, one_div, Fin.isValue,
    ContinuousAlternatingMap.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Int.reduceNeg,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Fin.removeNth, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, pow_zero, Matrix.cons_val_zero, Fin.zero_succAbove, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, Nat.mod_succ, pow_one, ne_eq,
    one_ne_zero, not_false_eq_true, Fin.succAbove_ne_zero_zero, neg_mul, smul_eq_mul]
  rw [JM.skew]
  ring

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Half the real trace of the actual pulled-back target fundamental form is S. -/
theorem fundamentalForm_trace (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N)
    (hf : IsHolomorphicFor g h JM JN f) (x : M) :
    (1 / 2 : ℝ) * ∑ i, fundamentalForm h JN (f x)
      ![mfderiv I J f x (frame g x i), mfderiv I J f x (JM.field x (frame g x i))] =
      energy g h f x := by
  unfold energy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [fundamentalForm_apply, hf.2, JN.isometry]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The chart-defined derivative is the native connector applied to the actual
manifold differential of the section's total-space map. -/
theorem alongMap_eq_connector (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ x, TangentSpace J (f x)) (x : M)
    (hZ : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x)
    (v : TangentSpace I x) :
    alongMap h f Z x v =
      (LeviCivita h).connector (⟨f x, Z x⟩ : TangentBundle J N)
        (mfderiv I (J.prod 𝓘(ℝ, F))
          (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x v) := by
  symm
  exact (LeviCivita h).connector_mfderiv_eq
    (trivializationAt F (TangentSpace J) (f x))
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x)) hZ v

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Covariant differentiation along a smooth source field preserves the
smoothness of an actual section along the map. -/
theorem alongMap_contMDiff (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ x, TangentSpace J (f x))
    (hZ : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)))
    (X : ∀ x, TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨f x, alongMap h f Z x (X x)⟩ : TangentBundle J N)) := by
  have hc := (LeviCivita h).contMDiff_connector (LeviCivita_isContMDiff h)
  have ht := hZ.contMDiff_tangentMap (m := ∞) (by simp)
  have hd := hc.comp (ht.comp hX)
  convert hd using 1
  funext x
  exact congrArg (fun z : TangentSpace J (f x) =>
    (⟨f x, z⟩ : TangentBundle J N))
    (alongMap_eq_connector h f Z x (hZ.mdifferentiable (by simp) x) (X x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] in
/-- Metric compatibility along an arbitrary smooth base map, with the original
physical target metric and its Levi-Civita connection. -/
theorem alongMap_metric_inner (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z W : ∀ x, TangentSpace J (f x)) (x : M)
    (hZ : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x)
    (hW : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y => (⟨f y, W y⟩ : TangentBundle J N)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => h.inner (f y) (Z y) (W y)) x v =
      h.inner (f x) (alongMap h f Z x v) (W x) +
      h.inner (f x) (Z x) (alongMap h f W x v) := by
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨h.toRiemannianMetric⟩
  let targetNorm : ∀ y : N, NormedAddCommGroup (TangentSpace J y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      y
  let : ∀ y : N, SeminormedAddCommGroup (TangentSpace J y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let : ∀ y : N, InnerProductSpace ℝ (TangentSpace J y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle J 1 F (TangentSpace J : N → Type _) :=
    ⟨h.inner, h.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hc : @CovariantDerivative.IsMetricCompatible F _ _ K _ J N _ _ F _ _
      (TangentSpace J : N → Type _) _ targetNorm _ _ (LeviCivita h) _ _ _ _ := by
    apply (CovariantDerivative.isMetricCompatible_iff _).mpr
    intro y Y σ τ _ hσ hτ
    exact (LeviCivita_isMetricCompatible h).apply hσ hτ (Y y)
  have hd := hc.mvfderiv_inner hZ hW v
  change mvfderiv I (fun y => h.inner (f y) (Z y) (W y)) x v =
    h.inner (f x) ((LeviCivita h).connector (⟨f x, Z x⟩ : TangentBundle J N)
      (mfderiv I (J.prod 𝓘(ℝ, F))
        (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x v)) (W x) +
    h.inner (f x) (Z x) ((LeviCivita h).connector (⟨f x, W x⟩ : TangentBundle J N)
      (mfderiv I (J.prod 𝓘(ℝ, F))
        (fun y => (⟨f y, W y⟩ : TangentBundle J N)) x v)) at hd
  simpa only [← alongMap_eq_connector h f Z x hZ v,
    ← alongMap_eq_connector h f W x hW v] using hd

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- The actual differential maps a smooth vector field to a smooth section along f. -/
theorem mapDifferential_contMDiff (f : M → N) (hf : ContMDiff I J ∞ f)
    (Y : ∀ x, TangentSpace I x)
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨f x, mfderiv I J f x (Y x)⟩ : TangentBundle J N)) :=
  (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hY

/-- Applying the actual bilinear Hessian to two smooth fields gives a smooth
section along f; no smoothness of an independently supplied jet is assumed. -/
theorem mapJet_contMDiff (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (X Y : ∀ x, TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨f x, mapJet g h f x (X x) (Y x)⟩ : TangentBundle J N)) := by
  have hDY := alongMap_contMDiff h f _ (mapDifferential_contMDiff f hf Y hY) X hX
  have hLC : ContMDiff I I.tangent ∞
      (fun x => (⟨x, LeviCivita g Y x (X x)⟩ : TangentBundle I M)) := by
    simpa only [alongMap_id g Y hY, id_eq] using alongMap_contMDiff g id Y hY X hX
  have hA := mapDifferential_contMDiff f hf _ hLC
  have hneg := (contMDiff_const (c := (-1 : ℝ))).smul_bundle hA
  have hsub := hDY.add_bundle hneg
  convert hsub using 1
  funext x
  congr 1
  rw [mapJet_eq_extension g h f hf Y hY]
  simp only [neg_one_smul, sub_eq_add_neg]

open DifferentialGeometry.Tensor0SBundle in
/-- The genuine pullback of the target metric as a native covariant two-tensor. -/
def mapMetricTensor (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) :
    Tensor0SSpace 2 I x :=
  (metricTensor0S h (f x)).compContinuousLinearMap (fun _ => mfderiv I J f x)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  [T2Space N] [BoundarylessManifold J N] in
/-- Evaluation of the actual pullback tensor has the physical target pairing. -/
@[simp] theorem mapMetricTensor_apply (h : SmoothRiemannianMetric J N) (f : M → N)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    mapMetricTensor h f x v = h.inner (f x) (mfderiv I J f x (v 0))
      (mfderiv I J f x (v 1)) := by
  change metricTensor0S h (f x) (fun i => mfderiv I J f x (v i)) = _
  rw [metricTensor0S_apply]

omit [T2Space M] [BoundarylessManifold I M] in
/-- The selected native frame is orthonormal, including the empty frame case. -/
theorem frame_orthonormal (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner x (frame g x i) (frame g x j) = if i = j then 1 else 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact smoothOrthoFrame_orthonormal_at_center g x i j

open DifferentialGeometry.Tensor0SBundle in
omit [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The original energy is half the actual metric trace, not a new energy definition. -/
theorem energy_eq_metricTrace (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) :
    energy g h f x = (1 / 2 : ℝ) * metricTracePair0SAt g (mapMetricTensor h f x) := by
  classical
  let basis := smoothOrthoFrameBasis g x
  have hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    simpa only [basis, smoothOrthoFrameBasis_apply, frame] using frame_orthonormal g x i j
  rw [metricTracePair0SAt_eq_sum_basis g basis _ (metricInverseInBasis_of_orthonormal g basis hON)]
  simp [energy, mapMetricTensor_apply, identityInvMetric, diagonalInvMetric, vec2, basis, frame]

open DifferentialGeometry.Tensor0SBundle in
/-- The actual source Ricci bilinear form packaged as a native two-tensor. -/
def sourceRicciTensor (g : SmoothRiemannianMetric I M) (x : M) : Tensor0SSpace 2 I x :=
  (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
    (ricciTensor g x)).uncurryLeft

/-- Evaluation agrees with the original Ricci bilinear form in every tangent slot. -/
@[simp] theorem sourceRicciTensor_apply (g : SmoothRiemannianMetric I M)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    sourceRicciTensor g x v = ricciTensorBilin g x (v 0) (v 1) := by
  change ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm
    (ricciTensor g x (v 0))) (fun i : Fin 1 => v i.succ) = _
  have ht : (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 := by
    funext i
    fin_cases i
    rfl
  rw [ht]
  rfl

open DifferentialGeometry.Tensor0SBundle in
omit [T2Space N] [BoundarylessManifold J N] in
/-- The native tensor pairing is the exact source-Ricci contraction used by S. -/
theorem sourceRicci_eq_inner0S (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) :
    sourceRicci g h f x = inner0S g x 2 (sourceRicciTensor g x) (mapMetricTensor h f x) := by
  classical
  let basis := smoothOrthoFrameBasis g x
  have hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    simpa only [basis, smoothOrthoFrameBasis_apply, frame] using frame_orthonormal g x i j
  rw [inner0S_two_eq_coord g x basis _ (metricInverseInBasis_of_orthonormal g basis hON)]
  simp [identityInvMetric, diagonalInvMetric, sourceRicci, basis, frame]

open DifferentialGeometry.Tensor0SBundle in
omit [T2Space N] [BoundarylessManifold J N] in
/-- Ricci flow differentiates the actual complex-trace energy with coefficient one.
No holomorphicity or positive-rank hypothesis is needed for this time identity. -/
theorem hasDerivAt_energy (g : ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) (t : ℝ)
    (hg : ∀ v w, HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensorBilin (g t) x v w) t) :
    HasDerivAt (fun s => energy (g s) h f x) (sourceRicci (g t) h f x) t := by
  have hd := hasDerivAt_metricTracePair0SAt_const g
    ((-2 : ℝ) • sourceRicciTensor (g t) x) (mapMetricTensor h f x)
    (fun v w => by simpa [Tensor0SSpace.smul_apply, vec2] using hg v w)
  have hh := hd.const_mul (1 / 2 : ℝ)
  simp only [← energy_eq_metricTrace] at hh
  convert hh using 1
  rw [sourceRicci_eq_inner0S]
  simp only [inner0S, MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

open DifferentialGeometry.Tensor0SBundle in
omit [T2Space M] [BoundarylessManifold I M] in
/-- The inverse of the original chart Gram matrix is the native inverse metric
in exactly that chart basis, without a positive-dimension restriction. -/
theorem chartGramMatrix_inv_eq_basisInvMetric (g : SmoothRiemannianMetric I M) (x : M) :
    (chartGramMatrix g x x)⁻¹ =
      basisInvMetric g x
        (chartBasisFamily x (mem_baseSet_trivializationAt E (TangentSpace I) x)) := by
  classical
  let basis := chartBasisFamily (I := I) x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  apply Matrix.inv_eq_left_inv
  ext i j
  change (∑ k, basisInvMetric g x basis i k * chartGramMatrix g x x k j) =
    (1 : Matrix _ _ ℝ) i j
  simpa only [chartGramMatrix_apply, Matrix.one_apply, basis, chartBasisFamily_apply]
    using (basisInvMetric_isInverse g x basis i j).1

open DifferentialGeometry.Tensor0SBundle in
/-- The actual chart inverse has the Ricci-flow derivative 2 G⁻¹ Ric G⁻¹.
The chart basis is fixed in time, as in the original contract. -/
theorem hasDerivAt_chartGramMatrix_inv (g : ℝ → SmoothRiemannianMetric I M)
    (x : M) (t : ℝ)
    (hg : ∀ v w, HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensorBilin (g t) x v w) t)
    (i j : Fin (Module.finrank ℝ E)) :
    HasDerivAt (fun s => ((chartGramMatrix (g s) x x)⁻¹) i j)
      ((2 : ℝ) * (((chartGramMatrix (g t) x x)⁻¹ * chartRicci (g t) x *
        (chartGramMatrix (g t) x x)⁻¹) i j)) t := by
  classical
  let basis := chartBasisFamily (I := I) x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hd := DifferentialGeometry.Geometry.Metric.basisInvMetric_hasDerivWithinAt g x basis
    (fun a b => -2 * ricciTensorBilin (g t) x (basis a) (basis b)) Set.univ t
    (fun a b => (hg (basis a) (basis b)).hasDerivWithinAt) i j
  have hh := hd.hasDerivAt (by simp)
  simp only [chartGramMatrix_inv_eq_basisInvMetric]
  apply hh.congr_deriv
  change -(∑ a, ∑ b, basisInvMetric (g t) x basis i a *
    (-2 * ricciTensorBilin (g t) x (basis a) (basis b)) *
    basisInvMetric (g t) x basis b j) =
    2 * (∑ b, (∑ a, basisInvMetric (g t) x basis i a * chartRicci (g t) x a b) *
      basisInvMetric (g t) x basis b j)
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [chartRicci, basis, chartBasisFamily_apply]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
/-- Postcomposition by an actual continuous real linear functional commutes with
an existing native differential. -/
private theorem mvfderiv_linear_comp (ψ : M → F) (x : M)
    (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ x) (ℓ : F →L[ℝ] ℝ)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => ℓ (ψ y)) x v = ℓ (mvfderiv I ψ x v) := by
  have hh := (ℓ.contMDiffAt (n := 1) (x := ψ x)).mdifferentiableAt (by simp)
  have hd := hh.mvfderiv_comp_apply hψ v
  simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using hd

omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
/-- The vector-valued commutator follows from the native scalar Lie-bracket
identity by separating continuous linear functionals. -/
private theorem vector_mvfderiv_apply_mlieBracket
    (ψ : M → F) (x : M) (hψ : ContMDiffAt I 𝓘(ℝ, F) ∞ ψ x)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)))
    (hDX : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I ψ y (X y)) x)
    (hDY : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I ψ y (Y y)) x) :
    mvfderiv I ψ x (VectorField.mlieBracket I X Y x) =
      mvfderiv I (fun y => mvfderiv I ψ y (Y y)) x (X x) -
      mvfderiv I (fun y => mvfderiv I ψ y (X y)) x (Y x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro ℓ
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, F) ψ y := by
    have hh := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by norm_num)).mp
      (hψ.of_le (by simp))
    filter_upwards [hh] with y hy
    exact hy.mdifferentiableAt (by norm_num)
  have hYeq : (fun y => mvfderiv I (fun z => ℓ (ψ z)) y (Y y)) =ᶠ[𝓝 x]
      (fun y => ℓ (mvfderiv I ψ y (Y y))) := by
    filter_upwards [hnear] with y hy
    exact mvfderiv_linear_comp ψ y hy ℓ (Y y)
  have hXeq : (fun y => mvfderiv I (fun z => ℓ (ψ z)) y (X y)) =ᶠ[𝓝 x]
      (fun y => ℓ (mvfderiv I ψ y (X y))) := by
    filter_upwards [hnear] with y hy
    exact mvfderiv_linear_comp ψ y hy ℓ (X y)
  have hc := DifferentialGeometry.mvfderiv_apply_mlieBracket X Y (fun y => ℓ (ψ y)) x
    (hX.contMDiffAt.of_le (by simp [minSmoothness_of_isRCLikeNormedField]))
    (hY.contMDiffAt.of_le (by simp [minSmoothness_of_isRCLikeNormedField]))
    ((ℓ.contMDiffAt.comp x hψ).of_le (by simp [minSmoothness_of_isRCLikeNormedField]))
  rw [mvfderiv_linear_comp ψ x (hψ.mdifferentiableAt (by simp)) ℓ,
    mvfderiv_congr_germ hYeq, mvfderiv_congr_germ hXeq,
    mvfderiv_linear_comp _ x hDY ℓ, mvfderiv_linear_comp _ x hDX ℓ] at hc
  simpa only [map_sub] using hc

/-- Torsion-freeness in the actual native centered chart, with no global
boundaryless-model hypothesis. -/
theorem connectionForm_leviCivita_symm (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    (LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) x) x v
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w) =
      (LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) x) x w
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v) := by
  rw [connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x),
    connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x)]
  exact DifferentialGeometry.Geometry.Riemannian.Geodesic.chartChristoffelContraction_symm g x _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- The target chart components of df are the actual derivative of that chart
composed with f, at every point of its original source. -/
theorem map_chart_differential (f : M → N) (p : N) (y : M)
    (hf : MDifferentiableAt I J f y) (hy : f y ∈ (chartAt K p).source)
    (v : TangentSpace I y) :
    (trivializationAt F (TangentSpace J) p).continuousLinearMapAt ℝ (f y)
      (mfderiv I J f y v) = mvfderiv I (fun z => extChartAt J p (f z)) y v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := J) hy]
  have hc := (contMDiffAt_extChartAt' (I := J) (n := 1) hy).mdifferentiableAt (by simp)
  change (mfderiv J 𝓘(ℝ, F) (extChartAt J p) (f y)) (mfderiv I J f y v) =
    (mfderiv I 𝓘(ℝ, F) ((extChartAt J p) ∘ f) y) v
  rw [mfderiv_comp y hc hf]
  rfl

/-- Symmetry of the actual map Hessian, derived from the scalar native
commutator and torsion-freeness of the two original Levi-Civita connections. -/
theorem mapJet_symm (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (v w : TangentSpace I x) : mapJet g h f x v w = mapJet g h f x w v := by
  let X := smoothExtensionTangent (I := I) x v
  let Y := smoothExtensionTangent (I := I) x w
  have hX := smoothExtensionTangent_contMDiff (I := I) x v
  have hY := smoothExtensionTangent_contMDiff (I := I) x w
  have hXx : X x = v := smoothExtensionTangent_eq x v
  have hYx : Y x = w := smoothExtensionTangent_eq x w
  let e := trivializationAt F (TangentSpace J) (f x)
  let ψ : M → F := fun y => extChartAt J (f x) (f y)
  have hψ : ContMDiffAt I 𝓘(ℝ, F) ∞ ψ x :=
    contMDiffAt_extChartAt.comp x (hf x)
  have hrep (Z : ∀ y, TangentSpace I y) :
      (fun y => e.continuousLinearMapAt ℝ (f y) (mfderiv I J f y (Z y))) =ᶠ[𝓝 x]
        (fun y => mvfderiv I ψ y (Z y)) := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt K (f x)).open_source.mem_nhds (mem_chart_source K (f x)))] with y hy
    exact map_chart_differential f (f x) y (hf.mdifferentiable (by simp) y) hy (Z y)
  have hdX : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I ψ y (X y)) x :=
    (alongMap_coords_differentiable f _ x
      ((mapDifferential_contMDiff f hf X hX).mdifferentiable (by simp) x)).congr_of_eventuallyEq
        (hrep X).symm
  have hdY : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I ψ y (Y y)) x :=
    (alongMap_coords_differentiable f _ x
      ((mapDifferential_contMDiff f hf Y hY).mdifferentiable (by simp) x)).congr_of_eventuallyEq
        (hrep Y).symm
  have hcomm := vector_mvfderiv_apply_mlieBracket ψ x hψ X Y hX hY hdX hdY
  have hbr := (CovariantDerivative.torsion_eq_zero_iff (cov := LeviCivita g)).mp
    (LeviCivita_torsion_eq_zero g) (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have hcorr := congrArg (mvfderiv I ψ x) hbr
  rw [map_sub] at hcorr
  have hpair (a : TangentSpace I x) :
      e.continuousLinearMapAt ℝ (f x) (mfderiv I J f x a) = mvfderiv I ψ x a :=
    map_chart_differential f (f x) x (hf.mdifferentiable (by simp) x)
      (mem_chart_source K (f x)) a
  have hcov : e.continuousLinearMapAt ℝ (f x) (mapJet g h f x v w) =
      e.continuousLinearMapAt ℝ (f x) (mapJet g h f x w v) := by
    rw [← hXx, ← hYx, mapJet_eq_extension g h f hf Y hY,
      mapJet_eq_extension g h f hf X hX, map_sub, map_sub,
      alongMap_coord_at, alongMap_coord_at]
    rw [mvfderiv_congr_germ (hrep Y), mvfderiv_congr_germ (hrep X)]
    have hΓ := connectionForm_leviCivita_symm h (f x)
      (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
    dsimp only [e] at *
    simp only [hpair] at hΓ ⊢
    rw [hΓ]
    rw [← hcorr] at hcomm
    have hab := hcomm.symm
    apply (sub_eq_zero.mp)
    calc
      _ = (mvfderiv I (fun y => mvfderiv I ψ y (Y y)) x (X x) -
        mvfderiv I (fun y => mvfderiv I ψ y (X y)) x (Y x)) -
        (mvfderiv I ψ x (LeviCivita g Y x (X x)) -
          mvfderiv I ψ x (LeviCivita g X x (Y x))) := by abel
      _ = 0 := sub_eq_zero.mpr hab
  have hh := congrArg (e.symmL ℝ (f x)) hcov
  simpa only [e, Trivialization.symmL_continuousLinearMapAt _
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x))] using hh

/-- Coordinates of the original parallel complex structure in one fixed native chart. -/
def ParallelComplexStructure.coordinates (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (p y : M) : E →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) p
  (e.continuousLinearMapAt ℝ y).comp ((JM.field y).comp (e.symmL ℝ y))

omit [T2Space M] [BoundarylessManifold I M] in
/-- The native coordinate endomorphism acts on precisely the original fibre coordinates. -/
theorem ParallelComplexStructure.coordinates_apply (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (p y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : TangentSpace I y) :
    JM.coordinates g p y ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y v) =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y (JM.field y v) := by
  dsimp only [ParallelComplexStructure.coordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hy]

omit [T2Space M] [BoundarylessManifold I M] in
/-- Smoothness of the coordinate matrix is derived from the actual smooth bundle map. -/
theorem ParallelComplexStructure.coordinates_contMDiffAt (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (p : M) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (JM.coordinates g p) p := by
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  apply contMDiffAt_clm_of_pointwise
  intro z
  have hσ : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, e.symmL ℝ y z⟩ : TangentBundle I M)) p := by
    rw [e.contMDiffAt_section_iff hp]
    apply (contMDiffAt_const (c := z)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hp] with y hy
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact e.continuousLinearMapAt_symmL hy z
  have hJσ := JM.smooth.contMDiffAt.comp p hσ
  have hc := contMDiffAt_totalSpace.mp hJσ
  apply hc.2.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (JM.field y (e.symmL ℝ y z))

omit [BoundarylessManifold I M] in
/-- Parallelism on actual target sections gives the coordinate covariant derivative
identity for every tangent direction and every vector; no pulled-back conclusion is supplied. -/
theorem ParallelComplexStructure.coordinates_parallel (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (p : M) (v : TangentSpace I p) (z : E) :
    mvfderiv I (JM.coordinates g p) p v z +
      (LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) p) p v
        (JM.coordinates g p p z) =
      JM.coordinates g p p
        ((LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) p) p v z) := by
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  let Y := smoothExtensionTangent (I := I) p (e.symmL ℝ p z)
  have hY := smoothExtensionTangent_contMDiff (I := I) p (e.symmL ℝ p z)
  let Q := JM.coordinates g p
  let q : M → E := fun y => e.continuousLinearMapAt ℝ y (Y y)
  have hq : MDifferentiableAt I 𝓘(ℝ, E) q p :=
    alongMap_coords_differentiable id Y p (hY.mdifferentiable (by simp) p)
  have hQ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) Q p :=
    (JM.coordinates_contMDiffAt g p).mdifferentiableAt (by simp)
  have hqp : q p = z := by
    dsimp only [q, Y]
    rw [smoothExtensionTangent_eq, e.continuousLinearMapAt_symmL hp]
  have hnear : (fun y => e.continuousLinearMapAt ℝ y (JM.field y (Y y))) =ᶠ[𝓝 p]
      (fun y => Q y (q y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hp] with y hy
    exact (JM.coordinates_apply g p y hy (Y y)).symm
  have hd := congrArg (fun L => L v) (hQ.mvfderiv_clm_apply hq)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hd
  have hJY := JM.smooth.comp hY
  have hc := (LeviCivita g).covariant_derivative_coord e hp
    (hJY.mdifferentiable (by simp) p) v
  rw [JM.parallel Y hY p v, ← JM.coordinates_apply g p p hp] at hc
  have hYc := (LeviCivita g).covariant_derivative_coord e hp
    (hY.mdifferentiable (by simp) p) v
  rw [hYc, mvfderiv_congr_germ hnear, hd,
    ← JM.coordinates_apply g p p hp (Y p)] at hc
  change Q p (mvfderiv I q p v + (LeviCivita g).connectionForm e p v (q p)) =
    Q p (mvfderiv I q p v) + mvfderiv I Q p v (q p) +
      (LeviCivita g).connectionForm e p v (Q p (q p)) at hc
  rw [map_add, add_assoc] at hc
  have hh := (add_left_cancel hc).symm
  simpa only [hqp, Q, e] using hh

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [BoundarylessManifold J N] in
/-- Parallelism of the original complex structure is preserved along every
actual differentiable base map, including rank-losing maps. -/
theorem alongMap_parallel_complex (h : SmoothRiemannianMetric J N)
    (JN : ParallelComplexStructure h) (f : M → N) (x : M)
    (hf : MDifferentiableAt I J f x) (Z : ∀ y, TangentSpace J (f y))
    (hZ : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x) (v : TangentSpace I x) :
    alongMap h f (fun y => JN.field (f y) (Z y)) x v =
      JN.field (f x) (alongMap h f Z x v) := by
  let e := trivializationAt F (TangentSpace J) (f x)
  have hp : f x ∈ e.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  let Q := JN.coordinates h (f x)
  let q : M → F := fun y => e.continuousLinearMapAt ℝ (f y) (Z y)
  have hq : MDifferentiableAt I 𝓘(ℝ, F) q x := alongMap_coords_differentiable f Z x hZ
  have hQ : MDifferentiableAt J 𝓘(ℝ, F →L[ℝ] F) Q (f x) :=
    (JN.coordinates_contMDiffAt h (f x)).mdifferentiableAt (by simp)
  have hnear : (fun y => e.continuousLinearMapAt ℝ (f y) (JN.field (f y) (Z y))) =ᶠ[𝓝 x]
      (fun y => Q (f y) (q y)) := by
    filter_upwards [hf.continuousAt (e.open_baseSet.mem_nhds hp)] with y hy
    exact (JN.coordinates_apply h (f x) (f y) hy (Z y)).symm
  have hd := congrArg (fun L => L v) ((hQ.comp x hf).mvfderiv_clm_apply hq)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hd
  simp only [Function.comp_def] at hd
  have hchain := congrArg (fun L => L v) (hQ.mvfderiv_comp hf)
  have hpar := JN.coordinates_parallel h (f x) (mfderiv I J f x v) (q x)
  have he : e.continuousLinearMapAt ℝ (f x)
        (alongMap h f (fun y => JN.field (f y) (Z y)) x v) =
      e.continuousLinearMapAt ℝ (f x) (JN.field (f x) (alongMap h f Z x v)) := by
    rw [alongMap_coord_at,
      ← JN.coordinates_apply h (f x) (f x) hp (alongMap h f Z x v),
      alongMap_coord_at, mvfderiv_congr_germ hnear, hd]
    rw [← JN.coordinates_apply h (f x) (f x) hp (Z x)]
    change Q (f x) (mvfderiv I q x v) + mvfderiv I (Q ∘ f) x v (q x) +
      (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v) (Q (f x) (q x)) =
        Q (f x) (mvfderiv I q x v +
          (LeviCivita h).connectionForm e (f x) (mfderiv I J f x v) (q x))
    rw [hchain, ContinuousLinearMap.comp_apply, map_add, add_assoc]
    exact congrArg (fun z => Q (f x) (mvfderiv I q x v) + z) hpar
  have hh := congrArg (e.symmL ℝ (f x)) he
  simpa only [e, Trivialization.symmL_continuousLinearMapAt _ hp] using hh

omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
/-- The produced covariant Hessian of a holomorphic map is complex linear in
its second source slot, for the actual parallel source and target structures. -/
theorem mapJet_complex_linear (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N)
    (hf : IsHolomorphicFor g h JM JN f) (x : M) (v w : TangentSpace I x) :
    mapJet g h f x v (JM.field x w) = JN.field (f x) (mapJet g h f x v w) := by
  let Y := smoothExtensionTangent (I := I) x w
  have hY := smoothExtensionTangent_contMDiff (I := I) x w
  have hYx : Y x = w := smoothExtensionTangent_eq x w
  have hJY := JM.smooth.comp hY
  rw [← hYx, mapJet_eq_extension g h f hf.1 (fun y => JM.field y (Y y)) hJY,
    mapJet_eq_extension g h f hf.1 Y hY]
  have hfun : (fun y => mfderiv I J f y (JM.field y (Y y))) =
      (fun y => JN.field (f y) (mfderiv I J f y (Y y))) := funext (fun y => hf.2 y (Y y))
  rw [hfun, alongMap_parallel_complex h JN f x (hf.1.mdifferentiable (by simp) x) _
    ((mapDifferential_contMDiff f hf.1 Y hY).mdifferentiable (by simp) x),
    JM.parallel Y hY, hf.2, map_sub]

omit [T2Space M] [BoundarylessManifold I M] in
/-- The original complex structure is an invertible real linear map, including
zero-dimensional fibres. -/
def ParallelComplexStructure.linearEquiv (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (x : M) : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x where
  toFun := JM.field x
  invFun := fun v => -JM.field x v
  left_inv v := by change -(JM.field x (JM.field x v)) = v; rw [JM.square, neg_neg]
  right_inv v := by rw [map_neg, JM.square, neg_neg]
  map_add' := (JM.field x).map_add
  map_smul' := (JM.field x).map_smul

open DifferentialGeometry.Tensor0SBundle in
/-- An actual scalar bilinear form as the native two-tensor with the same slots. -/
private def scalarBilinearTensor (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Tensor0SSpace 2 I x :=
  (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
    A).uncurryLeft

omit [T2Space M] [BoundarylessManifold I M] in
private theorem scalarBilinearTensor_apply (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v : Fin 2 → TangentSpace I x) :
    scalarBilinearTensor x A v = A (v 0) (v 1) := by
  change ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm
    (A (v 0))) (fun i : Fin 1 => v i.succ) = _
  have ht : (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 := by
    funext i
    fin_cases i
    rfl
  rw [ht]
  rfl

open DifferentialGeometry.Tensor0SBundle in
omit [T2Space M] [BoundarylessManifold I M] in
/-- Scalar bilinear trace in any actual physical orthonormal basis. -/
private theorem scalar_bilinear_trace (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricTracePair0SAt g (scalarBilinearTensor x A) = ∑ i, A (b i) (b i) := by
  classical
  rw [metricTracePair0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp [identityInvMetric, diagonalInvMetric, scalarBilinearTensor_apply, vec2]

/-- The Hessian changes sign when both its source arguments are rotated by J. -/
theorem mapJet_complex_pair (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N)
    (hf : IsHolomorphicFor g h JM JN f) (x : M) (v w : TangentSpace I x) :
    mapJet g h f x (JM.field x v) (JM.field x w) = -mapJet g h f x v w := by
  rw [mapJet_complex_linear g h JM JN f hf,
    mapJet_symm g h f hf.1 x (JM.field x v) w,
    mapJet_complex_linear g h JM JN f hf, JN.square, mapJet_symm g h f hf.1 x w v]

/-- Holomorphicity forces zero actual tension, by basis invariance of the
physical trace and complex linearity of the produced Hessian. -/
theorem tension_eq_zero (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N)
    (hf : IsHolomorphicFor g h JM JN f) (x : M) : tension g h f x = 0 := by
  classical
  let z := tension g h f x
  let b := smoothOrthoFrameBasis g x
  let c := b.map (JM.linearEquiv g x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    simpa only [b, smoothOrthoFrameBasis_apply, frame] using frame_orthonormal g x i j
  have hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    change g.inner x (JM.field x (b i)) (JM.field x (b j)) = _
    rw [JM.isometry, hb]
  let A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace J (f x)) ℝ
      (h.inner (f x) z)).comp (mapJetBilinear g h f x)
  have hA (v w : TangentSpace I x) : A v w = h.inner (f x) z (mapJet g h f x v w) := by
    dsimp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
    rw [mapJetBilinear_apply g h f hf.1]
  have htrace := (scalar_bilinear_trace g x A b hb).symm.trans
    (scalar_bilinear_trace g x A c hc)
  have hleft : (∑ i, A (b i) (b i)) = h.inner (f x) z z := by
    simp only [hA, b, smoothOrthoFrameBasis_apply]
    exact (map_sum (h.inner (f x) z) _ _).symm
  have hright : (∑ i, A (c i) (c i)) = -h.inner (f x) z z := by
    simp only [hA]
    change (∑ i, h.inner (f x) z (mapJet g h f x (JM.field x (b i))
      (JM.field x (b i)))) = _
    simp only [mapJet_complex_pair g h JM JN f hf, map_neg, Finset.sum_neg_distrib]
    rw [← hleft]
    simp only [hA]
  rw [hleft, hright] at htrace
  have hz : h.inner (f x) z z = 0 := by linarith
  by_contra hn
  exact (h.pos (f x) z hn).ne' hz


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- Smooth sections along one map have a smooth pairing for the actual target metric. -/
theorem alongMap_inner_contMDiff (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z W : ∀ x, TangentSpace J (f x))
    (hZ : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)))
    (hW : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, W y⟩ : TangentBundle J N))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => h.inner (f y) (Z y) (W y)) := by
  have hb : ContMDiff I J ∞ f := fun x => (contMDiffAt_totalSpace.mp (hZ x)).1
  have hh : ContMDiff I (J.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => (⟨f y, h.inner (f y) (Z y) (W y)⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial N ℝ))) :=
    (h.contMDiff.comp hb).clm_bundle_apply₂ hZ hW
  intro x
  have hc := (contMDiffAt_totalSpace.mp (hh x)).2
  rw [Bundle.Trivial.eq_trivialization N ℝ (trivializationAt ℝ (Bundle.Trivial N ℝ) (f x))] at hc
  exact hc

omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space N] [BoundarylessManifold J N] in
/-- Basis independence of the original energy for every actual orthonormal family. -/
theorem energy_eq_orthonormal_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M)
    (b : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    energy g h f x = (1 / 2 : ℝ) * ∑ i,
      h.inner (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b i)) := by
  let df := mfderiv I J f x
  let A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace J (f x)) ℝ).flip df).comp
      ((h.inner (f x)).comp df)
  have hh := (orthonormal_basis_bilin_trace g x A (frame g x) (frame_orthonormal g x)).trans
    (orthonormal_basis_bilin_trace g x A b hb).symm
  exact congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) hh

omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space N] [BoundarylessManifold J N] in
/-- Near a point the literal energy is represented by its smooth local frame;
the frame is fixed at that point before differentiation. -/
theorem energy_eq_local_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) :
    energy g h f =ᶠ[𝓝 x] (fun y => (1 / 2 : ℝ) * ∑ i,
      h.inner (f y) (mfderiv I J f y (smoothOrthoFrame g x i y))
        (mfderiv I J f y (smoothOrthoFrame g x i y))) := by
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with y hy
  apply energy_eq_orthonormal_sum
  intro i j
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact smoothOrthoFrame_orthonormal g x hy i j

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space N] [BoundarylessManifold J N] in
/-- Smoothness of the actual map energy, derived without any rank assumption. -/
theorem energy_contMDiff (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (energy g h f) := by
  classical
  intro x
  have hp (i : Fin (Module.finrank ℝ E)) :
      ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨f y, mfderiv I J f y (smoothOrthoFrame g x i y)⟩ : TangentBundle J N)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact mapDifferential_contMDiff f hf (smoothOrthoFrame g x i) (smoothOrthoFrame_smooth g x i)
  have hi (i : Fin (Module.finrank ℝ E)) := alongMap_inner_contMDiff h f _ _ (hp i) (hp i)
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (1 / 2 : ℝ) * ∑ i,
      h.inner (f y) (mfderiv I J f y (smoothOrthoFrame g x i y))
        (mfderiv I J f y (smoothOrthoFrame g x i y))) x :=
    contMDiffAt_const.mul (ContMDiffAt.sum (fun i _ => (hi i) x))
  exact hs.congr_of_eventuallyEq (energy_eq_local_sum g h f x)

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space N] [BoundarylessManifold J N] in
/-- The rank-safe logarithm is smooth even at zero energy. -/
theorem log_energy_contMDiff (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (1 + energy g h f x)) := by
  intro x
  have hp : 0 < 1 + energy g h f x := by linarith [energy_nonneg g h f x]
  exact (Real.contDiffAt_log.mpr hp.ne').contMDiffAt.comp x
    (contMDiffAt_const.add ((energy_contMDiff g h f hf) x))


omit [T2Space M] [BoundarylessManifold I M] in
/-- Expansion in the original physical orthonormal frame; valid also when it is empty. -/
theorem eq_sum_frame (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    v = ∑ i, g.inner x (frame g x i) v • frame g x i := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hc (i : Fin (Module.finrank ℝ E)) : b.repr v i = g.inner x (b i) v := by
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    have hb (j : Fin (Module.finrank ℝ E)) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
      simpa only [b, smoothOrthoFrameBasis_apply, frame] using frame_orthonormal g x i j
    simp [hb]
  simpa only [hc, b, smoothOrthoFrameBasis_apply, frame] using (b.sum_repr v).symm

omit [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- The derivative of a local orthonormal frame contributes zero to the trace
against the symmetric pullback metric. -/
private theorem frame_correction_sum_eq_zero (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) (v : TangentSpace I x) :
    (∑ i, h.inner (f x) (mfderiv I J f x (LeviCivita g (smoothOrthoFrame g x i) x v))
      (mfderiv I J f x (frame g x i))) = 0 := by
  classical
  let C (i j : Fin (Module.finrank ℝ E)) :=
    g.inner x (frame g x j) (LeviCivita g (smoothOrthoFrame g x i) x v)
  let A (i j : Fin (Module.finrank ℝ E)) :=
    h.inner (f x) (mfderiv I J f x (frame g x j)) (mfderiv I J f x (frame g x i))
  have hC (i j : Fin (Module.finrank ℝ E)) : C i j = -C j i := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    change g.inner x (frame g x j) (LeviCivita g (smoothOrthoFrame g x i) x v) = _
    rw [g.symm]
    exact smoothOrthoFrame_cov_skew g x i j v
  have hA (i j : Fin (Module.finrank ℝ E)) : A i j = A j i := h.symm _ _ _
  have hex (i : Fin (Module.finrank ℝ E)) :
      h.inner (f x) (mfderiv I J f x (LeviCivita g (smoothOrthoFrame g x i) x v))
        (mfderiv I J f x (frame g x i)) = ∑ j, C i j * A i j := by
    rw [eq_sum_frame g x (LeviCivita g (smoothOrthoFrame g x i) x v), map_sum, map_sum]
    simp only [sum_apply, map_smul, smul_apply, smul_eq_mul, C, A]
  simp only [hex]
  have hn : (∑ i, ∑ j, C i j * A i j) = -(∑ i, ∑ j, C i j * A i j) := by
    calc
      (∑ i, ∑ j, C i j * A i j) = ∑ j, ∑ i, C i j * A i j := Finset.sum_comm
      _ = ∑ i, ∑ j, -(C i j * A i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        calc
          C j i * A j i = (-C i j) * A i j := congrArg₂ (fun a b : ℝ => a * b) (hC j i) (hA j i)
          _ = -(C i j * A i j) := neg_mul _ _
      _ = -(∑ i, ∑ j, C i j * A i j) := by simp only [Finset.sum_neg_distrib]
  linarith


/-- The first spatial differential of the literal half-real map energy is the
actual Hessian/differential pairing, with all moving-frame terms cancelled. -/
theorem mvfderiv_energy (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (energy g h f) x v = ∑ i,
      h.inner (f x) (mapJet g h f x v (frame g x i)) (mfderiv I J f x (frame g x i)) := by
  classical
  let Z (i : Fin (Module.finrank ℝ E)) (y : M) :=
    mfderiv I J f y (smoothOrthoFrame g x i y)
  let q (i : Fin (Module.finrank ℝ E)) (y : M) := h.inner (f y) (Z i y) (Z i y)
  have hY (i : Fin (Module.finrank ℝ E)) :
      ContMDiff I I.tangent ∞
        (fun y => (⟨y, smoothOrthoFrame g x i y⟩ : TangentBundle I M)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_smooth g x i
  have hZ (i : Fin (Module.finrank ℝ E)) :=
    mapDifferential_contMDiff f hf (smoothOrthoFrame g x i) (hY i)
  have hq (i : Fin (Module.finrank ℝ E)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q i) :=
    alongMap_inner_contMDiff h f _ _ (hZ i) (hZ i)
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ i, q i y) x :=
    (ContMDiffAt.sum (fun i _ => (hq i) x)).mdifferentiableAt (by simp)
  have hdq (i : Fin (Module.finrank ℝ E)) : mvfderiv I (q i) x v =
      2 * h.inner (f x) (alongMap h f (Z i) x v) (Z i x) := by
    rw [show q i = (fun y => h.inner (f y) (Z i y) (Z i y)) from rfl,
      alongMap_metric_inner h f _ _ x ((hZ i).mdifferentiable (by simp) x)
        ((hZ i).mdifferentiable (by simp) x), h.symm (f x) (Z i x)]
    ring
  have hD (i : Fin (Module.finrank ℝ E)) :
      alongMap h f (Z i) x v = mapJet g h f x v (frame g x i) +
        mfderiv I J f x (LeviCivita g (smoothOrthoFrame g x i) x v) := by
    have hh := mapJet_eq_extension g h f hf (smoothOrthoFrame g x i) (hY i) x v
    change mapJet g h f x v (frame g x i) = alongMap h f (Z i) x v - _ at hh
    exact (eq_add_of_sub_eq hh.symm)
  rw [mvfderiv_congr_germ (energy_eq_local_sum g h f x),
    mvfderiv_mul_real v mdifferentiableAt_const hsum, mvfderiv_const]
  simp only [zero_apply, zero_mul, add_zero]
  have hds := mvfderiv_finset_sum_real Finset.univ q v
    (fun i _ => (hq i).mdifferentiable (by simp) x)
  change (1 / 2 : ℝ) * mvfderiv I (fun y => ∑ i, q i y) x v = _
  rw [show Finset.univ.sum q = (fun y => ∑ i, q i y) from by
    funext y
    simp only [Finset.sum_apply]] at hds
  rw [hds]
  simp only [hdq, hD, map_add, add_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, Z, frame]
  have hzero := frame_correction_sum_eq_zero g h f x v
  change (∑ i, h.inner (f x) (mfderiv I J f x (LeviCivita g (smoothOrthoFrame g x i) x v))
    (mfderiv I J f x (smoothOrthoFrame g x i x))) = 0 at hzero
  rw [hzero]
  ring


omit [T2Space M] [BoundarylessManifold I M] in
/-- The physical pairing with J of a vector with itself vanishes. -/
theorem ParallelComplexStructure.inner_self_J (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (x : M) (v : TangentSpace I x) :
    g.inner x v (JM.field x v) = 0 := by
  have hh := JM.skew g x v v
  rw [g.symm x (JM.field x v) v] at hh
  linarith

omit [T2Space M] [BoundarylessManifold I M] in
/-- Paired real Cauchy–Schwarz in a finite family of physical tangent fibres.
The second orthogonal pairing is supplied by the actual isometric J. -/
theorem paired_metric_cauchy_schwarz (g : SmoothRiemannianMetric I M)
    (JM : ParallelComplexStructure g) (x : M) {ι : Type*} [Fintype ι]
    (a b : ι → TangentSpace I x) :
    (∑ i, g.inner x (b i) (a i)) ^ 2 +
      (∑ i, g.inner x (b i) (JM.field x (a i))) ^ 2 ≤
      (∑ i, g.inner x (a i) (a i)) * (∑ i, g.inner x (b i) (b i)) := by
  classical
  let A := ∑ i, g.inner x (a i) (a i)
  let B := ∑ i, g.inner x (b i) (b i)
  let p := ∑ i, g.inner x (b i) (a i)
  let q := ∑ i, g.inner x (b i) (JM.field x (a i))
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => metric_inner_self_nonneg g x (a i))
  by_cases hAz : A = 0
  · have ha (i : ι) : a i = 0 := by
      have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
        metric_inner_self_nonneg g x (a j)) (Finset.mem_univ i)
      change g.inner x (a i) (a i) ≤ A at hle
      rw [hAz] at hle
      by_contra hi
      exact (not_lt_of_ge hle) (g.pos x (a i) hi)
    simp only [ha, map_zero, Finset.sum_const_zero, zero_mul]
    norm_num
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hex (i : ι) :
        g.inner x (A • b i - p • a i - q • JM.field x (a i))
          (A • b i - p • a i - q • JM.field x (a i)) =
        A^2 * g.inner x (b i) (b i) + p^2 * g.inner x (a i) (a i) +
          q^2 * g.inner x (a i) (a i) - 2*A*p*g.inner x (b i) (a i) -
          2*A*q*g.inner x (b i) (JM.field x (a i)) := by
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
      rw [JM.isometry, JM.inner_self_J g x (a i),
        g.symm x (JM.field x (a i)) (a i), JM.inner_self_J g x (a i),
        g.symm x (a i) (b i), g.symm x (JM.field x (a i)) (b i)]
      ring
    have hz : 0 ≤ ∑ i, g.inner x (A • b i - p • a i - q • JM.field x (a i))
        (A • b i - p • a i - q • JM.field x (a i)) :=
      Finset.sum_nonneg (fun i _ => metric_inner_self_nonneg g x _)
    simp only [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hz
    change 0 ≤ A^2*B + p^2*A + q^2*A - 2*A*p*p - 2*A*q*q at hz
    change p^2 + q^2 ≤ A*B
    nlinarith

omit [T2Space M] [BoundarylessManifold I M] in
/-- The physical differential norm is the sum of squares in every original
orthonormal family, including its J-rotation and the empty family. -/
theorem differentialNormSq_eq_sum (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (x : M) (b : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    differentialNormSq g u x = ∑ i, (mvfderiv I u x (b i))^2 := by
  rw [differentialNormSq, g_inner_eq_orthonormal_parseval_sum g x _ _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm x (b i), inner_gradientFun]
  ring

/-- The sharp improved Kato inequality for the actual curved holomorphic map,
obtained from paired J-directions without a rank or positive-energy premise. -/
theorem differentialNormSq_energy_le (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N)
    (hf : IsHolomorphicFor g h JM JN f) (x : M) :
    differentialNormSq g (energy g h f) x ≤ energy g h f x * jetEnergy g h f x := by
  classical
  have hB (v w : TangentSpace I x) :
      mapJet g h f x (JM.field x v) w = JN.field (f x) (mapJet g h f x v w) := by
    rw [mapJet_symm g h f hf.1, mapJet_complex_linear g h JM JN f hf,
      mapJet_symm g h f hf.1 x w v]
  have hdJ (v : TangentSpace I x) :
      mvfderiv I (energy g h f) x (JM.field x v) =
        -(∑ i, h.inner (f x) (mapJet g h f x v (frame g x i))
          (JN.field (f x) (mfderiv I J f x (frame g x i)))) := by
    rw [mvfderiv_energy g h f hf.1, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB, JN.skew h, h.symm]
  have hpair (v : TangentSpace I x) :
      (mvfderiv I (energy g h f) x v)^2 +
        (mvfderiv I (energy g h f) x (JM.field x v))^2 ≤
      (2 * energy g h f x) * ∑ i,
        h.inner (f x) (mapJet g h f x v (frame g x i))
          (mapJet g h f x v (frame g x i)) := by
    rw [hdJ, neg_sq, mvfderiv_energy g h f hf.1]
    have hh := paired_metric_cauchy_schwarz h JN (f x)
      (fun i => mfderiv I J f x (frame g x i)) (fun i => mapJet g h f x v (frame g x i))
    convert hh using 1
    dsimp only [energy]
    ring
  have hb : ∀ i j, g.inner x (JM.field x (frame g x i)) (JM.field x (frame g x j)) =
      if i = j then 1 else 0 := by
    intro i j
    rw [JM.isometry, frame_orthonormal]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpair (frame g x i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [← differentialNormSq_eq_sum g _ x _ (frame_orthonormal g x),
    ← differentialNormSq_eq_sum g _ x _ hb] at hs
  change differentialNormSq g (energy g h f) x + differentialNormSq g (energy g h f) x ≤
    (2 * energy g h f x) * jetEnergy g h f x at hs
  linarith

/-- At zero energy the actual physical energy differential vanishes, without
excluding rank loss or assuming positivity of the first jet. -/
theorem differentialNormSq_energy_eq_zero (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N)
    (hf : IsHolomorphicFor g h JM JN f) (x : M) (hz : energy g h f x = 0) :
    differentialNormSq g (energy g h f) x = 0 := by
  have hh := differentialNormSq_energy_le g h JM JN f hf x
  rw [hz, zero_mul] at hh
  exact le_antisymm hh (metric_inner_self_nonneg g x _)


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- On a genuine composed target section, the constructed derivative is
exactly its native Levi-Civita derivative applied to the actual df. -/
theorem alongMap_composed_section (h : SmoothRiemannianMetric J N) (f : M → N)
    (Y : ∀ y : N, TangentSpace J y) (x : M)
    (hf : MDifferentiableAt I J f x)
    (hY : MDifferentiableAt J J.tangent (fun y => (⟨y, Y y⟩ : TangentBundle J N)) (f x))
    (v : TangentSpace I x) :
    alongMap h f (fun y => Y (f y)) x v = LeviCivita h Y (f x) (mfderiv I J f x v) := by
  rw [alongMap_eq_connector h f _ x (hY.comp x hf)]
  change (LeviCivita h).connector (⟨f x, Y (f x)⟩ : TangentBundle J N)
    (mfderiv I J.tangent ((fun y => (⟨y, Y y⟩ : TangentBundle J N)) ∘ f) x v) = _
  rw [mfderiv_comp x hY hf, ContinuousLinearMap.comp_apply]
  exact (LeviCivita h).connector_mfderiv_section hY _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Germ locality for actual sections along the same fixed map. -/
theorem alongMap_congr_germ (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z W : ∀ y, TangentSpace J (f y)) (x : M)
    (heq : ∀ᶠ y in 𝓝 x, Z y = W y) (v : TangentSpace I x) :
    alongMap h f Z x v = alongMap h f W x v := by
  have hx := heq.self_of_nhds
  let e := trivializationAt F (TangentSpace J) (f x)
  have hcoords : (fun y => e.continuousLinearMapAt ℝ (f y) (Z y)) =ᶠ[𝓝 x]
      (fun y => e.continuousLinearMapAt ℝ (f y) (W y)) := by
    filter_upwards [heq] with y hy
    rw [hy]
  dsimp only [alongMap]
  rw [mvfderiv_congr_germ hcoords, hx]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Additivity in differentiable actual sections, needed for curvature tensoriality. -/
theorem alongMap_section_add (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z W : ∀ y, TangentSpace J (f y)) (x : M)
    (hZ : MDifferentiableAt I J.tangent (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x)
    (hW : MDifferentiableAt I J.tangent (fun y => (⟨f y, W y⟩ : TangentBundle J N)) x)
    (v : TangentSpace I x) :
    alongMap h f (fun y => Z y + W y) x v = alongMap h f Z x v + alongMap h f W x v := by
  let e := trivializationAt F (TangentSpace J) (f x)
  have hd := mvfderiv_fun_add (alongMap_coords_differentiable f Z x hZ)
    (alongMap_coords_differentiable f W x hW)
  dsimp only [alongMap]
  simp only [map_add]
  rw [hd]
  simp only [add_apply, map_add]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The actual scalar Leibniz rule along f; the scalar derivative term is produced. -/
theorem alongMap_section_smul (h : SmoothRiemannianMetric J N) (f : M → N)
    (a : M → ℝ) (Z : ∀ y, TangentSpace J (f y)) (x : M)
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x)
    (hZ : MDifferentiableAt I J.tangent (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x)
    (v : TangentSpace I x) :
    alongMap h f (fun y => a y • Z y) x v =
      a x • alongMap h f Z x v + mvfderiv I a x v • Z x := by
  let e := trivializationAt F (TangentSpace J) (f x)
  have hd := mvfderiv_fun_smul ha (alongMap_coords_differentiable f Z x hZ)
  dsimp only [alongMap]
  simp only [map_smul]
  rw [hd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  rw [Trivialization.symmL_continuousLinearMapAt _
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x))]
  simp only [smul_add]
  abel


/-- The actual Levi-Civita matrix in one fixed native tangent trivialization,
with both tangent inputs expressed in its model coordinates. -/
def connectionCoordinates (g : SmoothRiemannianMetric I M) (p y : M) : E →L[ℝ] E →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) p
  ((LeviCivita g).connectionForm e y).comp (e.symmL ℝ y)

omit [T2Space M] [BoundarylessManifold I M] in
/-- The coefficient matrix agrees with the original connection form on actual fibres. -/
theorem connectionCoordinates_apply (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : TangentSpace I y) (z : E) :
    connectionCoordinates g p y
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y v) z =
      (LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) p) y v z := by
  dsimp only [connectionCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hy]

/-- Smooth local matrix coefficients of the original connection, derived from
its native covariant-derivative regularity. -/
theorem connectionCoordinates_contMDiffAt (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ (connectionCoordinates g p) y := by
  let e := trivializationAt E (TangentSpace I) p
  apply contMDiffAt_clm_of_pointwise
  intro z
  have hσ : ContMDiffAt I I.tangent ∞
      (fun q => (⟨q, e.symmL ℝ q z⟩ : TangentBundle I M)) y := by
    rw [e.contMDiffAt_section_iff hy]
    apply (contMDiffAt_const (c := z)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hy] with q hq
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq]
    exact e.continuousLinearMapAt_symmL hq z
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' e.baseSet : Set (TangentBundle I M)) :=
    e.open_baseSet.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have hc := ((LeviCivita g).contMDiffOn_connectionForm (LeviCivita_isContMDiff g) e).contMDiffAt
    (hopen.mem_nhds (show (⟨y, e.symmL ℝ y z⟩ : TangentBundle I M) ∈
      Bundle.TotalSpace.proj ⁻¹' e.baseSet from hy))
  exact hc.comp y hσ

/-- Symmetry in the last two slots of the actual third map jet. -/
theorem mapThirdJet_symm_last (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (v w u : TangentSpace I x) :
    mapThirdJet g h f x v w u = mapThirdJet g h f x v u w := by
  have heq : (fun y => mapJet g h f y
      (smoothExtensionTangent (I := I) x w y) (smoothExtensionTangent (I := I) x u y)) =
      (fun y => mapJet g h f y
        (smoothExtensionTangent (I := I) x u y) (smoothExtensionTangent (I := I) x w y)) :=
    funext (fun y => mapJet_symm g h f hf y _ _)
  dsimp only [mapThirdJet]
  rw [heq, mapJet_symm g h f hf x w, mapJet_symm g h f hf x u]
  abel


omit [BoundarylessManifold I M] in
/-- Simultaneously extend the constant-coordinate target sections near a point.
The native bump construction preserves their entire germ for every model vector. -/
theorem exists_coordinate_extensions (p : M) :
    ∃ σ : E → ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      ∀ᶠ y in 𝓝 p, ∀ z : E,
        σ z y = (trivializationAt E (TangentSpace I) p).symmL ℝ y z := by
  let e := trivializationAt E (TangentSpace I) p
  have hs (z : E) : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, e.symmL ℝ y z⟩ : TangentBundle I M)) e.baseSet := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [e.contMDiffAt_section_iff hy]
    apply (contMDiffAt_const (c := z)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hy] with q hq
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq]
    exact e.continuousLinearMapAt_symmL hq z
  exact exists_contMDiffSection_eqOn_nhd hs e.open_baseSet
    (mem_baseSet_trivializationAt E (TangentSpace I) p)

omit [T2Space M] [BoundarylessManifold I M] in
/-- The covariant derivative of a constant-coordinate section has exactly the
native connection matrix as its coordinates. -/
theorem coordinate_extension_covariant (g : SmoothRiemannianMetric I M) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (σ : ∀ y, TangentSpace I y) (u : E)
    (hs : MDifferentiableAt I I.tangent (fun y => (⟨y, σ y⟩ : TangentBundle I M)) x)
    (heq : ∀ᶠ y in 𝓝 x, σ y = (trivializationAt E (TangentSpace I) p).symmL ℝ y u)
    (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x (LeviCivita g σ x v) =
      connectionCoordinates g p x
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) u := by
  let e := trivializationAt E (TangentSpace I) p
  have hcoords : (fun y => e.continuousLinearMapAt ℝ y (σ y)) =ᶠ[𝓝 x] (fun _ => u) := by
    filter_upwards [heq, e.open_baseSet.mem_nhds hx] with y hy hbase
    rw [hy, e.continuousLinearMapAt_symmL hbase]
  rw [(LeviCivita g).covariant_derivative_coord e hx hs,
    mvfderiv_congr_germ hcoords, mvfderiv_const, zero_apply, zero_add,
    hcoords.eq_of_nhds, connectionCoordinates_apply g p x hx]


omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Full smoothness of the actual component function of a section along a map. -/
theorem alongMap_coords_contMDiffAt (f : M → N)
    (Z : ∀ y, TangentSpace J (f y)) (x : M)
    (hZ : ContMDiffAt I J.tangent ∞
      (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x) :
    ContMDiffAt I 𝓘(ℝ, F) ∞
      (fun y => (trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt
        ℝ (f y) (Z y)) x := by
  have hz := contMDiffAt_totalSpace.mp hZ
  apply hz.2.congr_of_eventuallyEq
  filter_upwards [hz.1.continuousAt
    ((trivializationAt F (TangentSpace J) (f x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F (TangentSpace J) (f x)))] with y hy
  exact ((trivializationAt F (TangentSpace J) (f x)).continuousLinearMapAt_apply_of_mem
    ℝ hy (Z y))

omit [FiniteDimensional ℝ F] [T2Space M] [BoundarylessManifold I M] in
/-- The local matrix commutator, with both ordinary second-derivative terms
cancelled by the original vector-valued Lie-bracket identity. -/
private theorem matrix_connection_commutator
    (A : M → F →L[ℝ] F →L[ℝ] F) (ψ q : M → F) (x : M)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)))
    (hA : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F) A x)
    (hψ : ContMDiffAt I 𝓘(ℝ, F) ∞ ψ x)
    (hq : ContMDiffAt I 𝓘(ℝ, F) ∞ q x)
    (hpX : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I ψ y (X y)) x)
    (hpY : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I ψ y (Y y)) x)
    (hqX : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I q y (X y)) x)
    (hqY : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I q y (Y y)) x) :
    let D := fun (Z : ∀ y, TangentSpace I y) (s : M → F) (y : M) =>
      mvfderiv I s y (Z y) + A y (mvfderiv I ψ y (Z y)) (s y)
    D X (D Y q) x - D Y (D X q) x - D (VectorField.mlieBracket I X Y) q x =
      mvfderiv I A x (X x) (mvfderiv I ψ x (Y x)) (q x) -
        mvfderiv I A x (Y x) (mvfderiv I ψ x (X x)) (q x) +
        A x (mvfderiv I ψ x (X x)) (A x (mvfderiv I ψ x (Y x)) (q x)) -
        A x (mvfderiv I ψ x (Y x)) (A x (mvfderiv I ψ x (X x)) (q x)) := by
  have hqd := hq.mdifferentiableAt (by simp)
  have hd (Z : ∀ y, TangentSpace I y)
      (hpZ : MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I ψ y (Z y)) x)
      (v : TangentSpace I x) :
      mvfderiv I (fun y => A y (mvfderiv I ψ y (Z y)) (q y)) x v =
        A x (mvfderiv I ψ x (Z x)) (mvfderiv I q x v) +
          A x (mvfderiv I (fun y => mvfderiv I ψ y (Z y)) x v) (q x) +
          mvfderiv I A x v (mvfderiv I ψ x (Z x)) (q x) := by
    rw [(hA.clm_apply hpZ).mvfderiv_clm_apply hqd, hA.mvfderiv_clm_apply hpZ]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    abel
  have hcq := vector_mvfderiv_apply_mlieBracket q x hq X Y hX hY hqX hqY
  have hcp := vector_mvfderiv_apply_mlieBracket ψ x hψ X Y hX hY hpX hpY
  dsimp only
  rw [mvfderiv_fun_add hqY ((hA.clm_apply hpY).clm_apply hqd),
    mvfderiv_fun_add hqX ((hA.clm_apply hpX).clm_apply hqd)]
  simp only [add_apply]
  rw [hd Y hpY, hd X hpX, hcq, hcp]
  simp only [map_add, map_sub, sub_apply]
  abel


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [T2Space N] [BoundarylessManifold J N] in
/-- Matrix expression of the actual pullback connection in a fixed target chart. -/
theorem alongMap_connectionCoordinates (h : SmoothRiemannianMetric J N) (f : M → N)
    (hf : MDifferentiable I J f) (Z : ∀ y, TangentSpace J (f y))
    (hZ : MDifferentiable I J.tangent (fun y => (⟨f y, Z y⟩ : TangentBundle J N)))
    (p : N) (x : M) (hx : f x ∈ (trivializationAt F (TangentSpace J) p).baseSet)
    (v : TangentSpace I x) :
    (trivializationAt F (TangentSpace J) p).continuousLinearMapAt ℝ (f x)
      (alongMap h f Z x v) =
      mvfderiv I (fun y => (trivializationAt F (TangentSpace J) p).continuousLinearMapAt
        ℝ (f y) (Z y)) x v + connectionCoordinates h p (f x)
          (mvfderiv I (fun y => extChartAt J p (f y)) x v)
          ((trivializationAt F (TangentSpace J) p).continuousLinearMapAt ℝ (f x) (Z x)) := by
  rw [alongMap_coord h f hf Z hZ _ x hx]
  rw [← map_chart_differential f p x (hf x)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) v,
    connectionCoordinates_apply h p (f x) hx]

omit [T2Space M] [BoundarylessManifold I M] in
/-- Curvature of the actual pullback derivative in target coordinates.
All derivative-of-section and derivative-of-df terms cancel; only the target
connection matrix and its actual differential remain. -/
theorem alongMap_commutator_coordinates (h : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (Z : ∀ y, TangentSpace J (f y))
    (hZ : ContMDiff I J.tangent ∞ (fun y => (⟨f y, Z y⟩ : TangentBundle J N)))
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M))) (x : M) :
    let e := trivializationAt F (TangentSpace J) (f x)
    let A := connectionCoordinates h (f x)
    let vx := mfderiv I J f x (X x)
    let vy := mfderiv I J f x (Y x)
    let cx := e.continuousLinearMapAt ℝ (f x) vx
    let cy := e.continuousLinearMapAt ℝ (f x) vy
    let z := e.continuousLinearMapAt ℝ (f x) (Z x)
    e.continuousLinearMapAt ℝ (f x)
      (alongMap h f (fun y => alongMap h f Z y (Y y)) x (X x) -
        alongMap h f (fun y => alongMap h f Z y (X y)) x (Y x) -
        alongMap h f Z x (VectorField.mlieBracket I X Y x)) =
      mvfderiv J A (f x) vx cy z - mvfderiv J A (f x) vy cx z +
        A (f x) cx (A (f x) cy z) - A (f x) cy (A (f x) cx z) := by
  let e := trivializationAt F (TangentSpace J) (f x)
  let A := connectionCoordinates h (f x)
  let ψ : M → F := fun y => extChartAt J (f x) (f y)
  let q : M → F := fun y => e.continuousLinearMapAt ℝ (f y) (Z y)
  let D := fun (W : ∀ y, TangentSpace I y) (s : M → F) (y : M) =>
    mvfderiv I s y (W y) + A (f y) (mvfderiv I ψ y (W y)) (s y)
  have hp : f x ∈ e.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hnear : ∀ᶠ y in 𝓝 x, f y ∈ e.baseSet :=
    hf.continuous.continuousAt (e.open_baseSet.mem_nhds hp)
  have hA : MDifferentiableAt J 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F) A (f x) :=
    (connectionCoordinates_contMDiffAt h (f x) (f x) hp).mdifferentiableAt (by simp)
  have hAf := hA.comp x (hf.mdifferentiable (by simp) x)
  have hψ : ContMDiffAt I 𝓘(ℝ, F) ∞ ψ x :=
    contMDiffAt_extChartAt.comp x (hf x)
  have hq := alongMap_coords_contMDiffAt f Z x (hZ x)
  have hrep (W : ∀ y, TangentSpace I y)
      (V : ∀ y, TangentSpace J (f y))
      (hV : ContMDiff I J.tangent ∞ (fun y => (⟨f y, V y⟩ : TangentBundle J N))) :
      (fun y => e.continuousLinearMapAt ℝ (f y) (alongMap h f V y (W y))) =ᶠ[𝓝 x]
        D W (fun y => e.continuousLinearMapAt ℝ (f y) (V y)) := by
    filter_upwards [hnear] with y hy
    exact alongMap_connectionCoordinates h f (hf.mdifferentiable (by simp)) V
      (hV.mdifferentiable (by simp)) (f x) y hy (W y)
  have hpW (W : ∀ y, TangentSpace I y)
      (hW : ContMDiff I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M))) :
      MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I ψ y (W y)) x := by
    apply (alongMap_coords_differentiable f _ x
      ((mapDifferential_contMDiff f hf W hW).mdifferentiable (by simp) x)).congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    exact (map_chart_differential f (f x) y (hf.mdifferentiable (by simp) y)
      (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hy) (W y)).symm
  have hqW (W : ∀ y, TangentSpace I y)
      (hW : ContMDiff I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M))) :
      MDifferentiableAt I 𝓘(ℝ, F) (fun y => mvfderiv I q y (W y)) x := by
    have hc := alongMap_coords_differentiable f _ x
      ((alongMap_contMDiff h f Z hZ W hW).mdifferentiable (by simp) x)
    have hm := (hAf.clm_apply (hpW W hW)).clm_apply (hq.mdifferentiableAt (by simp))
    apply (hc.sub hm).congr_of_eventuallyEq
    filter_upwards [hrep W Z hZ] with y hy
    dsimp only [D] at hy
    dsimp only [Function.comp_def]
    exact (eq_sub_of_add_eq hy.symm)
  have hc := matrix_connection_commutator (fun y => A (f y)) ψ q x X Y hX hY
    hAf hψ hq (hpW X hX) (hpW Y hY) (hqW X hX) (hqW Y hY)
  have houter (W V : ∀ y, TangentSpace I y)
      (hV : ContMDiff I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M))) :
      e.continuousLinearMapAt ℝ (f x)
        (alongMap h f (fun y => alongMap h f Z y (V y)) x (W x)) = D W (D V q) x := by
    rw [(hrep W _ (alongMap_contMDiff h f Z hZ V hV)).eq_of_nhds]
    dsimp only [D]
    rw [mvfderiv_congr_germ (hrep V Z hZ), (hrep V Z hZ).eq_of_nhds]
  have hchain (v : TangentSpace I x) :=
    hA.mvfderiv_comp_apply (hf.mdifferentiable (by simp) x) v
  have hψx (v : TangentSpace I x) : mvfderiv I ψ x v =
      e.continuousLinearMapAt ℝ (f x) (mfderiv I J f x v) :=
    (map_chart_differential f (f x) x (hf.mdifferentiable (by simp) x)
      (mem_chart_source K (f x)) v).symm
  change e.continuousLinearMapAt ℝ (f x) (_ - _ - _) = _
  rw [map_sub, map_sub, houter X Y hY, houter Y X hX,
    (hrep (VectorField.mlieBracket I X Y) Z hZ).eq_of_nhds, hc]
  simp only [Function.comp_def] at hchain
  simp only [hchain, hψx]
  rfl



/-- Smoothness of actual Levi-Civita differentiation of smooth vector fields. -/
theorem leviCivita_apply_contMDiff (g : SmoothRiemannianMetric I M)
    (X Y : ∀ x, TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent ∞
      (fun x => (⟨x, LeviCivita g Y x (X x)⟩ : TangentBundle I M)) := by
  simpa only [alongMap_id g Y hY, id_eq] using alongMap_contMDiff g id Y hY X hX

omit [T2Space M] [BoundarylessManifold I M] in
/-- The curvature of the genuine pullback derivative is exactly target
Riemann curvature applied to df, including every rank-losing map. -/
theorem alongMap_curvature (h : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (Z : ∀ y, TangentSpace J (f y))
    (hZ : ContMDiff I J.tangent ∞ (fun y => (⟨f y, Z y⟩ : TangentBundle J N)))
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M))) (x : M) :
    alongMap h f (fun y => alongMap h f Z y (Y y)) x (X x) -
      alongMap h f (fun y => alongMap h f Z y (X y)) x (Y x) -
      alongMap h f Z x (VectorField.mlieBracket I X Y x) =
      riemannOp (LeviCivita h) (f x) (mfderiv I J f x (X x))
        (mfderiv I J f x (Y x)) (Z x) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let U := smoothExtensionTangent (I := J) (f x) (mfderiv I J f x (X x))
  let V := smoothExtensionTangent (I := J) (f x) (mfderiv I J f x (Y x))
  let W := smoothExtensionTangent (I := J) (f x) (Z x)
  have hU := smoothExtensionTangent_contMDiff (I := J) (f x) (mfderiv I J f x (X x))
  have hV := smoothExtensionTangent_contMDiff (I := J) (f x) (mfderiv I J f x (Y x))
  have hW := smoothExtensionTangent_contMDiff (I := J) (f x) (Z x)
  have hc := alongMap_commutator_coordinates h f hf Z hZ X Y hX hY x
  have hi := alongMap_commutator_coordinates h id contMDiff_id W hW U V hU hV (f x)
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at hi
  simp only [alongMap_id h W hW] at hi
  rw [alongMap_id h _ (leviCivita_apply_contMDiff h V W hV hW),
    alongMap_id h _ (leviCivita_apply_contMDiff h U W hU hW)] at hi
  have hR := riemannOp_apply_smooth (cov := LeviCivita h) hU hV hW (x := f x)
  rw [riemannSec_def] at hR
  change riemannOp (LeviCivita h) (f x) (U (f x)) (V (f x)) (W (f x)) =
    LeviCivita h (fun y => LeviCivita h W y (V y)) (f x) (U (f x)) -
      LeviCivita h (fun y => LeviCivita h W y (U y)) (f x) (V (f x)) -
      LeviCivita h W (f x) (VectorField.mlieBracket J U V (f x)) at hR
  rw [← hR] at hi
  simp only [U, V, W, smoothExtensionTangent_eq] at hi
  have he := hc.trans hi.symm
  have hh := congrArg ((trivializationAt F (TangentSpace J) (f x)).symmL ℝ (f x)) he
  simpa only [Trivialization.symmL_continuousLinearMapAt _
    (mem_baseSet_trivializationAt F (TangentSpace J) (f x))] using hh


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Subtraction in the actual tangent direction. -/
theorem alongMap_sub (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z : ∀ y, TangentSpace J (f y)) (x : M) (v w : TangentSpace I x) :
    alongMap h f Z x (v - w) = alongMap h f Z x v - alongMap h f Z x w := by
  dsimp only [alongMap]
  simp only [map_sub, sub_apply, map_add]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Subtraction of differentiable actual sections along the same map. -/
theorem alongMap_section_sub (h : SmoothRiemannianMetric J N) (f : M → N)
    (Z W : ∀ y, TangentSpace J (f y)) (x : M)
    (hZ : MDifferentiableAt I J.tangent (fun y => (⟨f y, Z y⟩ : TangentBundle J N)) x)
    (hW : MDifferentiableAt I J.tangent (fun y => (⟨f y, W y⟩ : TangentBundle J N)) x)
    (v : TangentSpace I x) :
    alongMap h f (fun y => Z y - W y) x v = alongMap h f Z x v - alongMap h f W x v := by
  have hd := mvfderiv_fun_sub (alongMap_coords_differentiable f Z x hZ)
    (alongMap_coords_differentiable f W x hW)
  dsimp only [alongMap]
  simp only [map_sub]
  rw [hd]
  simp only [sub_apply, map_add, map_sub]
  abel

/-- The full uncontracted Hessian commutator on arbitrary smooth source fields,
with the target-curvature term and the negative source-curvature action. -/
theorem mapJet_covariant_commutator (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (X Y U : ∀ y, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)))
    (hU : ContMDiff I I.tangent ∞ (fun y => (⟨y, U y⟩ : TangentBundle I M))) (x : M) :
    (alongMap h f (fun y => mapJet g h f y (Y y) (U y)) x (X x) -
        mapJet g h f x (LeviCivita g Y x (X x)) (U x) -
        mapJet g h f x (Y x) (LeviCivita g U x (X x))) -
      (alongMap h f (fun y => mapJet g h f y (X y) (U y)) x (Y x) -
        mapJet g h f x (LeviCivita g X x (Y x)) (U x) -
        mapJet g h f x (X x) (LeviCivita g U x (Y x))) =
      riemannOp (LeviCivita h) (f x) (mfderiv I J f x (X x))
        (mfderiv I J f x (Y x)) (mfderiv I J f x (U x)) -
        mfderiv I J f x (riemannOp (LeviCivita g) x (X x) (Y x) (U x)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdfU := mapDifferential_contMDiff f hf U hU
  have hXU := leviCivita_apply_contMDiff g X U hX hU
  have hYU := leviCivita_apply_contMDiff g Y U hY hU
  have heY : (fun y => mapJet g h f y (Y y) (U y)) =
      (fun y => alongMap h f (fun z => mfderiv I J f z (U z)) y (Y y) -
        mfderiv I J f y (LeviCivita g U y (Y y))) :=
    funext (fun y => mapJet_eq_extension g h f hf U hU y (Y y))
  have heX : (fun y => mapJet g h f y (X y) (U y)) =
      (fun y => alongMap h f (fun z => mfderiv I J f z (U z)) y (X y) -
        mfderiv I J f y (LeviCivita g U y (X y))) :=
    funext (fun y => mapJet_eq_extension g h f hf U hU y (X y))
  have hc := alongMap_curvature h f hf _ hdfU X Y hX hY x
  have hR := riemannOp_apply_smooth (cov := LeviCivita g) hX hY hU (x := x)
  rw [riemannSec_def] at hR
  change riemannOp (LeviCivita g) x (X x) (Y x) (U x) =
    LeviCivita g (fun y => LeviCivita g U y (Y y)) x (X x) -
      LeviCivita g (fun y => LeviCivita g U y (X y)) x (Y x) -
      LeviCivita g U x (VectorField.mlieBracket I X Y x) at hR
  have hbr := (CovariantDerivative.torsion_eq_zero_iff (cov := LeviCivita g)).mp
    (LeviCivita_torsion_eq_zero g) (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x)
  rw [heY, heX,
    alongMap_section_sub h f _ _ x
      ((alongMap_contMDiff h f _ hdfU Y hY).mdifferentiable (by simp) x)
      ((mapDifferential_contMDiff f hf _ hYU).mdifferentiable (by simp) x),
    alongMap_section_sub h f _ _ x
      ((alongMap_contMDiff h f _ hdfU X hX).mdifferentiable (by simp) x)
      ((mapDifferential_contMDiff f hf _ hXU).mdifferentiable (by simp) x),
    mapJet_eq_extension g h f hf U hU,
    mapJet_eq_extension g h f hf U hU,
    mapJet_eq_extension g h f hf _ hXU,
    mapJet_eq_extension g h f hf _ hYU,
    ← hc, hR, ← hbr, alongMap_sub]
  simp only [map_sub]
  abel

/-- The original extension-defined third jet satisfies the full native
Riemann curvature commutator with no rank or dimension restriction. -/
theorem mapThirdJet_commutator (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (v w u : TangentSpace I x) :
    mapThirdJet g h f x v w u - mapThirdJet g h f x w v u =
      riemannOp (LeviCivita h) (f x) (mfderiv I J f x v) (mfderiv I J f x w)
        (mfderiv I J f x u) - mfderiv I J f x (riemannOp (LeviCivita g) x v w u) := by
  have hh := mapJet_covariant_commutator g h f hf
    (smoothExtensionTangent (I := I) x v) (smoothExtensionTangent (I := I) x w)
    (smoothExtensionTangent (I := I) x u)
    (smoothExtensionTangent_contMDiff x v) (smoothExtensionTangent_contMDiff x w)
    (smoothExtensionTangent_contMDiff x u) x
  simpa only [mapThirdJet, smoothExtensionTangent_eq] using hh


/-- The full approved connection-and-jet family, including the actual curvature
commutator, is produced on the original manifolds. -/
theorem jetContract : JetContract (I := I) (J := J) (M := M) (N := N) := by
  intro g h f hf
  refine ⟨?_, ?_, ?_, mapJet_symm g h f hf, mapThirdJet_commutator g h f hf⟩
  · intro Z hZ e he x hx v
    exact alongMap_coord h f (hf.mdifferentiable (by simp)) Z
      (hZ.mdifferentiable (by simp)) e x hx v
  · intro Y hY x v
    exact mapJet_eq_extension g h f hf Y hY x v
  · intro x
    exact ⟨mapJetBilinear g h f x, mapJetBilinear_apply g h f hf x⟩

/-- The native scalar Laplacian as actual directional second derivatives in
the original smooth orthonormal frame, without a stronger model hypothesis. -/
theorem laplacian_eq_frame_derivatives (g : SmoothRiemannianMetric I M)
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (x : M) :
    laplacian (LeviCivita g) g a x = ∑ i,
      (mvfderiv I (fun y => mvfderiv I a y (smoothOrthoFrame g x i y)) x (frame g x i) -
        mvfderiv I a x (LeviCivita g (smoothOrthoFrame g x i) x (frame g x i))) := by
  classical
  rw [laplacian, divergence, trace_eq_ortho_sum g x _ (frame g x) (frame_orthonormal g x)]
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have hY := smoothOrthoFrame_smooth g x i
  have hg := gradientFun_smooth g ha
  have hp := alongMap_metric_inner g id (gradientFun g a) (smoothOrthoFrame g x i) x
    (hg.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x) (frame g x i)
  simp only [id_eq, alongMap_id g _ hg, alongMap_id g _ hY, inner_gradientFun] at hp
  exact (eq_sub_of_add_eq hp.symm)


omit [BoundarylessManifold I M] in
/-- Smoothness of every member of the original local orthonormal frame,
with the zero-dimensional case discharged by the empty index type. -/
theorem frame_field_contMDiff (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I I.tangent ∞ (fun y => (⟨y, smoothOrthoFrame g x i y⟩ : TangentBundle I M)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact smoothOrthoFrame_smooth g x i

omit [T2Space M] [BoundarylessManifold I M] in
/-- Trace independence for a continuous vector-valued bilinear map, derived
by separating continuous real linear functionals. -/
theorem vector_bilinear_trace_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] G)
    (b c : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0) :
    (∑ i, A (b i) (b i)) = ∑ i, A (c i) (c i) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro ℓ
  let P := (ContinuousLinearMap.compL ℝ (TangentSpace I x) G ℝ ℓ).comp A
  have hh := (orthonormal_basis_bilin_trace g x P b hb).trans
    (orthonormal_basis_bilin_trace g x P c hc).symm
  simpa only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    map_sum] using hh

/-- Differentiating the trace of any bilinear map has no orthonormal-frame
correction. This vector-valued cancellation needs no symmetry assumption. -/
theorem frame_bilinear_correction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] G) :
    (∑ i, A (LeviCivita g (smoothOrthoFrame g x i) x v) (frame g x i)) +
      (∑ i, A (frame g x i) (LeviCivita g (smoothOrthoFrame g x i) x v)) = 0 := by
  classical
  let C (i j : Fin (Module.finrank ℝ E)) :=
    g.inner x (frame g x j) (LeviCivita g (smoothOrthoFrame g x i) x v)
  have hC (i j : Fin (Module.finrank ℝ E)) : C i j = -C j i := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    change g.inner x (frame g x j) (LeviCivita g (smoothOrthoFrame g x i) x v) = _
    rw [g.symm]
    exact smoothOrthoFrame_cov_skew g x i j v
  have hleft : (∑ i, A (LeviCivita g (smoothOrthoFrame g x i) x v) (frame g x i)) =
      ∑ i, ∑ j, C i j • A (frame g x j) (frame g x i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eq_sum_frame g x (LeviCivita g (smoothOrthoFrame g x i) x v), map_sum]
    simp only [sum_apply, map_smul, smul_apply, C]
  have hright : (∑ i, A (frame g x i) (LeviCivita g (smoothOrthoFrame g x i) x v)) =
      ∑ i, ∑ j, C i j • A (frame g x i) (frame g x j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eq_sum_frame g x (LeviCivita g (smoothOrthoFrame g x i) x v), map_sum]
    simp only [map_smul, C]
  rw [hleft, hright]
  have hn : (∑ i, ∑ j, C i j • A (frame g x j) (frame g x i)) =
      -(∑ i, ∑ j, C i j • A (frame g x i) (frame g x j)) := by
    calc
      _ = ∑ j, ∑ i, C i j • A (frame g x j) (frame g x i) := Finset.sum_comm
      _ = ∑ i, ∑ j, -(C i j • A (frame g x i) (frame g x j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hC j i, neg_smul]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  rw [hn, neg_add_cancel]

/-- The actual first energy differential may be traced in any original
orthonormal family, before choosing a smooth local frame. -/
theorem mvfderiv_energy_eq_orthonormal_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (v : TangentSpace I x) (b : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    mvfderiv I (energy g h f) x v = ∑ i,
      h.inner (f x) (mapJet g h f x v (b i)) (mfderiv I J f x (b i)) := by
  let A := ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace J (f x)) ℝ).flip
    (mfderiv I J f x)).comp ((h.inner (f x)).comp (mapJetBilinear g h f x v))
  rw [mvfderiv_energy g h f hf]
  have hh := (orthonormal_basis_bilin_trace g x A (frame g x) (frame_orthonormal g x)).trans
    (orthonormal_basis_bilin_trace g x A b hb).symm
  simpa only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, mapJetBilinear_apply g h f hf] using hh

omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The actual tension is the trace in every original orthonormal family. -/
theorem tension_eq_orthonormal_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : M) (b : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    tension g h f x = ∑ i, mapJet g h f x (b i) (b i) := by
  have hh := vector_bilinear_trace_eq g x (mapJetBilinear g h f x)
    (frame g x) b (frame_orthonormal g x) hb
  simpa only [tension, mapJetBilinear_apply g h f hf] using hh

omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- Local smooth-frame representation of the actual tension. -/
theorem tension_eq_local_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M) :
    ∀ᶠ y in 𝓝 x, tension g h f y =
      ∑ i, mapJet g h f y (smoothOrthoFrame g x i y) (smoothOrthoFrame g x i y) := by
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with y hy
  apply tension_eq_orthonormal_sum g h f hf
  intro i j
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact smoothOrthoFrame_orthonormal g x hy i j


/-- The covariant derivative of the actual map Hessian on smooth fields. -/
def covariantJetOn (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (X Y U : ∀ y : M, TangentSpace I y) (x : M) : TangentSpace J (f x) :=
  alongMap h f (fun y => mapJet g h f y (Y y) (U y)) x (X x) -
    mapJet g h f x (LeviCivita g Y x (X x)) (U x) -
    mapJet g h f x (Y x) (LeviCivita g U x (X x))

/-- Symmetry in the two original Hessian slots survives covariant differentiation. -/
theorem covariantJetOn_symm (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (X Y U : ∀ y, TangentSpace I y) (x : M) :
    covariantJetOn g h f X Y U x = covariantJetOn g h f X U Y x := by
  have he : (fun y => mapJet g h f y (Y y) (U y)) =
      (fun y => mapJet g h f y (U y) (Y y)) := funext (fun y => mapJet_symm g h f hf y _ _)
  dsimp only [covariantJetOn]
  rw [he, mapJet_symm g h f hf x (Y x), mapJet_symm g h f hf x (U x)]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [T2Space N] [BoundarylessManifold J N] in
/-- Finite sums commute with the actual pullback connection. -/
theorem alongMap_finset_sum {ι : Type*} (s : Finset ι)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (Z : ι → ∀ y, TangentSpace J (f y))
    (hZ : ∀ i, ContMDiff I J.tangent ∞ (fun y => (⟨f y, Z i y⟩ : TangentBundle J N)))
    (x : M) (v : TangentSpace I x) :
    alongMap h f (fun y => ∑ i ∈ s, Z i y) x v = ∑ i ∈ s, alongMap h f (Z i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, alongMap, map_zero, mvfderiv_const, zero_apply, add_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [alongMap_section_add h f _ _ x ((hZ i).mdifferentiable (by simp) x)
      ((hf.sum_bundle s (fun j _ => hZ j)).mdifferentiable (by simp) x), ih]

/-- Smoothness of the actual tension follows from its local trace expression. -/
theorem tension_contMDiff (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) :
    ContMDiff I J.tangent ∞ (fun x => (⟨f x, tension g h f x⟩ : TangentBundle J N)) := by
  intro x
  have hs := hf.sum_bundle Finset.univ (fun i _ =>
    mapJet_contMDiff g h f hf (smoothOrthoFrame g x i) (smoothOrthoFrame g x i)
      (frame_field_contMDiff g x i) (frame_field_contMDiff g x i))
  apply hs.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [tension_eq_local_sum g h f hf x] with y hy
  exact congrArg (fun z : TangentSpace J (f y) => (⟨f y, z⟩ : TangentBundle J N)) hy

/-- Covariant differentiation commutes with the actual tension trace;
all moving-frame corrections cancel in the original target fibre. -/
theorem alongMap_tension (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (X : ∀ y, TangentSpace I y) (x : M) :
    alongMap h f (tension g h f) x (X x) =
      ∑ i, covariantJetOn g h f X (smoothOrthoFrame g x i) (smoothOrthoFrame g x i) x := by
  rw [alongMap_congr_germ h f _ _ x (tension_eq_local_sum g h f hf x),
    alongMap_finset_sum Finset.univ h f hf _ (fun i =>
      mapJet_contMDiff g h f hf (smoothOrthoFrame g x i) (smoothOrthoFrame g x i)
        (frame_field_contMDiff g x i) (frame_field_contMDiff g x i))]
  have hc := frame_bilinear_correction g x (X x) (mapJetBilinear g h f x)
  simp only [mapJetBilinear_apply g h f hf] at hc
  simp only [covariantJetOn, Finset.sum_sub_distrib, frame] at hc ⊢
  rw [sub_sub, hc, sub_zero]

/-- The second differential of the actual energy, before tracing, contains
precisely the covariant third jet and the physical Hessian-square term. -/
theorem energy_second_derivative (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f)
    (X Y : ∀ y, TangentSpace I y)
    (hY : ContMDiff I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M))) (x : M) :
    mvfderiv I (fun y => mvfderiv I (energy g h f) y (Y y)) x (X x) -
      mvfderiv I (energy g h f) x (LeviCivita g Y x (X x)) =
      (∑ i, h.inner (f x) (covariantJetOn g h f X Y (smoothOrthoFrame g x i) x)
        (mfderiv I J f x (frame g x i))) +
      ∑ i, h.inner (f x) (mapJet g h f x (Y x) (frame g x i))
        (mapJet g h f x (X x) (frame g x i)) := by
  classical
  let P (i : Fin (Module.finrank ℝ E)) (y : M) :=
    mapJet g h f y (Y y) (smoothOrthoFrame g x i y)
  let Q (i : Fin (Module.finrank ℝ E)) (y : M) :=
    mfderiv I J f y (smoothOrthoFrame g x i y)
  let a (i : Fin (Module.finrank ℝ E)) (y : M) := h.inner (f y) (P i y) (Q i y)
  have hP (i : Fin (Module.finrank ℝ E)) :=
    mapJet_contMDiff g h f hf Y (smoothOrthoFrame g x i) hY (frame_field_contMDiff g x i)
  have hQ (i : Fin (Module.finrank ℝ E)) :=
    mapDifferential_contMDiff f hf (smoothOrthoFrame g x i) (frame_field_contMDiff g x i)
  have ha (i : Fin (Module.finrank ℝ E)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (a i) :=
    alongMap_inner_contMDiff h f _ _ (hP i) (hQ i)
  have hnear : (fun y => mvfderiv I (energy g h f) y (Y y)) =ᶠ[𝓝 x]
      (fun y => ∑ i, a i y) := by
    filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with y hy
    apply mvfderiv_energy_eq_orthonormal_sum g h f hf
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal g x hy i j
  have hdP (i : Fin (Module.finrank ℝ E)) : alongMap h f (P i) x (X x) =
      covariantJetOn g h f X Y (smoothOrthoFrame g x i) x +
        mapJet g h f x (LeviCivita g Y x (X x)) (frame g x i) +
        mapJet g h f x (Y x) (LeviCivita g (smoothOrthoFrame g x i) x (X x)) := by
    dsimp only [covariantJetOn, P, frame]
    abel
  have hdQ (i : Fin (Module.finrank ℝ E)) : alongMap h f (Q i) x (X x) =
      mapJet g h f x (X x) (frame g x i) +
        mfderiv I J f x (LeviCivita g (smoothOrthoFrame g x i) x (X x)) := by
    exact eq_add_of_sub_eq (mapJet_eq_extension g h f hf (smoothOrthoFrame g x i)
      (frame_field_contMDiff g x i) x (X x)).symm
  have hda (i : Fin (Module.finrank ℝ E)) : mvfderiv I (a i) x (X x) =
      h.inner (f x) (alongMap h f (P i) x (X x)) (Q i x) +
        h.inner (f x) (P i x) (alongMap h f (Q i) x (X x)) :=
    alongMap_metric_inner h f _ _ x ((hP i).mdifferentiable (by simp) x)
      ((hQ i).mdifferentiable (by simp) x) (X x)
  let A := ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace J (f x)) ℝ).flip
    (mfderiv I J f x)).comp ((h.inner (f x)).comp (mapJetBilinear g h f x (Y x)))
  have hA (v w : TangentSpace I x) : A v w =
      h.inner (f x) (mapJet g h f x (Y x) v) (mfderiv I J f x w) := by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, mapJetBilinear_apply g h f hf]
  have hc := frame_bilinear_correction g x (X x) A
  simp only [hA] at hc
  rw [mvfderiv_congr_germ hnear, mvfderiv_energy g h f hf]
  have hsum := mvfderiv_finset_sum_real Finset.univ a (X x)
    (fun i _ => (ha i).mdifferentiable (by simp) x)
  rw [show Finset.univ.sum a = (fun y => ∑ i, a i y) from by
    funext y
    simp only [Finset.sum_apply]] at hsum
  rw [hsum]
  simp only [hda, hdP, hdQ, map_add, add_apply, Finset.sum_add_distrib, P, Q, frame] at hc ⊢
  linarith


/-- Native Ricci contraction in the original orthonormal frame, with the
curvature sign fixed by the actual connection commutator. -/
theorem ricci_eq_frame_sum (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensorBilin g x v w = ∑ i,
      g.inner x (riemannOp (LeviCivita g) x v (frame g x i) (frame g x i)) w := by
  rw [ricciTensorBilin_apply, trace_eq_ortho_sum g x _ (frame g x) (frame_orthonormal g x)]
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x (riemannOp (LeviCivita g) x (frame g x i) v w) (frame g x i) = _
  rw [g.symm x (riemannOp (LeviCivita g) x v (frame g x i) (frame g x i)),
    riemannOp_swap (LeviCivita g) x v (frame g x i) (frame g x i), map_neg]
  have hh := riemannOp_metric_skew g x (frame g x i) v (frame g x i) w
  rw [g.symm x (frame g x i)] at hh
  rw [g.symm x w]
  linarith

omit [FiniteDimensional ℝ F] [T2Space N] [BoundarylessManifold J N] in
/-- The contracted source-curvature action is precisely the originally defined
Ricci/differential pairing. -/
theorem sourceRicci_eq_curvature_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) :
    sourceRicci g h f x = ∑ i, ∑ j, h.inner (f x)
      (mfderiv I J f x (riemannOp (LeviCivita g) x (frame g x i) (frame g x j) (frame g x j)))
      (mfderiv I J f x (frame g x i)) := by
  classical
  unfold sourceRicci
  apply Finset.sum_congr rfl
  intro i _
  have hex (j : Fin (Module.finrank ℝ E)) :
      h.inner (f x)
        (mfderiv I J f x (riemannOp (LeviCivita g) x (frame g x i) (frame g x j) (frame g x j)))
        (mfderiv I J f x (frame g x i)) = ∑ k,
        g.inner x (riemannOp (LeviCivita g) x (frame g x i) (frame g x j) (frame g x j))
          (frame g x k) * h.inner (f x) (mfderiv I J f x (frame g x k))
            (mfderiv I J f x (frame g x i)) := by
    conv_lhs => rw [eq_sum_frame g x
      (riemannOp (LeviCivita g) x (frame g x i) (frame g x j) (frame g x j))]
    rw [map_sum, map_sum]
    simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [g.symm x (frame g x k)]
  simp only [hex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, ← ricci_eq_frame_sum g x (frame g x i) (frame g x k), h.symm]

/-- Tracing the actual second energy differential gives the Hessian square and
covariant-third-jet trace, with no auxiliary normal-coordinate hypothesis. -/
theorem laplacian_energy_jet_trace (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M) :
    laplacian (LeviCivita g) g (energy g h f) x = jetEnergy g h f x + ∑ i, ∑ j,
      h.inner (f x)
        (covariantJetOn g h f (smoothOrthoFrame g x j) (smoothOrthoFrame g x j)
          (smoothOrthoFrame g x i) x) (mfderiv I J f x (frame g x i)) := by
  rw [laplacian_eq_frame_derivatives g _ (energy_contMDiff g h f hf)]
  have hterm (j : Fin (Module.finrank ℝ E)) := energy_second_derivative g h f hf
    (smoothOrthoFrame g x j) (smoothOrthoFrame g x j) (frame_field_contMDiff g x j) x
  change (∑ j, (mvfderiv I (fun y => mvfderiv I (energy g h f) y (smoothOrthoFrame g x j y))
    x (smoothOrthoFrame g x j x) - mvfderiv I (energy g h f) x
      (LeviCivita g (smoothOrthoFrame g x j) x (smoothOrthoFrame g x j x)))) = _
  simp only [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => h.inner (f x)
    (covariantJetOn g h f (smoothOrthoFrame g x j) (smoothOrthoFrame g x j)
      (smoothOrthoFrame g x i) x) (mfderiv I J f x (frame g x i)))]
  change _ + jetEnergy g h f x = _
  exact add_comm _ _

/-- The full static Bochner identity for every actual smooth map. Harmonicity
is not assumed, and the actual tension derivative remains in the formula. -/
theorem laplacian_energy (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M) :
    laplacian (LeviCivita g) g (energy g h f) x = jetEnergy g h f x + sourceRicci g h f x -
      targetCurvature g h f x + ∑ i, h.inner (f x)
        (alongMap h f (tension g h f) x (frame g x i)) (mfderiv I J f x (frame g x i)) := by
  classical
  have hC (i j : Fin (Module.finrank ℝ E)) :
      covariantJetOn g h f (smoothOrthoFrame g x j) (smoothOrthoFrame g x j)
          (smoothOrthoFrame g x i) x =
        covariantJetOn g h f (smoothOrthoFrame g x i) (smoothOrthoFrame g x j)
          (smoothOrthoFrame g x j) x -
        riemannOp (LeviCivita h) (f x) (mfderiv I J f x (frame g x i))
          (mfderiv I J f x (frame g x j)) (mfderiv I J f x (frame g x j)) +
        mfderiv I J f x
          (riemannOp (LeviCivita g) x (frame g x i) (frame g x j) (frame g x j)) := by
    have hc := mapJet_covariant_commutator g h f hf (smoothOrthoFrame g x i)
      (smoothOrthoFrame g x j) (smoothOrthoFrame g x j)
      (frame_field_contMDiff g x i) (frame_field_contMDiff g x j)
      (frame_field_contMDiff g x j) x
    change covariantJetOn g h f (smoothOrthoFrame g x i) (smoothOrthoFrame g x j)
      (smoothOrthoFrame g x j) x - covariantJetOn g h f (smoothOrthoFrame g x j)
      (smoothOrthoFrame g x i) (smoothOrthoFrame g x j) x = _ at hc
    rw [covariantJetOn_symm g h f hf (smoothOrthoFrame g x j)] at hc
    have hh := congrArg (fun z =>
      covariantJetOn g h f (smoothOrthoFrame g x i) (smoothOrthoFrame g x j)
        (smoothOrthoFrame g x j) x - z) hc
    convert hh using 1 <;> abel
  have ht (i : Fin (Module.finrank ℝ E)) :
      h.inner (f x) (alongMap h f (tension g h f) x (frame g x i))
        (mfderiv I J f x (frame g x i)) = ∑ j, h.inner (f x)
        (covariantJetOn g h f (smoothOrthoFrame g x i) (smoothOrthoFrame g x j)
          (smoothOrthoFrame g x j) x) (mfderiv I J f x (frame g x i)) := by
    rw [show frame g x i = smoothOrthoFrame g x i x from rfl,
      alongMap_tension g h f hf (smoothOrthoFrame g x i), map_sum, sum_apply]
  rw [laplacian_energy_jet_trace g h f hf]
  simp only [hC, map_add, map_sub, add_apply, sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sourceRicci_eq_curvature_sum]
  simp only [ht, targetCurvature]
  ring


/-- The entire approved static map-energy family, with the arbitrary-map
Bochner formula preceding the holomorphic specializations. -/
theorem staticContract : StaticContract (I := I) (J := J) (M := M) (N := N) := by
  intro g h f hf
  refine ⟨energy_contMDiff g h f hf, log_energy_contMDiff g h f hf,
    (fun x => ⟨energy_nonneg g h f x, jetEnergy_nonneg g h f x⟩),
    mvfderiv_energy g h f hf, laplacian_energy g h f hf, ?_⟩
  intro JM JN hhol
  refine ⟨mapJet_complex_linear g h JM JN f hhol, tension_eq_zero g h JM JN f hhol,
    differentialNormSq_energy_le g h JM JN f hhol,
    differentialNormSq_energy_eq_zero g h JM JN f hhol, ?_⟩
  exact ⟨fundamentalForm g JM, fundamentalForm h JN, fundamentalForm_apply g JM,
    fundamentalForm_apply h JN, fundamentalForm_trace g h JM JN f hhol⟩

/-- Harmonicity removes the actual tension term from the full Bochner identity. -/
theorem laplacian_energy_holomorphic (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (JM : ParallelComplexStructure g)
    (JN : ParallelComplexStructure h) (f : M → N) (hf : IsHolomorphicFor g h JM JN f) (x : M) :
    laplacian (LeviCivita g) g (energy g h f) x =
      jetEnergy g h f x + sourceRicci g h f x - targetCurvature g h f x := by
  rw [laplacian_energy g h f hf.1]
  have ht : tension g h f = fun _ => 0 := funext (tension_eq_zero g h JM JN f hf)
  rw [ht]
  simp only [alongMap, map_zero, mvfderiv_const, zero_apply, add_zero,
    Finset.sum_const_zero]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [T2Space N]
    [BoundarylessManifold J N] in
/-- Exact rank-safe spatial logarithmic identity for the original positive 1+S. -/
theorem laplacian_log_energy (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M) :
    laplacian (LeviCivita g) g (fun y => Real.log (1 + energy g h f y)) x =
      laplacian (LeviCivita g) g (energy g h f) x / (1 + energy g h f x) -
        differentialNormSq g (energy g h f) x / (1 + energy g h f x)^2 := by
  have hs := energy_contMDiff g h f hf
  have ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => 1 + energy g h f y) := contMDiff_const.add hs
  have hp (y : M) : 0 < 1 + energy g h f y := by linarith [energy_nonneg g h f y]
  have hl := laplacian_log (LeviCivita g) g (ha.mdifferentiable (by simp)) hp
    (gradientFun_mdiffAt g ha x)
  rw [laplacian_add_const (LeviCivita g) g 1
      (Filter.Eventually.of_forall (hs.mdifferentiable (by simp))) (gradientFun_mdiffAt g hs x),
    gradientFun_add g mdifferentiableAt_const (hs.mdifferentiable (by simp) x),
    gradientFun_const, zero_add] at hl
  simpa only [differentialNormSq, div_eq_mul_inv, mul_comm] using hl

omit [T2Space N] [BoundarylessManifold J N] in
/-- Time differentiation of log(1+S) uses the produced inverse-metric derivative. -/
theorem hasDerivAt_log_energy (g : ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M) (t : ℝ)
    (hg : ∀ v w, HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensorBilin (g t) x v w) t) :
    HasDerivAt (fun s => Real.log (1 + energy (g s) h f x))
      (sourceRicci (g t) h f x / (1 + energy (g t) h f x)) t := by
  have hp : 0 < 1 + energy (g t) h f x := by linarith [energy_nonneg (g t) h f x]
  exact ((hasDerivAt_energy g h f x t hg).const_add 1).log hp.ne'

/-- Scalar algebra behind the sharp logarithmic Schwarz bound. The differential
bound is used with coefficient one; no division by S occurs. -/
private theorem schwarz_scalar_estimate (S N Q D κ : ℝ) (hS : 0 ≤ S) (hκ : 0 ≤ κ)
    (hD : D ≤ S * N) (hQ : Q ≤ 4 * κ * S ^ 2) :
    (-N + Q) / (1 + S) + D / (1 + S)^2 ≤ 4 * κ * S - N / (1 + S)^2 := by
  have hp : 0 < 1 + S := by linarith
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  have hqm := mul_le_mul_of_nonneg_right hQ hp.le
  have hkS := mul_nonneg hκ hS
  have hkS2 := mul_nonneg hκ (sq_nonneg S)
  field_simp
  nlinarith

/-- The full approved evolving-metric family: actual inverse differentiation,
Ricci cancellation, exact logarithmic evolution and the coefficient-four
Schwarz estimate, all valid through rank loss. -/
theorem evolutionContract : EvolutionContract (I := I) (J := J) (M := M) (N := N) := by
  intro a b _hab g h f JM JN hg hhol
  have htime (t : ℝ) (ht : t ∈ Ioo a b) (x : M) := hasDerivAt_energy g h f x t (hg t ht x)
  have hexact (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      deriv (fun s => energy (g s) h f x) t -
        laplacian (LeviCivita (g t)) (g t) (energy (g t) h f) x =
        -jetEnergy (g t) h f x + targetCurvature (g t) h f x := by
    rw [(htime t ht x).deriv, laplacian_energy_holomorphic (g t) h (JM t ht) JN f (hhol t ht)]
    ring
  have hlog (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      deriv (fun s => Real.log (1 + energy (g s) h f x)) t -
        laplacian (LeviCivita (g t)) (g t) (fun y => Real.log (1 + energy (g t) h f y)) x =
        (-jetEnergy (g t) h f x + targetCurvature (g t) h f x) / (1 + energy (g t) h f x) +
          differentialNormSq (g t) (energy (g t) h f) x / (1 + energy (g t) h f x)^2 := by
    rw [(hasDerivAt_log_energy g h f x t (hg t ht x)).deriv,
      laplacian_log_energy (g t) h f (hhol t ht).1,
      laplacian_energy_holomorphic (g t) h (JM t ht) JN f (hhol t ht)]
    ring
  refine ⟨?_, htime, hexact, hlog, ?_⟩
  · intro t ht x i j
    exact hasDerivAt_chartGramMatrix_inv g x t (hg t ht x) i j
  · intro κ hκ t ht x
    have hQ := targetCurvature_le (g t) h f κ hκ x
    refine ⟨hQ, ?_⟩
    rw [hlog t ht x]
    exact schwarz_scalar_estimate _ _ _ _ _ (energy_nonneg (g t) h f x) hκ.1
      (differentialNormSq_energy_le (g t) h (JM t ht) JN f (hhol t ht) x) hQ

/-- The original curved jet, static and evolving native family. -/
theorem nativeContract : NativeContract (I := I) (J := J) (M := M) (N := N) :=
  ⟨jetContract, staticContract, evolutionContract⟩

/-- Compact target curvature constants are produced independently of every map. -/
theorem compactTargetContract [J.Boundaryless] : CompactTargetContract (J := J) (N := N) := by
  intro hcompact h
  exact exists_targetCurvatureBound h


omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space N] [BoundarylessManifold J N] in
/-- The energy trace in any finite physical orthonormal basis, without an index-cardinality cast. -/
theorem energy_eq_basis_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    energy g h f x = (1 / 2 : ℝ) * ∑ i,
      h.inner (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b i)) := by
  let df := mfderiv I J f x
  let A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace J (f x)) ℝ).flip df).comp
      ((h.inner (f x)).comp df)
  have hh := (scalar_bilinear_trace g x A (smoothOrthoFrameBasis g x)
    (fun i j => by simpa only [smoothOrthoFrameBasis_apply, frame] using
      frame_orthonormal g x i j)).symm.trans (scalar_bilinear_trace g x A b hb)
  simpa only [smoothOrthoFrameBasis_apply, frame, energy, A, df,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply] using
    congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) hh

omit [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N] in
/-- The genuine squared Hessian has the same double trace in every finite physical basis. -/
theorem jetEnergy_eq_basis_sum (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    jetEnergy g h f x = ∑ i, ∑ j,
      h.inner (f x) (mapJet g h f x (b i) (b j)) (mapJet g h f x (b i) (b j)) := by
  classical
  have tr (L : TangentSpace I x →L[ℝ] TangentSpace J (f x)) :
      (∑ i, h.inner (f x) (L (frame g x i)) (L (frame g x i))) =
        ∑ i, h.inner (f x) (L (b i)) (L (b i)) := by
    let A := ((ContinuousLinearMap.compL ℝ (TangentSpace I x)
      (TangentSpace J (f x)) ℝ).flip L).comp ((h.inner (f x)).comp L)
    simpa only [smoothOrthoFrameBasis_apply, frame, A, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] using
      (scalar_bilinear_trace g x A (smoothOrthoFrameBasis g x)
      (fun i j => by simpa only [smoothOrthoFrameBasis_apply, frame] using
      frame_orthonormal g x i j)).symm.trans (scalar_bilinear_trace g x A b hb)
  have t1 (v : TangentSpace I x) := tr (mapJetBilinear g h f x v)
  have t2 (v : TangentSpace I x) := tr ((mapJetBilinear g h f x).flip v)
  simp only [mapJetBilinear_apply g h f hf] at t1
  simp only [ContinuousLinearMap.flip_apply, mapJetBilinear_apply g h f hf] at t2
  rw [jetEnergy]
  simp_rw [t1]
  rw [Finset.sum_comm]
  simp_rw [t2]
  rw [Finset.sum_comm]


end Geometry


section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The native Euclidean Levi-Civita derivative is the literal real derivative. -/
theorem leviCivita_euclidean {Y : V → V} {x : V}
    (hY : DifferentiableAt ℝ Y x) (v : V) :
    LeviCivita (euclideanMetric (E := V)) Y x v = fderiv ℝ Y x v := by
  have hm : DifferentialGeometry.Geometry.conformalEuclideanMetric (fun _ : V => 0)
      contDiff_const = euclideanMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    change Real.exp (2 * 0) * inner ℝ a b = inner ℝ a b
    simp
  have hd := DifferentialGeometry.Geometry.leviCivita_conformalEuclidean
    (f := fun _ : V => 0) contDiff_const hY v
  rw [hm] at hd
  simpa [DifferentialGeometry.Geometry.conformalEuclideanCorrection] using hd

omit [FiniteDimensional ℝ V] in
/-- The Euclidean target pullback connection has zero actual connection form. -/
theorem alongMap_euclidean (f : V → W) (Z : V → W) (x v : V) :
    alongMap (I := 𝓘(ℝ, V)) (euclideanMetric (E := W)) f Z x v = fderiv ℝ Z x v := by
  have hc (y a b : W) : (LeviCivita (euclideanMetric (E := W))).connectionForm
      (trivializationAt W (TangentSpace 𝓘(ℝ, W)) y) y a b = 0 := by
    erw [CovariantDerivative.connectionForm_apply _ _
      (mem_baseSet_trivializationAt W (TangentSpace 𝓘(ℝ, W)) y)]
    simp only [TangentBundle.symmL_model_space, TangentBundle.continuousLinearMapAt_model_space]
    change LeviCivita (euclideanMetric (E := W)) (fun _ => b) y a = 0
    rw [leviCivita_euclidean (differentiableAt_const _)]
    change fderiv ℝ (fun _ : W => b) y a = (0 : W)
    simp
  simp only [alongMap, TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  change mvfderiv 𝓘(ℝ, V) Z x v + _ = _
  erw [hc]
  rw [add_zero, mvfderiv_eq_fderiv]
  rfl

/-- On the Euclidean models the actual covariant Hessian is the literal second derivative. -/
theorem mapJet_euclidean (f : V → W) (hf : ContDiff ℝ ∞ f) (x v w : V) :
    mapJet (euclideanMetric (E := V)) (euclideanMetric (E := W)) f x v w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hw : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  erw [mapJet_eq_extension (euclideanMetric (E := V)) (euclideanMetric (E := W))
    f hf.contMDiff (fun _ => w) hw,
    alongMap_euclidean, leviCivita_euclidean (differentiableAt_const _)]
  erw [fderiv_const, zero_apply, map_zero, sub_zero]
  have heq : (fun y : V => (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f y w : W)) =
      fun y => fderiv ℝ f y w := by
    funext y
    rw [mfderiv_eq_fderiv]
    rfl
  exact congrArg (fun F : V → W => fderiv ℝ F x v) heq

end Euclidean

/-- Canonical real paired basis of the existing complex Euclidean model. -/
def modelRealBasis (n : ℕ) : OrthonormalBasis ((_ : Fin n) × Fin 2) ℝ (Model n) :=
  Pi.orthonormalBasis (fun _ : Fin n => Complex.orthonormalBasisOneI)

/-- The first vector in each pair is the original complex unit vector. -/
theorem modelRealBasis_zero (n : ℕ) (i : Fin n) :
    modelRealBasis n ⟨i, 0⟩ = HolomorphicMapEnergy.unit n i := by
  simp [modelRealBasis, HolomorphicMapEnergy.unit, EuclideanSpace.basisFun_apply]

/-- The second vector in each pair is its actual multiplication by i. -/
theorem modelRealBasis_one (n : ℕ) (i : Fin n) :
    modelRealBasis n ⟨i, 1⟩ = complexJ n (HolomorphicMapEnergy.unit n i) := by
  ext j
  simp [modelRealBasis, HolomorphicMapEnergy.unit, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]


/-- Manifold differentiation on normed models agrees with the actual real derivative. -/
theorem mfderiv_model_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V → W) (x v : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x v = fderiv ℝ f x v := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- Exact energy comparison with the frozen complex Euclidean energy. -/
theorem energy_euclidean {n m : ℕ} (f : Model n → Model m)
    (hf : Differentiable ℂ f) (x : Model n) :
    energy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x =
      HolomorphicMapEnergy.energy f x := by
  let b := (modelRealBasis n).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  have hb (i j) : (euclideanMetric (E := Model n)).inner x (b i) (b j) =
      if i = j then 1 else 0 := by
    change inner ℝ (modelRealBasis n i) (modelRealBasis n j) = _
    exact (orthonormal_iff_ite.mp (modelRealBasis n).orthonormal) i j
  rw [energy_eq_basis_sum _ _ f x b hb]
  change (1 / 2 : ℝ) * ∑ i, inner ℝ
    (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model m) f x (modelRealBasis n i))
    (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model m) f x (modelRealBasis n i)) = _
  simp only [mfderiv_model_apply, Fintype.sum_sigma,
    Fin.sum_univ_two, modelRealBasis_zero, modelRealBasis_one]
  change (1 / 2 : ℝ) * ∑ i : Fin n,
    (inner ℝ (fderiv ℝ f x (HolomorphicMapEnergy.unit n i))
      (fderiv ℝ f x (HolomorphicMapEnergy.unit n i)) +
    inner ℝ (fderiv ℝ f x (complexJ n (HolomorphicMapEnergy.unit n i)))
      (fderiv ℝ f x (complexJ n (HolomorphicMapEnergy.unit n i)))) = _
  simp only [real_inner_self_eq_norm_sq]
  have hh := HolomorphicMapEnergy.realEnergy_eq (hf x)
  change _ = 2 * HolomorphicMapEnergy.energy f x at hh
  rw [show (∑ i : Fin n, (‖fderiv ℝ f x (HolomorphicMapEnergy.unit n i)‖^2 +
    ‖fderiv ℝ f x (complexJ n (HolomorphicMapEnergy.unit n i))‖^2)) =
      2 * HolomorphicMapEnergy.energy f x from hh]
  ring


/-- The Euclidean covariant Hessian is the actual complex second derivative
on a holomorphic map; this computes the real-to-complex normalization. -/
theorem mapJet_euclidean_complex {n m : ℕ} (f : Model n → Model m)
    (hf : ContDiff ℂ ∞ f) (x v w : Model n) :
    mapJet (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x v w =
      fderiv ℂ (fderiv ℂ f) x v w := by
  rw [mapJet_euclidean f (hf.restrict_scalars ℝ)]
  have hdf : ContDiff ℂ ∞ (fderiv ℂ f) := hf.fderiv_right (by simp)
  have hw : Differentiable ℂ (fun y => fderiv ℂ f y w) :=
    (hdf.clm_apply contDiff_const).differentiable (by simp)
  have heq : (fun y => fderiv ℝ f y w) = fun y => fderiv ℂ f y w := by
    funext y
    rw [(hf.differentiable (by simp) y).fderiv_restrictScalars ℝ]
    rfl
  rw [heq, (hw x).fderiv_restrictScalars ℝ,
    fderiv_clm_apply (hdf.differentiable (by simp) x) (differentiableAt_const _)]
  simp
  rfl

/-- The full real squared Hessian trace is four times the frozen complex trace. -/
theorem jetEnergy_euclidean {n m : ℕ} (f : Model n → Model m)
    (hf : ContDiff ℂ ∞ f) (x : Model n) :
    jetEnergy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x =
      4 * HolomorphicMapEnergy.jetEnergy f x := by
  let b := (modelRealBasis n).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  have hb (i j) : (euclideanMetric (E := Model n)).inner x (b i) (b j) =
      if i = j then 1 else 0 := by
    change inner ℝ (modelRealBasis n i) (modelRealBasis n j) = _
    exact (orthonormal_iff_ite.mp (modelRealBasis n).orthonormal) i j
  rw [jetEnergy_eq_basis_sum _ _ f (hf.restrict_scalars ℝ).contMDiff x b hb]
  change (∑ i, ∑ j, inner ℝ
    (mapJet (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x
      (modelRealBasis n i) (modelRealBasis n j))
    (mapJet (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x
      (modelRealBasis n i) (modelRealBasis n j))) = _
  simp only [mapJet_euclidean_complex f hf]
  change (∑ i, ∑ j, inner ℝ
    (fderiv ℂ (fderiv ℂ f) x (modelRealBasis n i) (modelRealBasis n j))
    (fderiv ℂ (fderiv ℂ f) x (modelRealBasis n i) (modelRealBasis n j))) = _
  simp only [real_inner_self_eq_norm_sq, Fintype.sum_sigma, Fin.sum_univ_two,
    modelRealBasis_zero, modelRealBasis_one, complexJ_apply, map_smul,
    smul_apply, norm_smul, Complex.norm_I, one_mul]
  have hdf : ContDiff ℂ ∞ (fderiv ℂ f) := hf.fderiv_right (by simp)
  have hs (i j : Fin n) : HolomorphicMapEnergy.second f i j x =
      fderiv ℂ (fderiv ℂ f) x (HolomorphicMapEnergy.unit n j) (HolomorphicMapEnergy.unit n i) := by
    change fderiv ℂ (fun y => fderiv ℂ f y (HolomorphicMapEnergy.unit n i)) x
      (HolomorphicMapEnergy.unit n j) = _
    rw [fderiv_clm_apply (hdf.differentiable (by simp) x) (differentiableAt_const _)]
    simp
  simp only [HolomorphicMapEnergy.jetEnergy, hs, ← two_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- Exact compatibility with the already frozen flat calculation; no replacement proof. -/
def FlatBridgeContract : Prop := ∀ (n m : ℕ) (f : Model n → Model m),
  ContDiff ℂ ∞ f → ∀ x,
  energy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x =
    HolomorphicMapEnergy.energy f x ∧
  jetEnergy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) f x =
    4 * HolomorphicMapEnergy.jetEnergy f x

/-- Both literal flat identities, including the dimension-zero case. -/
theorem flatBridgeContract : FlatBridgeContract := by
  intro n m f hf x
  exact ⟨energy_euclidean f (hf.differentiable (by simp)) x, jetEnergy_euclidean f hf x⟩


section Plane
open DifferentialGeometry.Geometry

/-- Complex-coordinate coefficient of the actual conformal Levi-Civita connection. -/
def planeConnectionCoefficient (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ φ z 1 : ℂ) - Complex.I * (fderiv ℝ φ z Complex.I : ℂ)

private theorem plane_real_inner (v w : ℂ) :
    inner ℝ v w = v.re * w.re + v.im * w.im := by
  simp [Complex.inner, Complex.mul_re, mul_comm]

private theorem plane_covector (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L Complex.I := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The native conformal correction is complex bilinear in its two vector slots. -/
theorem conformalCorrection_complex (φ : ℂ → ℝ) (z v w : ℂ) :
    conformalEuclideanCorrection φ z v w = planeConnectionCoefficient φ z * v * w := by
  rw [conformalEuclideanCorrection, planeConnectionCoefficient,
    plane_covector (fderiv ℝ φ z) v, plane_covector (fderiv ℝ φ z) w, plane_real_inner]
  apply Complex.ext <;>
    simp only [Complex.add_re,
      Complex.sub_re, Complex.smul_re, Complex.add_im, Complex.sub_im, Complex.smul_im,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      DifferentialGeometry.Analysis.gradient_complex_re,
      DifferentialGeometry.Analysis.gradient_complex_im] <;> ring

/-- Explicit native Levi-Civita formula on any smooth conformal complex plane. -/
theorem leviCivita_plane (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (Y : ℂ → ℂ) {z : ℂ} (hY : DifferentiableAt ℝ Y z) (v : ℂ) :
    LeviCivita (conformalEuclideanMetric φ hφ) Y z v =
      fderiv ℝ Y z v + planeConnectionCoefficient φ z * v * Y z := by
  rw [leviCivita_conformalEuclidean hφ hY, conformalCorrection_complex]

/-- Actual multiplication by i on the real tangent model of the complex plane. -/
def planeJ : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- The native tangent-map expression is literal complex multiplication. -/
theorem planeJ_apply (v : ℂ) : planeJ v = Complex.I * v := rfl


/-- Multiplication by i commutes with the actual conformal Levi-Civita derivative. -/
theorem leviCivita_plane_J (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (Y : ℂ → ℂ) (hY : ContDiff ℝ ∞ Y) (z v : ℂ) :
    LeviCivita (conformalEuclideanMetric φ hφ) (fun y => planeJ (Y y)) z v =
      planeJ (LeviCivita (conformalEuclideanMetric φ hφ) Y z v) := by
  have hd := hY.differentiable (by simp) z
  change LeviCivita (conformalEuclideanMetric φ hφ) (fun y => Complex.I * Y y) z v = _
  erw [leviCivita_plane φ hφ _ (hd.const_mul _), leviCivita_plane φ hφ _ hd,
    fderiv_const_mul hd]
  change Complex.I * fderiv ℝ Y z v + planeConnectionCoefficient φ z * v * (Complex.I * Y z) =
    Complex.I * (fderiv ℝ Y z v + planeConnectionCoefficient φ z * v * Y z)
  ring

/-- Every smooth conformal plane carries the actual parallel complex structure. -/
def planeParallelComplex (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ParallelComplexStructure (conformalEuclideanMetric φ hφ) where
  field := fun _ => planeJ
  square := by
    change ∀ (_z : ℂ) (v : ℂ), planeJ (planeJ v) = -v
    intro z v
    simp [planeJ_apply, ← mul_assoc]
  isometry := by
    change ∀ z (v w : ℂ), Real.exp (2 * φ z) * inner ℝ (planeJ v) (planeJ w) =
      Real.exp (2 * φ z) * inner ℝ v w
    intro z v w
    congr 1
    simp only [planeJ_apply, plane_real_inner, Complex.I_mul]
    ring
  smooth := by
    intro p
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_proj _, ?_⟩
    have hh := (planeJ.contDiff (n := ∞)).contMDiff.comp
      (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ))
    simp only [trivializationAt_model_space_apply]
    convert! hh.contMDiffAt using 1
  parallel := by
    intro Y hY z v
    exact leviCivita_plane_J φ hφ Y (contMDiff_vectorSpace_iff_contDiff.mp hY) z v


/-- Smooth conformal potential of the literal round stereographic metric. -/
def roundPotential (z : ℂ) : ℝ := Real.log 2 - Real.log (1 + Complex.normSq z)

private theorem plane_normSq_smooth : ContDiff ℝ ∞ Complex.normSq := by
  have he : (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 :=
    funext Complex.normSq_eq_norm_sq
  rw [he]
  exact contDiff_id.norm_sq ℂ

private theorem plane_q_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

/-- Smoothness of the actual round potential on the entire complex plane. -/
theorem roundPotential_smooth : ContDiff ℝ ∞ roundPotential :=
  contDiff_const.sub ((contDiff_const.add plane_normSq_smooth).log (fun z => (plane_q_pos z).ne'))

/-- The conformal factor has exactly the required normalization four. -/
theorem exp_two_roundPotential (z : ℂ) :
    Real.exp (2 * roundPotential z) = 4 / (1 + Complex.normSq z)^2 := by
  rw [two_mul, Real.exp_add]
  simp only [roundPotential, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (plane_q_pos z)]
  field_simp [(plane_q_pos z).ne']
  ring

/-- The actual native round metric, with no curvature premise. -/
def roundMetric : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ :=
  conformalEuclideanMetric roundPotential roundPotential_smooth

/-- Literal round metric pairings. -/
theorem roundMetric_inner (z v w : ℂ) :
    roundMetric.inner z v w = 4 / (1 + Complex.normSq z)^2 * inner ℝ v w := by
  change Real.exp (2 * roundPotential z) * inner ℝ v w = _
  rw [exp_two_roundPotential]

private theorem plane_normSq_fderiv (z : ℂ) :
    fderiv ℝ Complex.normSq z = 2 • innerSL ℝ z := by
  have he : (Complex.normSq : ℂ → ℝ) = fun y => ‖y‖ ^ 2 :=
    funext Complex.normSq_eq_norm_sq
  rw [he, fderiv_norm_sq_apply]

private theorem plane_q_fderiv (z v : ℂ) :
    fderiv ℝ (fun y : ℂ => 1 + Complex.normSq y) z v = 2 * inner ℝ z v := by
  rw [fderiv_const_add, plane_normSq_fderiv]
  change (2 : ℕ) • inner ℝ z v = 2 * inner ℝ z v
  simp only [two_smul, two_mul]

/-- Explicit derivative of the smooth stereographic potential. -/
theorem roundPotential_fderiv (z v : ℂ) :
    fderiv ℝ roundPotential z v = -2 * inner ℝ z v / (1 + Complex.normSq z) := by
  have hq : DifferentiableAt ℝ (fun y : ℂ => 1 + Complex.normSq y) z :=
    (contDiff_const.add plane_normSq_smooth).differentiable (by simp) z
  have hd := (hasFDerivAt_const (Real.log 2) z).sub (hq.hasFDerivAt.log (plane_q_pos z).ne')
  change HasFDerivAt roundPotential _ z at hd
  rw [hd.fderiv]
  simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul, plane_q_fderiv]
  ring

private theorem plane_q_laplacian (z : ℂ) :
    Laplacian.laplacian (fun y : ℂ => 1 + Complex.normSq y) z = 4 := by
  rw [DifferentialGeometry.Analysis.laplacian_complex_eq_fderiv]
  have hdf : fderiv ℝ (fun y : ℂ => 1 + Complex.normSq y) =
      ⇑((2 : ℝ) • innerSL ℝ (E := ℂ)) := by
    funext y
    rw [fderiv_const_add, plane_normSq_fderiv]
    ext v
    change (2 : ℕ) • inner ℝ y v = (2 : ℝ) * inner ℝ y v
    simp only [two_smul, two_mul]
  rw [hdf]
  have h2 := ((2 : ℝ) • innerSL ℝ (E := ℂ)).hasFDerivAt.fderiv (x := z)
  rw [h2]
  change 2 * inner ℝ (1 : ℂ) 1 + 2 * inner ℝ Complex.I Complex.I = 4
  norm_num [plane_real_inner]

/-- The actual Euclidean Laplacian of the round potential. -/
theorem roundPotential_laplacian (z : ℂ) :
    Laplacian.laplacian roundPotential z = -4 / (1 + Complex.normSq z)^2 := by
  have hq : ContDiffAt ℝ 2 (fun y : ℂ => 1 + Complex.normSq y) z :=
    (contDiff_const.add plane_normSq_smooth).contDiffAt.of_le (by simp)
  have hl := DifferentialGeometry.Analysis.laplacian_log hq (plane_q_pos z).ne'
  have hs := (contDiffAt_const (c := Real.log 2)).laplacian_sub
    (hq.log (plane_q_pos z).ne')
  change Laplacian.laplacian roundPotential z = _ at hs
  rw [hs, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_sub, hl, plane_q_laplacian]
  simp only [plane_q_fderiv, plane_real_inner, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hn := Complex.normSq_apply z
  field_simp [(plane_q_pos z).ne']
  nlinarith

/-- Curvature one is derived from the native conformal curvature theorem. -/
theorem roundMetric_gaussian (z : ℂ) : planeGaussianCurvature roundMetric z = 1 := by
  rw [roundMetric, planeGaussianCurvature_conformal, roundPotential_laplacian]
  rw [show -2 * roundPotential z = -(2 * roundPotential z) by ring,
    Real.exp_neg, exp_two_roundPotential]
  field_simp [(plane_q_pos z).ne']

/-- The exact compact chart comparison basis, built from the native real complex basis. -/
def planeMetricBasis (φ : ℂ → ℝ) (z : ℂ) : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z) :=
  (Complex.basisOneI.map (LinearEquiv.smulOfNeZero ℝ ℂ (Real.exp (-φ z))
    (Real.exp_ne_zero _))).map (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toLinearEquiv

/-- The basis consists of the two scaled coordinate vectors. -/
theorem planeMetricBasis_apply (φ : ℂ → ℝ) (z : ℂ) (i : Fin 2) :
    planeMetricBasis φ z i = Real.exp (-φ z) • Complex.basisOneI i := rfl

private theorem exp_conformal_cancel (u : ℝ) :
    Real.exp (2*u) * Real.exp (-u) * Real.exp (-u) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add]
  convert Real.exp_zero using 2
  ring

/-- Physical orthonormality is proved for the same conformal metric. -/
theorem planeMetricBasis_orthonormal (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    ∀ i j, (conformalEuclideanMetric φ hφ).inner z
      (planeMetricBasis φ z i) (planeMetricBasis φ z j) = if i = j then 1 else 0 := by
  intro i j
  change Real.exp (2 * φ z) * inner ℝ
    (Real.exp (-φ z) • Complex.basisOneI i) (Real.exp (-φ z) • Complex.basisOneI j) = _
  rw [real_inner_smul_left, real_inner_smul_right]
  have ho := (orthonormal_iff_ite.mp Complex.orthonormalBasisOneI.orthonormal) i j
  change inner ℝ (Complex.basisOneI i) (Complex.basisOneI j) = _ at ho
  rw [ho]
  split_ifs <;> simp only [mul_one, mul_zero]
  · rw [← mul_assoc, exp_conformal_cancel]


/-- The actual scalar curvature of a conformal plane is twice its Gaussian curvature. -/
theorem plane_scalar_half (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    metricScalarAt (conformalEuclideanMetric φ hφ) z / 2 =
      planeGaussianCurvature (conformalEuclideanMetric φ hφ) z := by
  erw [planeGaussianCurvature,
    metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two _ Complex.finrank_real_complex]
  simp only [conformalEuclideanMetric_inner, plane_real_inner, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp [Real.exp_ne_zero]

/-- The round metric's curvature operator is derived on all native tangent vectors. -/
theorem roundMetric_riemann (z v w u : ℂ) :
    riemannOp (LeviCivita roundMetric) z v w u =
      roundMetric.inner z w u • v - roundMetric.inner z v u • w := by
  erw [riemannOp_eq_scalar_div_two_of_finrank_eq_two _ Complex.finrank_real_complex,
    plane_scalar_half roundPotential roundPotential_smooth, roundMetric_gaussian, one_smul]
  rfl

/-- Actual round Ricci pairings in the same tangent-space convention. -/
theorem roundMetric_ricci (z v w : ℂ) :
    ricciTensorBilin roundMetric z v w = roundMetric.inner z v w := by
  change ricciTensor roundMetric z v w = _
  erw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two _
    Complex.finrank_real_complex, plane_scalar_half roundPotential roundPotential_smooth,
    roundMetric_gaussian, one_mul]

/-- The round upper curvature constant is one, with no supplied curvature inequality. -/
theorem roundMetric_curvature_bound : TargetCurvatureBound roundMetric 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro z
  change ∀ (v w : ℂ), _
  intro v w
  erw [roundMetric_riemann]
  change Real.exp (2*roundPotential z) * inner ℝ
    (roundMetric.inner z w w • v - roundMetric.inner z v w • w) v ≤ _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  change Real.exp (2*roundPotential z) *
    ((Real.exp (2*roundPotential z) * inner ℝ w w) * inner ℝ v v -
     (Real.exp (2*roundPotential z) * inner ℝ v w) * inner ℝ w v) ≤
      1 * (Real.exp (2*roundPotential z) * inner ℝ v v) *
        (Real.exp (2*roundPotential z) * inner ℝ w w)
  rw [real_inner_comm w v]
  nlinarith [sq_nonneg (Real.exp (2*roundPotential z) * inner ℝ w v)]

/-- In the model trivialization, the actual target connection has its conformal coefficient. -/
theorem alongMap_plane (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (f Z : ℂ → ℂ) (z v : ℂ) :
    alongMap (I := 𝓘(ℝ, ℂ)) (conformalEuclideanMetric ψ hψ) f Z z v =
      fderiv ℝ Z z v + planeConnectionCoefficient ψ (f z) * fderiv ℝ f z v * Z z := by
  have hc (y a b : ℂ) : (LeviCivita (conformalEuclideanMetric ψ hψ)).connectionForm
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y) y a b =
        planeConnectionCoefficient ψ y * a * b := by
    erw [CovariantDerivative.connectionForm_apply _ _
      (mem_baseSet_trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y)]
    simp only [TangentBundle.symmL_model_space, TangentBundle.continuousLinearMapAt_model_space]
    change LeviCivita (conformalEuclideanMetric ψ hψ) (fun _ => b) y a = _
    rw [leviCivita_plane ψ hψ _ (differentiableAt_const _)]
    simp
    rfl
  simp only [alongMap, TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  erw [hc]
  rw [mvfderiv_eq_fderiv, mfderiv_model_apply]
  rfl

/-- Complex differentiation computes the actual real manifold differential on the plane. -/
theorem mfderiv_plane_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v = deriv f z * v := by
  rw [mfderiv_model_apply, hf.fderiv_restrictScalars ℝ]
  change fderiv ℂ f z v = _
  exact fderiv_eq_deriv_mul

/-- The complex-plane Cauchy--Riemann equation uses the produced parallel structures. -/
theorem plane_holomorphic (φ ψ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (f : ℂ → ℂ) (hf : ContDiff ℂ ∞ f) :
    IsHolomorphicFor (conformalEuclideanMetric φ hφ) (conformalEuclideanMetric ψ hψ)
      (planeParallelComplex φ hφ) (planeParallelComplex ψ hψ) f := by
  refine ⟨(hf.restrict_scalars ℝ).contMDiff, ?_⟩
  have hc (z v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (planeJ v) =
      planeJ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) := by
    erw [planeJ_apply, mfderiv_plane_holomorphic (hf.differentiable (by simp) z),
      mfderiv_plane_holomorphic (hf.differentiable (by simp) z), planeJ_apply]
    change deriv f z * (Complex.I * v) = Complex.I * (deriv f z * v)
    ring
  intro z v
  exact hc z v

private theorem plane_mul_inner (a v w : ℂ) :
    inner ℝ (a*v) (a*w) = Complex.normSq a * inner ℝ v w := by
  simp only [plane_real_inner, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Actual conformality of a holomorphic plane differential, including its zero set. -/
theorem plane_map_pairing (φ ψ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z v w : ℂ) :
    (conformalEuclideanMetric ψ hψ).inner (f z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z w) =
      (Real.exp (2*ψ (f z)) / Real.exp (2*φ z) * Complex.normSq (deriv f z)) *
        (conformalEuclideanMetric φ hφ).inner z v w := by
  change Real.exp (2*ψ (f z)) * inner ℝ
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z w) = _
  erw [mfderiv_plane_holomorphic (hf z), mfderiv_plane_holomorphic (hf z), plane_mul_inner]
  change _ = _ * (Real.exp (2*φ z) * inner ℝ v w)
  field_simp [Real.exp_ne_zero]

/-- The literal energy of a holomorphic conformal-plane map. -/
theorem energy_plane (φ ψ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) :
    energy (conformalEuclideanMetric φ hφ) (conformalEuclideanMetric ψ hψ) f z =
      Real.exp (2*ψ (f z)) / Real.exp (2*φ z) * Complex.normSq (deriv f z) := by
  rw [energy_eq_basis_sum _ _ f z (planeMetricBasis φ z) (planeMetricBasis_orthonormal φ hφ z)]
  have he (i : Fin 2) : (conformalEuclideanMetric ψ hψ).inner (f z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (planeMetricBasis φ z i))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (planeMetricBasis φ z i)) =
        Real.exp (2*ψ (f z)) / Real.exp (2*φ z) * Complex.normSq (deriv f z) := by
    erw [plane_map_pairing φ ψ hφ hψ f hf]
    rw [planeMetricBasis_orthonormal φ hφ z]
    simp
  simp only [he, Fin.sum_univ_two]
  ring

/-- The complex coefficient of the genuine covariant Hessian on two conformal planes. -/
def planeJetCoefficient (φ ψ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv f) z + planeConnectionCoefficient ψ (f z) * (deriv f z)^2 -
    planeConnectionCoefficient φ z * deriv f z

/-- The actual Hessian is computed from the two Levi-Civita connections and f's derivatives. -/
theorem mapJet_plane (φ ψ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (f : ℂ → ℂ) (hf : ContDiff ℂ ∞ f) (z v w : ℂ) :
    mapJet (conformalEuclideanMetric φ hφ) (conformalEuclideanMetric ψ hψ) f z v w =
      planeJetCoefficient φ ψ f z * v * w := by
  have hw : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hdf : ContDiff ℂ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hd := hf.differentiable (by simp)
  have hdd := hdf.differentiable (by simp)
  erw [mapJet_eq_extension _ _ f (hf.restrict_scalars ℝ).contMDiff (fun _ => w) hw,
    alongMap_plane, leviCivita_plane φ hφ _ (differentiableAt_const _)]
  erw [fderiv_const, zero_apply, zero_add]
  have heq : (fun y : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y w : ℂ)) =
      fun y => deriv f y * w := by
    funext y
    exact mfderiv_plane_holomorphic (hd y) w
  erw [heq]
  have hmul := ((hdd z).restrictScalars ℝ).hasFDerivAt.mul_const w
  rw [hmul.fderiv,
    (hd z).fderiv_restrictScalars ℝ, (hdd z).fderiv_restrictScalars ℝ]
  erw [mfderiv_plane_holomorphic (hd z), mfderiv_plane_holomorphic (hd z)]
  change w * (fderiv ℂ (deriv f) z v) +
      planeConnectionCoefficient ψ (f z) * (fderiv ℂ f z v) * (deriv f z * w) -
      deriv f z * (planeConnectionCoefficient φ z * v * w) = _
  simp only [fderiv_eq_deriv_mul, planeJetCoefficient]
  ring

private theorem plane_inner_self_normSq (v : ℂ) : inner ℝ v v = Complex.normSq v := by
  simp only [plane_real_inner, Complex.normSq_apply]

/-- The actual squared Hessian norm in the physical conformal-plane bases. -/
theorem jetEnergy_plane (φ ψ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (f : ℂ → ℂ) (hf : ContDiff ℂ ∞ f) (z : ℂ) :
    jetEnergy (conformalEuclideanMetric φ hφ) (conformalEuclideanMetric ψ hψ) f z =
      4 * Real.exp (2*ψ (f z)) * (Real.exp (-φ z))^4 *
        Complex.normSq (planeJetCoefficient φ ψ f z) := by
  rw [jetEnergy_eq_basis_sum _ _ f (hf.restrict_scalars ℝ).contMDiff z
    (planeMetricBasis φ z) (planeMetricBasis_orthonormal φ hφ z)]
  simp only [mapJet_plane φ ψ hφ hψ f hf, planeMetricBasis_apply,
    Fin.sum_univ_two, Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change (Real.exp (2*ψ (f z)) * inner ℝ (_ : ℂ) (_ : ℂ) +
    Real.exp (2*ψ (f z)) * inner ℝ (_ : ℂ) (_ : ℂ)) +
    (Real.exp (2*ψ (f z)) * inner ℝ (_ : ℂ) (_ : ℂ) +
      Real.exp (2*ψ (f z)) * inner ℝ (_ : ℂ) (_ : ℂ)) = _
  simp only [plane_inner_self_normSq, map_mul, Complex.real_smul, Complex.normSq_ofReal,
    Complex.normSq_I, mul_one]
  ring

/-- The actual round connection coefficient, retaining its complex conjugate. -/
theorem roundConnectionCoefficient (z : ℂ) :
    planeConnectionCoefficient roundPotential z = -2 * star z / (1 + Complex.normSq z) := by
  simp only [planeConnectionCoefficient, roundPotential_fderiv, plane_real_inner,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, zero_add]
  apply Complex.ext <;>
    simp [Complex.div_re, Complex.div_im]
  field_simp [(plane_q_pos z).ne']

/-- The same native Ricci contraction when its bilinear form is a scalar metric multiple. -/
theorem plane_sourceRicci (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (f : ℂ → ℂ)
    (z : ℂ) (ρ ell : ℝ)
    (hρ : ∀ v w, ricciTensorBilin g z v w = ρ * g.inner z v w)
    (hell : ∀ v w, h.inner (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z w) = ell * g.inner z v w) :
    sourceRicci g h f z = 2 * ρ * ell := by
  classical
  simp only [sourceRicci, hρ, hell, frame_orthonormal]
  simp [mul_ite, ite_mul, Complex.finrank_real_complex]
  ring

/-- Conformal maps into the curvature-one target have the exact contracted curvature. -/
theorem plane_round_targetCurvature (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (f : ℂ → ℂ) (z : ℂ) (ell : ℝ)
    (hell : ∀ v w, roundMetric.inner (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z w) = ell * g.inner z v w) :
    targetCurvature g roundMetric f z = 2 * ell^2 := by
  classical
  have hr (v w u : TangentSpace 𝓘(ℝ, ℂ) (f z)) :
      riemannOp (LeviCivita roundMetric) (f z) v w u =
        roundMetric.inner (f z) w u • v - roundMetric.inner (f z) v u • w := by
    exact roundMetric_riemann (f z) v w u
  simp only [targetCurvature, hr, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, hell, frame_orthonormal, ite_true, mul_one]
  simp [mul_ite, ite_mul, Finset.sum_sub_distrib, Complex.finrank_real_complex]
  ring

/-- Physical plane differential norm as the exact two real directional squares. -/
theorem differentialNormSq_plane (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (u : ℂ → ℝ) (z : ℂ) :
    differentialNormSq (conformalEuclideanMetric φ hφ) u z =
      (Real.exp (-φ z))^2 * ((fderiv ℝ u z 1)^2 + (fderiv ℝ u z Complex.I)^2) := by
  have hh := differentialNormSq_eq_sum (conformalEuclideanMetric φ hφ) u z
  rw [Complex.finrank_real_complex] at hh
  rw [hh (planeMetricBasis φ z) (planeMetricBasis_orthonormal φ hφ z)]
  simp only [Fin.sum_univ_two, planeMetricBasis_apply, Complex.coe_basisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  erw [mvfderiv_eq_fderiv]
  change (fderiv ℝ u z (Real.exp (-φ z) • (1 : ℂ)))^2 +
    (fderiv ℝ u z (Real.exp (-φ z) • Complex.I))^2 = _
  simp only [map_smul, smul_eq_mul]
  ring

/-- The zero conformal potential gives the original native Euclidean metric. -/
theorem planeMetric_zero : conformalEuclideanMetric (fun _ : ℂ => 0) contDiff_const =
    euclideanMetric (E := ℂ) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  change Real.exp (2*0) * inner ℝ v w = inner ℝ v w
  simp

/-- A globally positive extension of the actual shrinking scale on the stated time interval. -/
def roundScale (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (-1/8 : ℝ) (1/8) then 1-2*t else 1

/-- Positivity of the constructed scale is derived, not an evolution premise. -/
theorem roundScale_pos (t : ℝ) : 0 < roundScale t := by
  unfold roundScale
  split_ifs with ht
  · have := ht.2
    linarith
  · norm_num

/-- On the actual open time interval the scale has its literal Ricci-flow formula. -/
theorem roundScale_eq {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8)) :
    roundScale t = 1-2*t := ite_eq_left ht

/-- Smooth spatial potentials for the produced evolving metrics. -/
def shrinkingPotential (t : ℝ) (z : ℂ) : ℝ := roundPotential z + Real.log (roundScale t)/2

/-- Spatial smoothness holds at every time of the global extension. -/
theorem shrinkingPotential_smooth (t : ℝ) : ContDiff ℝ ∞ (shrinkingPotential t) :=
  roundPotential_smooth.add contDiff_const

/-- Literal conformal scaling of the same round metric. -/
theorem exp_two_shrinkingPotential (t : ℝ) (z : ℂ) :
    Real.exp (2*shrinkingPotential t z) = roundScale t * Real.exp (2*roundPotential z) := by
  rw [shrinkingPotential, mul_add, Real.exp_add]
  rw [show 2 * (Real.log (roundScale t)/2) = Real.log (roundScale t) by ring,
    Real.exp_log (roundScale_pos t)]
  ring

/-- The genuine time-dependent native metric of the curved evolution consumer. -/
def shrinkingMetric (t : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ :=
  conformalEuclideanMetric (shrinkingPotential t) (shrinkingPotential_smooth t)

/-- Its actual tangent pairings are the required constant spatial rescaling. -/
theorem shrinkingMetric_inner (t : ℝ) (z v w : ℂ) :
    (shrinkingMetric t).inner z v w = roundScale t * roundMetric.inner z v w := by
  change Real.exp (2*shrinkingPotential t z) * inner ℝ v w = _
  rw [exp_two_shrinkingPotential]
  change roundScale t * Real.exp (2*roundPotential z) * inner ℝ v w =
    roundScale t * (Real.exp (2*roundPotential z) * inner ℝ v w)
  ring

/-- Exact identification with the pinned native constant metric rescaling. -/
theorem shrinkingMetric_eq_scaleMetric (t : ℝ) :
    shrinkingMetric t = scaleMetric (roundScale t) (roundScale_pos t) roundMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  erw [shrinkingMetric_inner]
  rfl

/-- The evolving metrics have the actual same Levi-Civita connection. -/
theorem shrinkingMetric_leviCivita (t : ℝ) :
    LeviCivita (shrinkingMetric t) = LeviCivita roundMetric := by
  rw [shrinkingMetric_eq_scaleMetric]
  exact lcConn_scaleMetric _ _ _

/-- The native Ricci bilinear form is the original round metric at every time. -/
theorem shrinkingMetric_ricci (t : ℝ) (z : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ricciTensorBilin (shrinkingMetric t) z v w = roundMetric.inner z v w := by
  have he : ricciEndo (shrinkingMetric t) z v w = ricciEndo roundMetric z v w := by
    ext u
    simp only [ricciEndo_apply, shrinkingMetric_leviCivita]
  change LinearMap.trace ℝ _ (ricciEndo (shrinkingMetric t) z v w) = _
  rw [he]
  exact roundMetric_ricci z v w

/-- No artificial time differentiability is asserted outside the required open interval. -/
theorem roundScale_hasDerivAt {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8)) :
    HasDerivAt roundScale (-2) t := by
  have he : roundScale =ᶠ[𝓝 t] (fun s => 1-2*s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact roundScale_eq hs
  have hd : HasDerivAt (fun s : ℝ => 1-2*s) (-2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> norm_num
    rfl
  exact hd.congr_of_eventuallyEq he

/-- The produced family satisfies the literal native Ricci equation with coefficient minus two. -/
theorem shrinkingMetric_evolution : MetricEvolution shrinkingMetric (Set.Ioo (-1/8 : ℝ) (1/8)) := by
  intro t ht z v w
  have hd := (roundScale_hasDerivAt ht).mul_const (roundMetric.inner z v w)
  have he : (fun s => (shrinkingMetric s).inner z v w) =
      fun s => roundScale s * roundMetric.inner z v w := by
    funext s
    exact shrinkingMetric_inner s z v w
  rw [he, shrinkingMetric_ricci]
  exact hd

/-- Adding a spatial constant changes no actual connection coefficient. -/
theorem shrinkingConnectionCoefficient (t : ℝ) (z : ℂ) :
    planeConnectionCoefficient (shrinkingPotential t) z =
      planeConnectionCoefficient roundPotential z := by
  rw [planeConnectionCoefficient,
    show shrinkingPotential t = fun z => roundPotential z + Real.log (roundScale t)/2 from rfl]
  simp only [fderiv_add_const, planeConnectionCoefficient]

/-- The identity map's genuine Hessian vanishes under this constant spatial rescaling. -/
theorem shrinking_identity_jet (t : ℝ) (z v w : ℂ) :
    mapJet (shrinkingMetric t) roundMetric id z v w = 0 := by
  erw [mapJet_plane _ _ (shrinkingPotential_smooth t) roundPotential_smooth id contDiff_id]
  simp [planeJetCoefficient, shrinkingConnectionCoefficient]
  rfl

/-- Literal native energy of the identity between the shrinking and fixed round metrics. -/
theorem shrinking_identity_energy (t : ℝ) (z : ℂ) :
    energy (shrinkingMetric t) roundMetric id z = (roundScale t)⁻¹ := by
  erw [energy_plane _ _ (shrinkingPotential_smooth t) roundPotential_smooth id differentiable_id]
  rw [exp_two_shrinkingPotential]
  simp only [id_eq, deriv_id, Complex.normSq_one, mul_one]
  field_simp [Real.exp_ne_zero, (roundScale_pos t).ne']

/-- Native Euclidean Ricci pairings vanish, proved through the same two-dimensional
curvature API. -/
theorem euclidean_plane_ricci (z v w : ℂ) :
    ricciTensorBilin (euclideanMetric (E := ℂ)) z v w = 0 := by
  rw [← planeMetric_zero]
  change ricciTensor (conformalEuclideanMetric (fun _ : ℂ => 0) contDiff_const) z v w = 0
  erw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two _
    Complex.finrank_real_complex, plane_scalar_half, planeGaussianCurvature_conformal]
  simp [InnerProductSpace.laplacian_const]

/-- The Euclidean source-Ricci term vanishes for every actual map. -/
theorem euclidean_plane_sourceRicci (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (f : ℂ → ℂ) (z : ℂ) : sourceRicci (euclideanMetric (E := ℂ)) h f z = 0 := by
  have he (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
      ricciTensorBilin (euclideanMetric (E := ℂ)) z v w = 0 := euclidean_plane_ricci z v w
  simp only [sourceRicci, he, zero_mul, Finset.sum_const_zero]

/-- On a holomorphic plane map, round target curvature is twice the square of actual energy. -/
theorem plane_round_targetCurvature_energy (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) :
    targetCurvature (conformalEuclideanMetric φ hφ) roundMetric f z =
      2 * (energy (conformalEuclideanMetric φ hφ) roundMetric f z)^2 := by
  apply plane_round_targetCurvature
  intro v w
  erw [plane_map_pairing φ roundPotential hφ roundPotential_smooth f hf]
  erw [energy_plane φ roundPotential hφ roundPotential_smooth f hf]

private theorem square_deriv : deriv (fun z : ℂ => z^2) = fun z => 2*z := by
  funext z
  simp

private theorem square_second_deriv : deriv (deriv (fun z : ℂ => z^2)) = fun _ => 2 := by
  rw [square_deriv]
  funext z
  simp

/-- Actual energy of the rank-losing square map into the round target. -/
theorem square_round_energy (z : ℂ) :
    energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) z =
      16 * Complex.normSq z / (1+(Complex.normSq z)^2)^2 := by
  erw [← planeMetric_zero, energy_plane _ _ contDiff_const roundPotential_smooth _
    (differentiable_id.pow 2), exp_two_roundPotential, square_deriv]
  simp only [mul_zero, Real.exp_zero, div_one, map_mul]
  norm_num
  ring

/-- The genuine covariant Hessian at the branch point is nonzero. -/
theorem square_round_jet_zero :
    jetEnergy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) 0 = 64 := by
  erw [← planeMetric_zero, jetEnergy_plane _ _ contDiff_const roundPotential_smooth _
    (contDiff_id.pow 2), exp_two_roundPotential]
  norm_num [planeJetCoefficient, square_deriv, planeConnectionCoefficient]

/-- The genuine covariant Hessian at one has the required curved correction. -/
theorem square_round_jet_one :
    jetEnergy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) 1 = 16 := by
  erw [← planeMetric_zero, jetEnergy_plane _ _ contDiff_const roundPotential_smooth _
    (contDiff_id.pow 2), exp_two_roundPotential]
  norm_num [planeJetCoefficient, square_deriv, planeConnectionCoefficient,
    roundPotential_fderiv, plane_real_inner]

private theorem square_energy_fderiv_one (v : ℂ) :
    fderiv ℝ (energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2)) 1 v = -8*v.re := by
  have he : energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) =
      fun z => 16 * Complex.normSq z / (1+(Complex.normSq z)^2)^2 := funext square_round_energy
  rw [he]
  have hn := (plane_normSq_smooth.differentiable (by simp) (1 : ℂ)).hasFDerivAt
  have hp : HasDerivAt (fun q : ℝ => 16*q/(1+q^2)^2) (-4) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).const_mul 16).fun_div
      (((hasDerivAt_id (1 : ℝ)).pow 2).const_add 1 |>.pow 2) (by norm_num) using 1 <;> norm_num
  have hd := hp.comp_hasFDerivAt_of_eq (1 : ℂ) hn (by norm_num)
  change HasFDerivAt (fun z => 16 * Complex.normSq z / (1+(Complex.normSq z)^2)^2) _ 1 at hd
  rw [hd.fderiv, plane_normSq_fderiv]
  change -4 * ((2 : ℕ) • inner ℝ (1 : ℂ) v) = -8*v.re
  simp only [two_smul, plane_real_inner, Complex.one_re, Complex.one_im, one_mul,
    zero_mul, add_zero]
  ring

/-- The improved Kato inequality is sharp at this regular point of the curved square map. -/
theorem square_round_differential_one :
    differentialNormSq (euclideanMetric (E := ℂ))
      (energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2)) 1 = 64 := by
  rw [← planeMetric_zero, differentialNormSq_plane]
  rw [planeMetric_zero]
  norm_num [square_energy_fderiv_one]

/-- Physical conformality of the identity between the two actual round metrics. -/
theorem shrinking_identity_pairing (t : ℝ) (z : ℂ)
    (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    roundMetric.inner z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id z w) =
        (roundScale t)⁻¹ * (shrinkingMetric t).inner z v w := by
  simp only [mfderiv_id, ContinuousLinearMap.id_apply]
  erw [shrinkingMetric_inner]
  field_simp [(roundScale_pos t).ne']

/-- Exact nonzero source-Ricci term of the shrinking identity. -/
theorem shrinking_identity_sourceRicci (t : ℝ) (z : ℂ) :
    sourceRicci (shrinkingMetric t) roundMetric id z = 2 / (roundScale t)^2 := by
  have hr (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
      ricciTensorBilin (shrinkingMetric t) z v w =
        (roundScale t)⁻¹ * (shrinkingMetric t).inner z v w := by
    rw [shrinkingMetric_ricci]
    erw [shrinkingMetric_inner]
    field_simp [(roundScale_pos t).ne']
  rw [plane_sourceRicci _ _ id z _ _ hr (shrinking_identity_pairing t z)]
  ring

/-- Exact nonzero target curvature term of the same shrinking identity. -/
theorem shrinking_identity_targetCurvature (t : ℝ) (z : ℂ) :
    targetCurvature (shrinkingMetric t) roundMetric id z = 2 / (roundScale t)^2 := by
  rw [plane_round_targetCurvature _ id z _ (shrinking_identity_pairing t z)]
  ring

/-- Vanishing squared Hessian and tension of the same native identity map. -/
theorem shrinking_identity_jet_tension (t : ℝ) (z : ℂ) :
    jetEnergy (shrinkingMetric t) roundMetric id z = 0 ∧
      tension (shrinkingMetric t) roundMetric id z = 0 := by
  have hh (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
      mapJet (shrinkingMetric t) roundMetric id z v w = 0 := shrinking_identity_jet t z v w
  simp only [jetEnergy, tension, hh, map_zero, Finset.sum_const_zero, and_self]

/-- The spatial energy and its logarithm are constant for this produced family. -/
theorem shrinking_identity_spatial (t : ℝ) (z : ℂ) :
    laplacian (LeviCivita (shrinkingMetric t)) (shrinkingMetric t)
      (energy (shrinkingMetric t) roundMetric id) z = 0 ∧
    laplacian (LeviCivita (shrinkingMetric t)) (shrinkingMetric t)
      (fun y => Real.log (1 + energy (shrinkingMetric t) roundMetric id y)) z = 0 := by
  have he : energy (shrinkingMetric t) roundMetric id = fun _ => (roundScale t)⁻¹ :=
    funext (shrinking_identity_energy t)
  rw [he]
  exact ⟨laplacian_const _ _ _ _, laplacian_const _ _ _ _⟩

/-- The native energy and logarithmic evolution of the round shrinking identity. -/
theorem shrinking_identity_time {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8)) (z : ℂ) :
    deriv (fun s => energy (shrinkingMetric s) roundMetric id z) t = 2 / (roundScale t)^2 ∧
    deriv (fun s => Real.log (1 + energy (shrinkingMetric s) roundMetric id z)) t -
      laplacian (LeviCivita (shrinkingMetric t)) (shrinkingMetric t)
        (fun y => Real.log (1 + energy (shrinkingMetric t) roundMetric id y)) z =
          2 / (roundScale t * (roundScale t + 1)) := by
  have hg := shrinkingMetric_evolution t ht z
  have hd := (hasDerivAt_energy shrinkingMetric roundMetric id z t hg).deriv
  have hl := (hasDerivAt_log_energy shrinkingMetric roundMetric id z t hg).deriv
  rw [shrinking_identity_sourceRicci] at hd hl
  rw [shrinking_identity_energy] at hl
  refine ⟨hd, ?_⟩
  rw [hl, (shrinking_identity_spatial t z).2, sub_zero]
  have hp := roundScale_pos t
  field_simp [hp.ne', (by linarith : roundScale t + 1 ≠ 0)]

end Plane

universe uE uH uM uF uK uN

/-- Complete original-context geometric family. All topologies and manifold
instances are quantified here, with no nonempty or positive-dimension premise.
Only the separate target-constant conclusion asks for target compactness. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Type uK) [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
    (N : Type uN) [TopologicalSpace N] [ChartedSpace K N]
    [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N],
    NativeContract (I := I) (J := J) (M := M) (N := N) ∧
    (∀ [J.Boundaryless], CompactTargetContract (J := J) (N := N))

open DifferentialGeometry.Geometry

/-- Explicit stereographic round metric; genuine native curvature one. -/
def RoundMetricFormula (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) : Prop :=
  ∀ z (v w : ℂ), h.inner z v w = 4 / (1 + Complex.normSq z)^2 * inner ℝ v w

/-- Concrete model with nonzero source Ricci and a nontrivial metric derivative. -/
def CurvedEvolutionConsumer : Prop :=
  ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (JN : ParallelComplexStructure h)
    (JM : ∀ t ∈ Ioo (-1 / 8 : ℝ) (1 / 8), ParallelComplexStructure (g t)),
    RoundMetricFormula h ∧
    (∀ z, planeGaussianCurvature h z = 1) ∧ TargetCurvatureBound h 1 ∧
    (∀ z (v : ℂ), JN.field z v = Complex.I * v) ∧
    (∀ t (ht : t ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) z (v : ℂ),
      (JM t ht).field z v = Complex.I * v) ∧
    (∀ t ∈ Ioo (-1 / 8 : ℝ) (1 / 8), ∀ z v w,
      (g t).inner z v w = (1 - 2*t) * h.inner z v w) ∧
    MetricEvolution g (Ioo (-1 / 8 : ℝ) (1 / 8)) ∧
    (∀ t (ht : t ∈ Ioo (-1 / 8 : ℝ) (1 / 8)),
      IsHolomorphicFor (g t) h (JM t ht) JN id) ∧
    (∀ t ∈ Ioo (-1 / 8 : ℝ) (1 / 8), ∀ z,
      energy (g t) h id z = (1 - 2*t)⁻¹ ∧
      jetEnergy (g t) h id z = 0 ∧ tension (g t) h id z = 0 ∧
      sourceRicci (g t) h id z = 2 / (1 - 2*t)^2 ∧
      targetCurvature (g t) h id z = 2 / (1 - 2*t)^2 ∧
      deriv (fun s => energy (g s) h id z) t = 2 / (1 - 2*t)^2 ∧
      laplacian (LeviCivita (g t)) (g t) (energy (g t) h id) z = 0 ∧
      deriv (fun s => Real.log (1 + energy (g s) h id z)) t -
        laplacian (LeviCivita (g t)) (g t) (fun y => Real.log (1 + energy (g t) h id y)) z =
        2 / ((1 - 2*t) * (2 - 2*t))) ∧
    energy (g 0) h id 0 = 1 ∧ sourceRicci (g 0) h id 0 = 2

/-- Nonconstant map into the same curved metric, with a critical point and
positive Hessian there. At one, the improved differential Kato bound is sharp. -/
def CurvedRankLossConsumer : Prop :=
  ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (JM : ParallelComplexStructure (euclideanMetric (E := ℂ)))
    (JN : ParallelComplexStructure h),
    RoundMetricFormula h ∧ (∀ z, planeGaussianCurvature h z = 1) ∧
    IsHolomorphicFor (euclideanMetric (E := ℂ)) h JM JN (fun z : ℂ => z^2) ∧
    (∀ z, energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) z =
      16 * Complex.normSq z / (1 + (Complex.normSq z)^2)^2) ∧
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z^2) 0 = 0 ∧
    energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) 0 = 0 ∧
    jetEnergy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) 0 = 64 ∧
    differentialNormSq (euclideanMetric (E := ℂ))
      (energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2)) 0 = 0 ∧
    laplacian (LeviCivita (euclideanMetric (E := ℂ))) (euclideanMetric (E := ℂ))
      (fun z => Real.log (1 + energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) z)) 0 = 64 ∧
    energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) 1 = 4 ∧
    jetEnergy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) 1 = 16 ∧
    differentialNormSq (euclideanMetric (E := ℂ))
      (energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2)) 1 = 64 ∧
    targetCurvature (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) 1 = 32 ∧
    laplacian (LeviCivita (euclideanMetric (E := ℂ))) (euclideanMetric (E := ℂ))
      (fun z => Real.log (1 + energy (euclideanMetric (E := ℂ)) h (fun z : ℂ => z^2) z)) 1 =
        -144 / 25

/-- Nonvacuous zero-dimensional source, zero-dimensional target, and constant map. -/
def DegenerateConsumers : Prop :=
  ∀ (n m : ℕ) (c : Model m),
    (∀ x : Model n,
      energy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) (fun _ => c) x = 0 ∧
      jetEnergy (euclideanMetric (E := Model n))
        (euclideanMetric (E := Model m)) (fun _ => c) x = 0) ∧
    (∀ (f : Model 0 → Model m), ∀ x,
      energy (euclideanMetric (E := Model 0)) (euclideanMetric (E := Model m)) f x = 0 ∧
      jetEnergy (euclideanMetric (E := Model 0)) (euclideanMetric (E := Model m)) f x = 0) ∧
    (∀ (f : Model n → Model 0), ∀ x,
      energy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model 0)) f x = 0 ∧
      jetEnergy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model 0)) f x = 0)

/-- The complete genuine consumer obligation for this family. -/
def ConsumerContract : Prop :=
  CurvedEvolutionConsumer ∧ CurvedRankLossConsumer ∧ DegenerateConsumers

/-- Entire promised proof family: arbitrary curved geometry and evolution,
compact-target constant production, exact frozen flat bridge, and every consumer. -/
def FullContract : Prop :=
  GeometricFamily.{uE, uH, uM, uF, uK, uN} ∧ FlatBridgeContract ∧ ConsumerContract

/-- The same native round family witnesses the entire nonflat evolution consumer. -/
theorem curvedEvolutionConsumer : CurvedEvolutionConsumer := by
  let JN := planeParallelComplex roundPotential roundPotential_smooth
  let JM := fun t (_ht : t ∈ Set.Ioo (-1/8 : ℝ) (1/8)) =>
    planeParallelComplex (shrinkingPotential t) (shrinkingPotential_smooth t)
  refine ⟨roundMetric, shrinkingMetric, JN, JM, roundMetric_inner,
    roundMetric_gaussian, roundMetric_curvature_bound, ?_, ?_, ?_,
    shrinkingMetric_evolution, ?_, ?_, ?_, ?_⟩
  · intro z v
    rfl
  · intro t ht z v
    rfl
  · intro t ht z v w
    erw [shrinkingMetric_inner, roundScale_eq ht]
  · intro t ht
    exact plane_holomorphic _ _ (shrinkingPotential_smooth t) roundPotential_smooth id contDiff_id
  · intro t ht z
    have he := shrinking_identity_energy t z
    have hj := shrinking_identity_jet_tension t z
    have hr := shrinking_identity_sourceRicci t z
    have hq := shrinking_identity_targetCurvature t z
    have hd := shrinking_identity_time ht z
    have hl := shrinking_identity_spatial t z
    rw [roundScale_eq ht] at he hr hq hd
    refine ⟨he, hj.1, hj.2, hr, hq, hd.1, hl.1, ?_⟩
    convert hd.2 using 1
    ring
  · rw [shrinking_identity_energy]
    norm_num [roundScale]
  · rw [shrinking_identity_sourceRicci]
    norm_num [roundScale]

/-- The square map is holomorphic for the genuinely produced Euclidean and round structures. -/
theorem square_round_holomorphic :
    ∃ JM : ParallelComplexStructure (euclideanMetric (E := ℂ)),
      IsHolomorphicFor (euclideanMetric (E := ℂ)) roundMetric JM
        (planeParallelComplex roundPotential roundPotential_smooth) (fun z : ℂ => z^2) := by
  rw [← planeMetric_zero]
  exact ⟨planeParallelComplex (fun _ => 0) contDiff_const,
    plane_holomorphic _ _ contDiff_const roundPotential_smooth _ (contDiff_id.pow 2)⟩

/-- The square map has zero energy at its actual critical point. -/
theorem square_round_energy_zero :
    energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) 0 = 0 := by
  norm_num [square_round_energy]

/-- Its energy is four at the regular point one. -/
theorem square_round_energy_one :
    energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) 1 = 4 := by
  norm_num [square_round_energy]

/-- The target-curvature contraction retains its exact value on the square map. -/
theorem square_round_targetCurvature (z : ℂ) :
    targetCurvature (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) z =
      2 * (energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2) z)^2 := by
  rw [← planeMetric_zero]
  exact plane_round_targetCurvature_energy _ contDiff_const _ (differentiable_id.pow 2) z

/-- Kato gives actual vanishing of the energy differential at the critical point. -/
theorem square_round_differential_zero
    (JM : ParallelComplexStructure (euclideanMetric (E := ℂ)))
    (JN : ParallelComplexStructure roundMetric)
    (hh : IsHolomorphicFor (euclideanMetric (E := ℂ)) roundMetric JM JN (fun z : ℂ => z^2)) :
    differentialNormSq (euclideanMetric (E := ℂ))
      (energy (euclideanMetric (E := ℂ)) roundMetric (fun z : ℂ => z^2)) 0 = 0 :=
  differentialNormSq_energy_eq_zero _ _ JM JN _ hh 0 square_round_energy_zero

/-- The actual logarithmic Laplacian at the critical point is sixty-four. -/
theorem square_round_log_laplacian_zero
    (JM : ParallelComplexStructure (euclideanMetric (E := ℂ)))
    (JN : ParallelComplexStructure roundMetric)
    (hh : IsHolomorphicFor (euclideanMetric (E := ℂ)) roundMetric JM JN (fun z : ℂ => z^2)) :
    laplacian (LeviCivita (euclideanMetric (E := ℂ))) (euclideanMetric (E := ℂ))
      (fun z => Real.log (1 + energy (euclideanMetric (E := ℂ)) roundMetric
        (fun z : ℂ => z^2) z)) 0 = 64 := by
  rw [laplacian_log_energy _ _ _ hh.1, laplacian_energy_holomorphic _ _ JM JN _ hh,
    square_round_jet_zero, euclidean_plane_sourceRicci, square_round_targetCurvature,
    square_round_energy_zero, square_round_differential_zero JM JN hh]
  norm_num

/-- The actual logarithmic Laplacian at one exhibits the nonzero curvature correction. -/
theorem square_round_log_laplacian_one
    (JM : ParallelComplexStructure (euclideanMetric (E := ℂ)))
    (JN : ParallelComplexStructure roundMetric)
    (hh : IsHolomorphicFor (euclideanMetric (E := ℂ)) roundMetric JM JN (fun z : ℂ => z^2)) :
    laplacian (LeviCivita (euclideanMetric (E := ℂ))) (euclideanMetric (E := ℂ))
      (fun z => Real.log (1 + energy (euclideanMetric (E := ℂ)) roundMetric
        (fun z : ℂ => z^2) z)) 1 = -144/25 := by
  rw [laplacian_log_energy _ _ _ hh.1, laplacian_energy_holomorphic _ _ JM JN _ hh,
    square_round_jet_one, euclidean_plane_sourceRicci, square_round_targetCurvature,
    square_round_energy_one, square_round_differential_one]
  norm_num

/-- The native differential of the square map really vanishes at zero. -/
theorem square_mfderiv_zero :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z^2) 0 = 0 := by
  have he (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z^2) 0 v = (0 : ℂ) := by
    erw [mfderiv_plane_holomorphic ((differentiable_id.pow 2) (0 : ℂ))]
    change deriv (fun z : ℂ => z^2) 0 * v = (0 : ℂ)
    simp
  ext v
  exact he v

/-- The two genuine curved rank-loss values include the exact critical-point Hessian. -/
theorem curvedRankLossConsumer : CurvedRankLossConsumer := by
  obtain ⟨JM, hh⟩ := square_round_holomorphic
  let JN := planeParallelComplex roundPotential roundPotential_smooth
  refine ⟨roundMetric, JM, JN, roundMetric_inner, roundMetric_gaussian, hh,
    square_round_energy, square_mfderiv_zero, square_round_energy_zero,
    square_round_jet_zero, square_round_differential_zero JM JN hh,
    square_round_log_laplacian_zero JM JN hh, square_round_energy_one,
    square_round_jet_one, square_round_differential_one, ?_,
    square_round_log_laplacian_one JM JN hh⟩
  rw [square_round_targetCurvature, square_round_energy_one]
  norm_num

private theorem constant_model_energy (n m : ℕ) (c : Model m) (x : Model n) :
    energy (euclideanMetric (E := Model n)) (euclideanMetric (E := Model m)) (fun _ => c) x = 0 ∧
    jetEnergy (euclideanMetric (E := Model n))
      (euclideanMetric (E := Model m)) (fun _ => c) x = 0 := by
  have hfirst (i : Fin n) : HolomorphicMapEnergy.first (fun _ : Model n => c) i =
      fun _ => (0 : Model m) := by
    funext y
    simp [HolomorphicMapEnergy.first]
  rw [energy_euclidean _ (differentiable_const c), jetEnergy_euclidean _ contDiff_const]
  constructor
  · simp [HolomorphicMapEnergy.energy, HolomorphicMapEnergy.first]
  · simp [HolomorphicMapEnergy.jetEnergy, HolomorphicMapEnergy.second, hfirst]

/-- All prescribed degenerate cases, including arbitrary maps from or to the
zero-dimensional model. -/
theorem degenerateConsumers : DegenerateConsumers := by
  intro n m c
  refine ⟨constant_model_energy n m c, ?_, ?_⟩
  · intro f x
    have he : f = fun _ => f (0 : Model 0) := by
      funext y
      congr 1
      exact Subsingleton.elim _ _
    rw [he]
    exact constant_model_energy 0 m _ x
  · intro f x
    have he : f = fun _ => (0 : Model 0) := by
      funext y
      exact Subsingleton.elim _ _
    rw [he]
    exact constant_model_energy n 0 _ x

/-- Every genuine curved, rank-loss and degenerate consumer is produced. -/
theorem consumerContract : ConsumerContract :=
  ⟨curvedEvolutionConsumer, curvedRankLossConsumer, degenerateConsumers⟩

/-- Entire original-context arbitrary curved geometric family. -/
theorem geometricFamily : GeometricFamily.{uE, uH, uM, uF, uK, uN} := by
  intro E _ _ _ H _ I M _ _ _ _ _ F _ _ _ K _ J N _ _ _ _ _
  refine ⟨nativeContract, ?_⟩
  intro hb hcompact h
  exact exists_targetCurvatureBound h

/-- The entire approved family, including compact target, flat bridge and all consumers. -/
theorem fullContract : FullContract.{uE, uH, uM, uF, uK, uN} :=
  ⟨geometricFamily, flatBridgeContract, consumerContract⟩

end DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
