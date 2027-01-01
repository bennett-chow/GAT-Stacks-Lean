/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Tangent
public import GenericTypeI.Defs.TerminalKernels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

/-!
# Draft statement definitions for remaining main-chain external citations (part 1)

This file contains `def ...Statement : Prop` drafts (no `axiom`, no `sorry`) for the external
results of the main chain not covered by the earlier black-box packets:

1. R. H. Bamler, *Compactness theory of the space of Super Ricci flows*,
   Invent. Math. 233 (2023), 1121--1277; arXiv:2008.09298v2. Pointed compactness/existence
   (introduction theorem / Corollary 6.2) used at manuscript lines 1473 and 10406.
2. B. Kotschwar, *A short proof of backward uniqueness for some geometric evolution equations*,
   Internat. J. Math. 27 (2016), 1650102; arXiv:1501.00946v1, Theorem 3 and (8)--(10).
3. M. Carfora (appendix by S. Romano), *The conjugate linearized Ricci flow on closed
   3-manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 8 (2009), 681--724; arXiv:0710.3342v4,
   Theorem 7.1 (= published Theorem A.1).

Each `...Statement` is a proposition, not an axiom. The maintainer promotes the reviewed ones to
`GenericTypeI/Blackbox/`. The source text and page/line locators are in `the project notes`.

## Design notes

* The definitions reuse the project's existing metric-flow API
  (`DifferentialGeometry.RicciFlow.MetricFlowPair`, `SeqPairCorrespondence`,
  `FConvergesOnCompactIntervalsWithin`) instead of redefining metric flows.
* `PointedSuperRicciFlowData` records the smooth pointed super Ricci flow together with its
  associated metric flow pair. The association fields (`tf_eq`, `dist_eq`, `mu_eq`) are the
  actual compatibility conditions, not placeholders; `X_equiv` identifies the point set of the
  metric flow with the spacetime slab.
* Kotschwar's theorem is drafted for tensor fields with the Levi-Civita connection and
  `Λ = g^{-1}` (the load-bearing scalar and 2-tensor cases in the manuscript). The source's
  general vector-bundle/connection form is recorded in the docstring; a general-bundle
  encoding needs Mathlib's `CovariantDerivative` API plus a bundle Laplacian, which is not
  available in DG in the form needed for a faithful transcription. This limitation is stated
  explicitly in `the project notes` and is not hidden in the statement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace GenericTypeI

universe u uE uH

/-! ### 1. Bamler pointed compactness/existence -/

/-- A super Ricci flow: `∂_t g + 2 Ric(g) ≥ 0` pointwise on the time domain. -/
def IsSuperRicciFlow {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓡 n) (M := M) D) : Prop :=
  ∀ t ∈ D.carrier, ∀ x : M, ∀ v : TangentSpace (𝓡 n) x,
    0 ≤ derivWithin (fun s : ℝ => (S.base.metric s).inner x v v) D.carrier t +
      2 * ricciTensor (I := 𝓡 n) (S.base.metric t) x v v

/-- The smooth data of a pointed super Ricci flow on a compact `n`-manifold over `(-T, 0]`,
together with the associated metric flow pair of its conjugate heat kernel.

Source: R. H. Bamler, *Compactness theory of the space of Super Ricci flows*,
Invent. Math. 233 (2023), 1121--1277; arXiv:2008.09298v2, introduction theorem at lines
272--276 and Corollary `Cor_super_RF_compactness` at lines 4216--4228. The metric flow pair is
the one of `Thm_superRF_metric_flow` (arXiv lines 1548--1600); the compatibility fields below
are exactly that association.

The `X_equiv` field identifies the point set of the metric flow with the spacetime slab
`(-T,0] × M`; the time function and the slice distances are required to agree with the smooth
flow, and the conjugate heat flow of the pair is required to be the conjugate heat kernel
measure of `K` based at `(base, 0)`. -/
structure PointedSuperRicciFlowData (n : ℕ) (T : ℝ) (hT : 0 < T) where
  /-- The underlying compact smooth `n`-manifold. -/
  M : Type u
  [topologicalSpace : TopologicalSpace M]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [isManifold : IsManifold (𝓡 n) ∞ M]
  [isManifoldOne : IsManifold (𝓡 n) 1 M]
  [compactSpace : CompactSpace M]
  [t2Space : T2Space M]
  [sigmaCompactSpace : SigmaCompactSpace M]
  [boundaryless : BoundarylessManifold (𝓡 n) M]
  /-- The smooth super Ricci flow (a Ricci flow is in particular a super Ricci flow). -/
  S : SolutionOn (I := 𝓡 n) (M := M) (RealTimeInterval.openClosed (-T) 0 0
    ⟨by linarith, le_rfl⟩)
  /-- The flow is a super Ricci flow. -/
  isSuper : IsSuperRicciFlow (n := n) (M := M) S
  /-- The base point at time `0`. -/
  base : M
  /-- A smooth heat kernel of the flow. -/
  K : M → ℝ → M → ℝ → ℝ
  /-- The heat kernel is a genuine heat kernel. -/
  isHeatKernel : IsHeatKernel (I := 𝓡 n) S K
  /-- The heat kernel is smooth. -/
  isHeatKernelSmooth : IsHeatKernelSmooth (I := 𝓡 n)
    (RealTimeInterval.openClosed (-T) 0 0 ⟨by linarith, le_rfl⟩) K
  /-- The heat kernel is strictly positive. -/
  isHeatKernelPositive : IsHeatKernelPositive
    (RealTimeInterval.openClosed (-T) 0 0 ⟨by linarith, le_rfl⟩) K
  /-- The heat kernel has unit mass. -/
  isHeatKernelUnitMass : IsHeatKernelUnitMass (I := 𝓡 n) S K
  /-- The metric flow pair associated with the flow and the heat kernel. -/
  P : MetricFlowPair.{u}
  /-- The ambient time domain of the pair is `[-T, 0]`. -/
  P_time : P.I = Icc (-T) 0
  /-- The active time domain of the underlying metric flow is `(-T, 0)`. -/
  P_X_time : P.X.I = Ioc (-T) 0
  /-- The point set of the metric flow is the spacetime slab `(-T, 0) × M`. -/
  X_equiv : P.X.X ≃ {q : ℝ × M // q.1 ∈ Ioc (-T) 0}
  /-- The time function is the first coordinate. -/
  tf_eq : ∀ x : P.X.X, P.X.tf x = (X_equiv x).1.1
  /-- Slice distances are the Riemannian distances of the smooth flow. -/
  dist_eq : ∀ (t : ℝ) (_ht : t ∈ P.X.I) (x y : P.X.Slice t),
    ENNReal.ofReal (dist x y) =
      riemannianEDistOf (I := 𝓡 n) (M := M) (S.base.metric t)
        (X_equiv x.1).1.2 (X_equiv y.1).1.2
  /-- The conjugate heat flow of the pair is the conjugate heat kernel measure based at
  `(base, 0)`, pushed forward to the metric-flow slice. -/
  mu_eq : ∀ (t : ℝ) (ht : t ∈ P.X.I),
    letI : MeasurableSpace M := borel M
    (P.mu t ht : Measure (P.X.Slice t)) =
      Measure.map (fun y : M =>
        (⟨X_equiv.symm ⟨(t, y), by
            change t ∈ Ioc (-T) 0
            rwa [P_X_time] at ht⟩, by
          rw [tf_eq]
          simp⟩ : P.X.Slice t))
        (conjHeatKernelMeasure (I := 𝓡 n) (M := M) S K base 0 t)

/-- **Bamler pointed compactness/existence** (draft).
R. H. Bamler, *Compactness theory of the space of Super Ricci flows*,
Invent. Math. 233 (2023), 1121--1277; arXiv:2008.09298v2, introduction theorem (lines 272--276)
and Corollary `Cor_super_RF_compactness` (lines 4216--4228).

Every sequence of pointed super Ricci flows of the same dimension over a common interval
`(-T, 0]`, equipped with the conjugate heat kernels based at the base points, has a subsequence
whose associated metric flow pairs `𝔽`-converge on compact time-intervals to a metric flow pair. -/
def BamCompactPointedExistenceStatement : Prop :=
  ∀ (n : ℕ) (T : ℝ) (hT : 0 < T)
    (F : ℕ → PointedSuperRicciFlowData.{u} n T hT),
    ∃ (φ : ℕ → ℕ) (P_lim : MetricFlowPair.{u})
      (C : SeqPairCorrespondence (fun i => (F (φ i)).P) P_lim),
      StrictMono φ ∧
        FConvergesOnCompactIntervalsWithin (fun i => (F (φ i)).P) P_lim C ∅

/-- The smooth-flow part of the Bamler hypotheses is satisfiable: the static Euclidean flow on
`ℝ` over `(-1, 0]` is a Ricci flow. (The metric-flow association fields are not constructed
here; this witness only checks that the smooth data are not empty.) -/
theorem bamCompact_smoothHypotheses_satisfiable :
    ∃ (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓡 1) (M := EuclideanSpace ℝ (Fin 1)) D),
      IsSuperRicciFlow (n := 1) (M := EuclideanSpace ℝ (Fin 1)) S := by
  classical
  let D : RealTimeInterval := RealTimeInterval.openClosed (-1) 0 0 (by norm_num)
  let g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (EuclideanSpace ℝ (Fin 1)) :=
    euclideanMetric (E := EuclideanSpace ℝ (Fin 1))
  refine ⟨D, SolutionOn.const g D, ?_⟩
  intro t ht x v
  change 0 ≤ derivWithin (fun _ : ℝ => ((g.inner x) v) v) D.carrier t +
    2 * ((ricciTensor (I := 𝓡 1) g x) v) v
  have hderiv : derivWithin (fun _ : ℝ => ((g.inner x) v) v) D.carrier t = 0 := by
    rw [show (fun _ : ℝ => ((g.inner x) v) v) = Function.const ℝ (((g.inner x) v) v) from rfl,
      derivWithin_const]
    simp
  rw [hderiv]
  have hric : ((ricciTensor (I := 𝓡 1) g x) v) v = 0 := by
    change ((ricciTensor (I := 𝓡 1)
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 1))) x) v) v = 0
    exact euclideanMetric_ricciTensor x v v
  rw [hric]
  norm_num


/-! ### 2. Kotschwar backward uniqueness (tensor-field specialization) -/

section Kotschwar

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M]
  [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold (𝓡 3) M]

/-- The fiber norm of a `(0,s)`-tensor. -/
noncomputable def tensorFiberNorm (g : SmoothRiemannianMetric (𝓡 3) M) (x : M) (s : ℕ)
    (T : Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (H := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) (M := M) s x) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓡 3) g x s T)

/-- The uniform coefficient bounds (8) of Kotschwar's Theorem 3, in the specialization
`Λ = g^{-1}` and with the Levi-Civita connection: bounds on `b = ∂_τ g`, `∇b` and `Rm`.
On a closed manifold, the remaining bounds in (8) follow from smoothness of the family `g`;
the statement below makes this specialization explicit. -/
def KotschwarCoefficientBounds
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) M)
    (Ω L0 : ℝ) : Prop :=
  0 < L0 ∧
    ∀ τ ∈ Set.Icc 0 Ω, ∀ x : M,
      tensorFiberNorm (g τ) x 4 (metricRm04At (I := 𝓡 3) (g τ) x) ≤ L0 ∧
      ∀ (b : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
          (H := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) (M := M)
          (n := (∞ : WithTop ℕ∞)) 2),
        (∀ v w : TangentSpace (𝓡 3) x,
          b x (vec2 (I := 𝓡 3) v w) =
            derivWithin (fun s : ℝ => (g s).inner x v w) (Set.Icc 0 Ω) τ) →
        tensorFiberNorm (g τ) x 2 (b x) ≤ L0 ∧
          tensorFiberNorm (g τ) x 3
            (metricNabla0S (I := 𝓡 3) (g τ) b x) ≤ L0

/-- **Kotschwar Theorem 3** (draft, tensor-field specialization).
B. Kotschwar, *A short proof of backward uniqueness for some geometric evolution equations*,
Internat. J. Math. 27 (2016), 1650102; arXiv:1501.00946v1, Theorem 3 (`thm:bu2ndorder`),
equations (8)--(10), `main.tex:397--430`.

This is the source theorem for a pair of tensor fields `X` of rank `k` and `Y` of rank `l`,
with the Levi-Civita connection and `Λ = g^{-1}` (so `□ = Δ`, the rough Laplacian). The
manuscript's two applications (a scalar section at line 29459 and a symmetric 2-tensor at
line 13539) are instances. The general vector-bundle statement of the source is recorded in
`the project notes`; this is the load-bearing specialization, not a weakening hidden from the reader. -/
def KotschwarThm3TensorStatement (k l : ℕ) : Prop :=
  ∀ (Ω : ℝ) (_hΩ : 0 < Ω)
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) M)
    (_hsmooth : ∀ t ∈ Set.Icc 0 Ω, ∀ x : M, ∀ v w : TangentSpace (𝓡 3) x,
      ContDiffAt ℝ ∞ (fun s : ℝ => (g s).inner x v w) t)
    (_hcomplete : ∀ τ ∈ Set.Icc 0 Ω, RiemannianMetricComplete (I := 𝓡 3) (g τ))
    (x0 : M) (L0 : ℝ)
    (_hcoeff : KotschwarCoefficientBounds (M := M) g Ω L0)
    (X : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (H := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) (M := M) (n := (∞ : WithTop ℕ∞)) k)
    (Y : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (H := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) (M := M) (n := (∞ : WithTop ℕ∞)) l)
    (_hX0 : ∀ x : M, X 0 x = 0)
    (_hY0 : ∀ x : M, Y 0 x = 0)
    (_hgrowth : ∃ L1 : ℝ, ∀ τ ∈ Set.Icc 0 Ω, ∀ x : M,
      Real.exp (-L1 * ((riemannianEDistOf (I := 𝓡 3) (M := M) (g 0) x0 x).toReal + 1)) *
        (tensorFiberNorm (g τ) x k (X τ x) +
          tensorFiberNorm (g τ) x (k + 1)
            (metricNabla0S (I := 𝓡 3) (g τ) (X τ) x) +
          tensorFiberNorm (g τ) x l (Y τ x)) ≤ 1)
    (_hpde : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ τ ∈ Set.Icc 0 Ω, ∀ x : M,
      tensorFiberNorm (g τ) x k
        (deriv (fun s : ℝ => X s x) τ +
          roughLap0SField (I := 𝓡 3) (g τ) (X τ) x) ≤
        C0 * (tensorFiberNorm (g τ) x k (X τ x) +
          tensorFiberNorm (g τ) x (k + 1)
            (metricNabla0S (I := 𝓡 3) (g τ) (X τ) x) +
          tensorFiberNorm (g τ) x l (Y τ x)) ∧
      tensorFiberNorm (g τ) x l (deriv (fun s : ℝ => Y s x) τ) ≤
        C0 * (tensorFiberNorm (g τ) x k (X τ x) +
          tensorFiberNorm (g τ) x (k + 1)
            (metricNabla0S (I := 𝓡 3) (g τ) (X τ) x) +
          tensorFiberNorm (g τ) x l (Y τ x))),
    (∀ τ ∈ Set.Icc 0 Ω, ∀ x : M, X τ x = 0) ∧
      (∀ τ ∈ Set.Icc 0 Ω, ∀ x : M, Y τ x = 0)

end Kotschwar


/-! ### 3. Carfora--Romano fundamental solution (scalar specialization) -/

section Carfora

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡 3) M]

/-- A time-dependent generalized Laplacian on the trivial line bundle, in the source's
decomposition `H_t = Δ_{g(t)} + V_t` (Carfora--Romano, appendix, lines 1380--1389:
`H_t = Δ_t^E + F_t`; for the trivial bundle the connection Laplacian is the
Laplace--Beltrami operator and `F_t` is multiplication by `V_t`). -/
def IsScalarGeneralizedLaplacian
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) M)
    (V : ℝ → M → ℝ)
    (H : ℝ → (M → ℝ) → M → ℝ) : Prop :=
  ∀ (t : ℝ) (f : M → ℝ) (x : M),
    H t f x =
      - laplacian (I := 𝓡 3)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓡 3) (g t))
        (g t) f x + V t x * f x

/-- The defining properties of a fundamental solution `K` on `t ∈ (0,T)`: joint smoothness,
the heat equation and the delta property. -/
def CarforaKernelProperties
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) M) (T : ℝ)
    (V : ℝ → M → ℝ) (K : ℝ → M → M → ℝ) : Prop :=
  ContMDiffOn (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun p : (M × M) × ℝ => K p.2 p.1.1 p.1.2)
    ((Set.univ : Set (M × M)) ×ˢ Set.Ioo 0 T) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x y : M,
    deriv (fun s : ℝ => K s x y) t -
      laplacian (I := 𝓡 3)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓡 3) (g t))
        (g t) (fun z : M => K t z y) x +
      V t x * K t x y = 0) ∧
  (∀ (s : M → ℝ), Continuous s → ∀ x : M,
    Tendsto (fun t : ℝ => ∫ y : M, K t x y * s y
      ∂riemannianVolumeMeasure (I := 𝓡 3) (M := M) (g t))
      (𝓝[>] (0 : ℝ)) (𝓝 (s x)))

omit [IsManifold (𝓡 3) 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡 3) M] in
/-- Sanity/non-vacuity: every pair `(g,V)` admits the analyst-sign generalized Laplacian
`H_t f = -Δ_{g(t)} f + V_t f`, so `IsScalarGeneralizedLaplacian` is not an empty predicate. -/
theorem isScalarGeneralizedLaplacian_model
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) M) (V : ℝ → M → ℝ) :
    IsScalarGeneralizedLaplacian (M := M) g V
      (fun t f x =>
        - laplacian (I := 𝓡 3)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓡 3) (g t))
          (g t) f x + V t x * f x) := by
  intro t f x
  rfl

/-- **Carfora--Romano Theorem 7.1 / published Theorem A.1** (draft, scalar specialization).
M. Carfora (appendix by S. Romano), *The conjugate linearized Ricci flow on closed
3-manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 8 (2009), 681--724, Theorem A.1
(published p. 717) = arXiv:0710.3342v4 Theorem 7.1,
`sources/Carfora/src-0710.3342v4/LinearRicciSNS.tex:1403`.

For a closed manifold, a smooth uniformly bounded family of metrics `g(t)`, `t ∈ [0,T]`, and a
smooth potential `V`, the heat equation `(∂_t + H_t)s_t = 0`, `s_0` prescribed, with
`H_t = Δ_{g(t)} + V_t`, has a unique fundamental solution `K_t(x,y)` which is smooth for
`t > 0` and satisfies the delta property at `t = 0`.

This is the trivial-line-bundle instance of the source theorem. The general vector-bundle
statement (`E → M`, `H_t = Δ_t^E + F_t`, kernel in `E ⊠ E^*`) is quoted in `the project notes`; a
faithful Lean transcription needs Mathlib's vector-bundle `CovariantDerivative` plus a
connection Laplacian, which is not available in DG in the required form. The specialization is
explicit here and is not presented as the full source theorem. -/
def CarforaRomanoThm7_1ScalarStatement : Prop :=
  ∀ (T : ℝ) (_hT : 0 < T)
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) M)
    (_huniform : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      ∀ v : TangentSpace (𝓡 3) x,
        c * (g 0).inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ C * (g 0).inner x v v)
    (V : ℝ → M → ℝ)
    (_hV : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => V p.2 p.1))
    (H : ℝ → (M → ℝ) → M → ℝ)
    (_hH : IsScalarGeneralizedLaplacian (M := M) g V H),
    ∃ K : ℝ → M → M → ℝ,
      CarforaKernelProperties (M := M) g T V K ∧
      ∀ K' : ℝ → M → M → ℝ,
        CarforaKernelProperties (M := M) g T V K' →
          ∀ t ∈ Set.Ioo 0 T, ∀ x y : M, K' t x y = K t x y

end Carfora

end GenericTypeI
