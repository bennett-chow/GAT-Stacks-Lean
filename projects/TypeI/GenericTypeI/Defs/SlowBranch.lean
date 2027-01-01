/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.TerminalKernels
public import GenericTypeI.Statements.Section05Rest
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.CurvatureMax
public import DGExt.Geometry.Flow.RicciFlow.Stability.Comparison
public import DGExt.Geometry.Metric.SpaceOfMetrics.Defs
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantCalculus
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-!
# Reusable definitions for Section 9
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M]

/-- The centered chart tangent basis, abbreviated. -/
noncomputable def cb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x : M) (i : Fin (Module.finrank ℝ E)) : TangentSpace I x :=
  DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i

local instance slowBranchLocalInst1 : MeasurableSpace M := borel M
local instance slowBranchLocalInst2 : BorelSpace M := ⟨rfl⟩
local instance slowBranchLocalInst3 : MeasurableSpace SpatialNeckSphere := borel _
local instance slowBranchLocalInst4 : BorelSpace SpatialNeckSphere := ⟨rfl⟩

abbrev Cyl := SpatialNeckCylinder
abbrev CylModel := SpatialNeckCylinderModel



/-- The metric `g_S = 2 g_{S²(1)}` on the round unit sphere. -/
noncomputable def sphereGS (p : SpatialNeckSphere) :
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
  2 • (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p

/-- A smooth cutoff on the axial coordinate, equal to one on `|x| ≤ R` and supported in
`|x| < 2R`.  It is used only to make the warp factor positive outside the chart where the
manuscript formula is imposed. -/
noncomputable def axialCutoff (R : ℝ) (hR : 0 < R) : ℝ → ℝ :=
  (⟨R, 2 * R, hR, by linarith⟩ : ContDiffBump (0 : ℝ))

/-- The warped coefficient `1 + a (x² - 2)` of the comparison metric, cut off outside `|x| ≤ 2R`
so that the global model metric is positive definite; on `|x| ≤ R` it is exactly the manuscript
coefficient. -/
noncomputable def slowWarp (a R : ℝ) (hR : 0 < R) (x : ℝ) : ℝ :=
  1 + a * (x ^ 2 - 2) * axialCutoff R hR x

/-- The model coefficient `dx² + [1 + a(x²-2)] g_S` of `eq:slow-kernel-initial`
(manuscript line 4683), with the warp cut off outside `|x| ≤ R`. -/
noncomputable def slowModelCoeff (a R : ℝ) (hR : 0 < R) (p : Cyl) :
    TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ :=
  (slowWarp a R hR p.2) •
      ((sphereGS p.1).bilinearComp
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ)
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ)) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) p.1) ℝ)
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) p.1) ℝ)


/-- The coefficient `U = c_a λ + a x²` of the comparison metric `g_*` (manuscript line 5180). -/
noncomputable def slowReferenceU (a lam x : ℝ) : ℝ :=
  (1 - 2 * a) * lam + a * x ^ 2

/-- The coefficient `V` of the comparison metric `g_*` (manuscript lines 5180--5183), in the
closed form obtained by evaluating the displayed integral. -/
noncomputable def slowReferenceV (a lam x : ℝ) : ℝ :=
  let c := 1 - 2 * a
  let b := a * x ^ 2 / c
  1 + (4 * a / c) *
    (Real.log ((1 + b) / (lam + b)) + b / (1 + b) - b / (lam + b))

/-- The comparison metric `g_* = V dx² + U g_S` of `lem:slow-reference`
(manuscript lines 5175--5184). -/
noncomputable def slowReferenceCoeff (a lam : ℝ) (p : Cyl) :
    TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ :=
  (slowReferenceV a lam p.2) •
      ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) p.1) ℝ)
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) p.1) ℝ)) +
    (slowReferenceU a lam p.2) •
      ((sphereGS p.1).bilinearComp
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ)
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ))

/-- The three model quotients of the round cylinder: the product, the untwisted
`RP² × ℝ` quotient `(p,x) ↦ (-p,x)`, and the reflected quotient `(p,x) ↦ (-p,-x)`
(manuscript lines 3705--3707, 6446, 9666). -/
inductive CylinderQuotient where
  | product
  | untwisted
  | reflected
  deriving DecidableEq, Repr

/-- The involution of the product cylinder defining each quotient. -/
def CylinderQuotient.act : CylinderQuotient → Cyl → Cyl
  | .product, p => p
  | .untwisted, p => (-p.1, p.2)
  | .reflected, p => (-p.1, -p.2)

@[simp] theorem CylinderQuotient.act_involutive (q : CylinderQuotient) :
    Function.Involutive (q.act) := by
  cases q <;> intro p <;> simp [CylinderQuotient.act]

/-- Correspondence between `CylinderQuotient` and Section 5's `CylinderKind`. -/
def CylinderQuotient.toCylinderKind : CylinderQuotient → CylinderKind
  | .product => .cover
  | .untwisted => .antipodal
  | .reflected => .diagonal

/-- Inverse correspondence from Section 5's `CylinderKind` to `CylinderQuotient`. -/
def CylinderKind.toCylinderQuotient : CylinderKind → CylinderQuotient
  | .cover => .product
  | .antipodal => .untwisted
  | .diagonal => .reflected

@[simp] theorem CylinderQuotient.toCylinderKind_toCylinderQuotient (q : CylinderQuotient) :
    q.toCylinderKind.toCylinderQuotient = q := by
  cases q <;> rfl

@[simp] theorem CylinderKind.toCylinderQuotient_toCylinderKind (k : CylinderKind) :
    k.toCylinderQuotient.toCylinderKind = k := by
  cases k <;> rfl

/-- The pointwise pullback of a Riemannian metric along a map of manifolds.  Unlike
`pullbackMetricCoefficients`, the source may be any manifold,
not only a normed vector space. -/
noncomputable def pullbackCoeff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (φ : N → M) (z : N) :
    TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ :=
  (g.inner (φ z)).bilinearComp (mfderiv J I φ z) (mfderiv J I φ z)

/-- A smooth chart on a cylindrical quotient (`product`, `untwisted`, or `reflected`),
represented equivariantly on an open `quot`-invariant domain `source ⊆ Cyl`:
- `toFun : Cyl → M` is a smooth local diffeomorphism at every `z ∈ source`;
- `toFun` has exact `quot`-orbits as fibers on `source`:
  `toFun z₁ = toFun z₂ ↔ z₁ = z₂ ∨ z₁ = quot.act z₂`.
For `quot = .product` this is a smooth embedding on `source`; for `.untwisted` and `.reflected`
it descends to a smooth embedding of the degree-two quotient `source / quot` into `M` without
contradicting injectivity at `(p, 0)` vs `(-p, 0)`. -/
structure CylQuotientChart (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (quot : CylinderQuotient) where
  toFun : Cyl → M
  source : Set Cyl
  open_source : IsOpen source
  source_invariant : ∀ z ∈ source, quot.act z ∈ source
  localDiffeo : ∀ z ∈ source,
    IsLocalDiffeomorphAt CylModel (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ toFun z
  fiber_eq : ∀ z₁ ∈ source, ∀ z₂ ∈ source,
    toFun z₁ = toFun z₂ ↔ z₁ = z₂ ∨ z₁ = quot.act z₂

instance {quot : CylinderQuotient} :
    CoeFun (CylQuotientChart M quot) (fun _ => Cyl → M) where
  coe Φ := Φ.toFun

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold (𝓡 3) M] in
theorem CylQuotientChart.equivariant {quot : CylinderQuotient}
    (Φ : CylQuotientChart M quot) {z : Cyl} (hz : z ∈ Φ.source) :
    Φ (quot.act z) = Φ z :=
  (Φ.fiber_eq (quot.act z) (Φ.source_invariant z hz) z hz).mpr (Or.inr rfl)

/-- The image of a cylindrical quotient chart in `M`. -/
def CylQuotientChart.target {quot : CylinderQuotient}
    (Φ : CylQuotientChart M quot) : Set M :=
  Φ.toFun '' Φ.source

/-- Descend a `quot`-invariant function `f : Cyl → ℝ` to `M` on `Φ.target` (extended by `0`
outside `Φ.target`).  Independence of the chosen preimage follows from `Φ.fiber_eq`. -/
noncomputable def CylQuotientChart.descend {quot : CylinderQuotient}
    (Φ : CylQuotientChart M quot) (f : Cyl → ℝ) (y : M) : ℝ := by
  classical
  exact if hy : ∃ z ∈ Φ.source, Φ z = y then f (Classical.choose hy) else 0

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold (𝓡 3) M] in
theorem CylQuotientChart.descend_apply {quot : CylinderQuotient}
    (Φ : CylQuotientChart M quot) {f : Cyl → ℝ}
    (hf : ∀ z : Cyl, f (quot.act z) = f z) {z : Cyl} (hz : z ∈ Φ.source) :
    Φ.descend f (Φ z) = f z := by
  classical
  have hex : ∃ w ∈ Φ.source, Φ w = Φ z := ⟨z, hz, rfl⟩
  have hspec := Classical.choose_spec hex
  simp only [CylQuotientChart.descend, hex, ↓reduceDIte]
  rcases (Φ.fiber_eq _ hspec.1 z hz).mp hspec.2 with h | h
  · rw [h]
  · rw [h, hf]

/-- A chart from the product cylinder (mod `quotient`) to `M`, with its quotient action and the
quadratic metric expansion of `eq:slow-kernel-initial`. -/
structure CylindricalChart (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)
    (a R : ℝ) (hR : 0 < R) where
  /-- The quotient action respected by the chart. -/
  quotient : CylinderQuotient
  /-- The quotient-aware smooth local diffeomorphism from the product cylinder into `M`. -/
  chart : CylQuotientChart M quotient
  /-- The chart domain contains the tube `|x| ≤ R`. -/
  source_contains : ∀ z : Cyl, z.2 ^ 2 ≤ R ^ 2 → z ∈ chart.source
  /-- The metric remainder, as a smooth symmetric two-tensor in the model chart. -/
  zeta : (z : Cyl) → TangentSpace CylModel z →L[ℝ] TangentSpace CylModel z →L[ℝ] ℝ
  /-- The pullback has exactly the quadratic expansion. -/
  expansion : ∀ z : Cyl, z.2 ^ 2 ≤ R ^ 2 →
    ∀ v w : TangentSpace CylModel z,
      pullbackCoeff (g := g) (chart : Cyl → M) z v w =
        slowModelCoeff a R hR z v w + zeta z v w


/-- A chart-based `C^k` norm on a compact subset of the model cylinder: the sum over
`0 ≤ j ≤ k` of the suprema of the operator norms of the iterated Fréchet derivatives.
For a fixed atlas this is equivalent to the covariant `C^k` norm used in the manuscript,
and the unspecified constants in the statements absorb the equivalence. -/
noncomputable def ckNormOnChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (f : V → ℝ) (K : Set V) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ⨆ u : K, ENNReal.ofReal ‖iteratedFDeriv ℝ j f u‖

/-- The `(i,j)` component of a bilinear form on the model cylinder, in the centered chart at
the point `z`, as a function on the model vector space. -/
noncomputable def coeffChartFun
    (A : (z : Cyl) → TangentSpace CylModel z →L[ℝ] TangentSpace CylModel z →L[ℝ] ℝ)
    (z : Cyl) (i j : Fin (Module.finrank ℝ CylinderModelSpace))
    (u : CylinderModelSpace) : ℝ :=
  let w : Cyl := (extChartAt CylModel z).symm u
  A w (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) w i)
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) w j)

/-- A local `C^k` norm of a bilinear form on the model cylinder on a set `K` of points: at
each `z ∈ K` use the centered chart at `z` and the unit model ball.  This avoids the false
claim that one chart covers an unbounded tube; the unspecified constants in the manuscript
absorb the chart-dependence. -/
noncomputable def coeffCkNorm
    (k : ℕ) (A : (z : Cyl) → TangentSpace CylModel z →L[ℝ] TangentSpace CylModel z →L[ℝ] ℝ)
    (K : Set Cyl) : ℝ≥0∞ :=
  ∑ i, ∑ j, ⨆ z : K, ckNormOnChart k (coeffChartFun A z i j)
    (Metric.ball (extChartAt CylModel (z : Cyl) (z : Cyl)) 1)


/-- A weighted local `C^k` norm on the model cylinder, with the Gaussian weight
`exp(-x²/8)` of `prop:transport-good-slice`. -/
noncomputable def weightedCoeffCkNorm
    (k : ℕ) (A : (z : Cyl) → TangentSpace CylModel z →L[ℝ] TangentSpace CylModel z →L[ℝ] ℝ)
    (K : Set Cyl) : ℝ≥0∞ :=
  ∑ i, ∑ j, ⨆ z : K, ckNormOnChart k
    (fun u : CylinderModelSpace =>
      Real.exp (-(((extChartAt CylModel (z : Cyl)).symm u).2 ^ 2) / 8) *
        coeffChartFun A (z : Cyl) i j u)
    (Metric.ball (extChartAt CylModel (z : Cyl) (z : Cyl)) 1)

/-- The full Riemann curvature norm `|Rm|` of a flow at a regular time. -/
noncomputable def flowCurvatureNorm {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt
    (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (F.S.family.metric t) x 4
      (metricRm04 (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
        (F.S.family.metric t) x))

/-- The scalar curvature `R` of a flow at a regular time. -/
noncomputable def flowScalar {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (t : ℝ) (x : M) : ℝ :=
  metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (F.S.family.metric t) x

/-- The curvature-normalized metric `τ⁻¹ g(t)` at the observation time `t`. -/
noncomputable def normalizedMetric {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (t : ℝ) (ht : t < T) :
    SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M :=
  scaleMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) ((T - t)⁻¹)
    (inv_pos.mpr (sub_pos.mpr ht)) (F.S.family.metric t)

/-- The curvature-normalized metric with a junk value outside the regular interval; this is
the totalized form used in the statement layer so that block-time side conditions do not
appear as proof terms inside metric expressions. -/
noncomputable def normalizedMetricAt
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (t : ℝ) :
    SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M :=
  if h : t < T then normalizedMetric F t h else F.S.family.metric t

/-- The fixed-initial-slice rescaled flow `g'(s) = τ₀⁻¹ g(t₀ + τ₀ s)` with `τ₀ = T - t₀`
(`paper/generic-type-i.tex`, line 5351), mapping `s = 0` to `t₀` with scale `(T - t₀)⁻¹` and
`s ∈ [0, 1)` to `[t₀, T)`. -/
noncomputable def sliceRescaledMetric
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (t0 s : ℝ) :
    SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M :=
  if h : t0 < T then
    scaleMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) ((T - t0)⁻¹)
      (inv_pos.mpr (sub_pos.mpr h)) (F.S.family.metric (t0 + (T - t0) * s))
  else F.S.family.metric (t0 + (T - t0) * s)

/-- Pointed, measured cylindrical tangent-flow predicate tied to the selected terminal kernel `z`
and quotient kind `quot`, directly via Section 5's `Sec05RestHasCylindricalTangent`
(`GenericTypeI/Statements/Section05Rest.lean:666`). -/
def HasCylindricalTangentOfKind
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient) : Prop :=
  Sec05RestHasCylindricalTangent (S := F.S) (K := K) (T := T) (hT := F.time_pos) z
    quot.toCylinderKind

/-- The terminal kernel `z` has a cylindrical parabolic tangent flow (of one of the three
quotient types) in Bamler's pointed, measured metric-flow sense. -/
def HasCylindricalTangent
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K) : Prop :=
  ∃ quot : CylinderQuotient, HasCylindricalTangentOfKind F K z quot


/-- The entropy drop `Δ(s) = D(s - log 2) - D(s + log 2)` of Theorem `thm:proper-dichotomy`
(manuscript line 3679). -/
noncomputable def entropyDrop {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) : ℝ :=
  entropyDeficit (S := F.S) (K := K) z (s - Real.log 2) -
    entropyDeficit (S := F.S) (K := K) z (s + Real.log 2)

/-- A smooth cutoff equal to one below `2.35` and zero above `2.65`, used in the moment
`u(s)` of Theorem `thm:proper-dichotomy`. -/
noncomputable def slowCutoff (x : ℝ) : ℝ :=
  (1 - axialCutoff (0.15 : ℝ) (by norm_num) (x - 2.5)) *
    axialCutoff (1 : ℝ) (by norm_num) (x - 2)

/-- The integrand `b` of the localized moment `u(s)` (manuscript lines 3687--3691). -/
noncomputable def slowMomentIntegrand
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) (y : M) : ℝ :=
  let τ : ℝ := Real.exp (-s)
  let g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M :=
    F.S.family.metric (T - τ)
  let f : M → ℝ := terminalKernelPotential (S := F.S) (K := K) z (T - τ)
  let c : ℝ := 1 + terminalEntropyLimit (S := F.S) (K := K) z
  let yy : ℝ := f y - c
  let grad : (y : M) → TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) y :=
    fun y => DifferentialGeometry.Geometry.Operator.gradientFun
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g f y
  let gradSq : ℝ := g.inner y (grad y) (grad y)
  (2 * yy + 2) * metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g y +
    2 * yy * gradSq + 2 * yy ^ 2 - 2 * yy - 2

/-- The model (Gaussian product) part of the localized moment `u(s)`, i.e. the second
integral in manuscript lines 3689--3691. -/
noncomputable def slowModelMoment
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) : ℝ :=
  let c : ℝ := 1 + terminalEntropyLimit (S := F.S) (K := K) z
  (1 / Real.sqrt (4 * Real.pi)) * (1 / (4 * Real.pi)) *
    ∫ p : ℝ × SpatialNeckSphere,
      slowCutoff ((p.1 ^ 2 / 4) / Real.log s) * 4 * ((p.1 ^ 2 / 4) - c) ^ 2 *
        Real.exp (-(p.1 ^ 2) / 4)
      ∂((volume : Measure ℝ).prod
        (riemannianVolumeMeasure (I := 𝓡 2) (M := SpatialNeckSphere)
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))

/-- The localized moment `u(s)` over a selected component `U` of the slice, in the
normalization of manuscript lines 3687--3691. -/
noncomputable def slowMomentOn
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (U : Set M) (s : ℝ) : ℝ :=
  let τ : ℝ := Real.exp (-s)
  if 0 < τ ∧ τ ≤ T then
    (1 / 8 : ℝ) *
      ((∫ y in U, slowCutoff
          (terminalKernelPotential (S := F.S) (K := K) z (T - τ) y / Real.log s) *
          slowMomentIntegrand (F := F) (K := K) z s y
        ∂(z.measureVal (T - τ) : Measure M)) -
        slowModelMoment (F := F) (K := K) z s)
  else 0

/-- The whole-slice moment, the specialization of `slowMomentOn` to `U = univ`. -/
noncomputable def slowMoment
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) : ℝ :=
  slowMomentOn (F := F) (K := K) z Set.univ s

/-- The slow entropy law of Theorem `thm:proper-dichotomy` (manuscript lines 3697--3701):
`D(s) = 1/(6s³) + O_ε(s^{-4+ε})` and `Δ(s) = O_ε(s^{-4+ε})` for every `ε > 0`. -/
def SlowEntropyLaw {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
    |entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3)| ≤
      C * s ^ (-4 + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
    |entropyDrop (F := F) (K := K) z s| ≤ C * s ^ (-4 + ε))

/-- The moment law `u(s) = 1/(4s)+O_ε(s^{-2+ε})` of the slow branch, with the manuscript's
selected component `U_s` carrying more than half the kernel probability and lying in
`{f < (14/5) log s}`. -/
def SlowMomentLaw {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K) : Prop :=
  ∃ U : ℝ → Set M,
    (∀ᶠ s : ℝ in atTop,
      (U s).Nonempty ∧
      U s ⊆ {y : M | terminalKernelPotential (S := F.S) (K := K) z
        (T - Real.exp (-s)) y < (14 / 5) * Real.log s} ∧
      IsPreconnected (U s) ∧
      (∀ D : Set M,
        U s ⊆ D →
        D ⊆ {y : M | terminalKernelPotential (S := F.S) (K := K) z
          (T - Real.exp (-s)) y < (14 / 5) * Real.log s} →
        IsPreconnected D → D ⊆ U s) ∧
      (ENNReal.ofReal (1 / 2) <
        (z.measureVal (T - Real.exp (-s)) : Measure M) (U s))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
      |slowMomentOn (F := F) (K := K) z (U s) s - 1 / (4 * s)| ≤ C * s ^ (-2 + ε)

/-- The full slow branch of Theorem `thm:proper-dichotomy`: the entropy law and the moment
law. -/
def IsSlowBranch {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K) : Prop :=
  SlowEntropyLaw (F := F) (K := K) z ∧ SlowMomentLaw (F := F) (K := K) z

/-- The two-sided cubic bound used in `thm:slow-fixed-test`
(manuscript lines 8588--8590): `0 < liminf s³ D(s) ≤ limsup s³ D(s) < ∞`. -/
def HasTwoSidedCubicEntropy
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ Filter.liminf
      (fun s : ℝ => s ^ 3 * entropyDeficit (S := F.S) (K := K) z s) atTop ∧
    Filter.limsup (fun s : ℝ => s ^ 3 * entropyDeficit (S := F.S) (K := K) z s) atTop ≤ C

/-- `D(s)` fails to be `O_B(s^{-B})` for some `B > 0` (Corollary `cor:nonrapid-fixed-test`,
manuscript lines 8930--8936). -/
def FailsRapidEntropyDecay
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ¬ ∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
    entropyDeficit (S := F.S) (K := K) z s ≤ C * s ^ (-B)

/-- `D(s) = O_B(s^{-B})` for every `B > 0`. -/
def RapidEntropyDecay
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
    entropyDeficit (S := F.S) (K := K) z s ≤ C * s ^ (-B)

/-- A Type I neighbourhood of the terminal kernel `z` in the regular-and-terminal topology
(Theorem `thm:slow-kernel-neighborhood`, manuscript lines 4661--4666). -/
def IsTypeINeighborhood
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K) : Prop :=
  ∃ tstar : ℝ, ∃ htstar : 0 ≤ tstar, tstar < T ∧
    ∃ O : Set (SpacetimeWithTerminalKernels F.S K), IsOpen O ∧ Sum.inr z ∈ O ∧
      ∃ C : ℝ, ∀ (p : M) (t : ℝ) (ht : t ∈ Set.Ioo tstar T),
        Sum.inl (p, ⟨t, ⟨le_of_lt (lt_of_le_of_lt htstar ht.1), ht.2⟩⟩) ∈ O →
          (T - t) * flowCurvatureNorm F t p ≤ C

/-- The fixed-slice heat test of Theorem `thm:slow-fixed-test` (manuscript lines 8573--8585):
for every prescribed earlier slice `u`, one smooth test function separates the heat measures of
all sufficiently late Type I poles from `ν_{z;u}`. -/
def HasFixedSliceTypeITest
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u < T →
    ∃ ψ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯,
      ∃ δ : ℝ, 0 < δ ∧ ∃ tstar : ℝ, tstar ∈ Set.Ioo u T ∧ ∃ C : ℝ,
        ∀ (p : M) (t : ℝ) (_ht : t ∈ Set.Ioo tstar T),
          |(∫ y, ψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t u) -
            (∫ y, ψ y ∂(z.measureVal u : Measure M))| < δ →
          (T - t) * flowCurvatureNorm F t p ≤ C


/-- The total length of a ray `γ : ℝ → U` on `[0, ∞)`, as the supremum of sums of Riemannian
distances over all finite increasing partitions `0 = a₀ ≤ a₁ ≤ ... ≤ aₙ` in `[0, ∞)`. -/
noncomputable def rayLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {U : Type*} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U]
    (g : SmoothRiemannianMetric I U) (γ : ℝ → U) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (a : Fin (n + 1) → ℝ),
    ⨆ (_ : Monotone a ∧ a 0 = 0),
      ∑ i : Fin n, riemannianEDistOf (I := I) g (γ (a i.castSucc)) (γ (a i.succ))

/-- The escape distance `d_∂(p)` of `lem:slow-cover-canonical` (manuscript line 5910): the
infimum of total lengths on `[0, ∞)` of continuous curves starting at `p` and leaving every
compact subset of `U`. If no such curve has finite length, the value is `⊤`. -/
noncomputable def properEscapeDistance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {U : Type*} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U]
    (g : SmoothRiemannianMetric I U) (p : U) : ℝ≥0∞ :=
  ⨅ L : {L : ℝ≥0∞ | ∃ γ : ℝ → U, Continuous γ ∧ γ 0 = p ∧
      Tendsto γ atTop (Filter.cocompact U) ∧ rayLength g γ ≤ L}, L.1

/-- The intrinsic radius `r₂(p,t)` of the homology test (manuscript lines 6001--6007),
computed with the intrinsic ball of the metric `g` on the time slice: the infimum of radii
`u > 0` for which the image of `H₂(B_g(p,u);ℤ)` in `H₂(U;ℤ)` is nonzero.  The value is `⊤`
if no such radius exists. -/
noncomputable def secondHomologyRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {U : Type u} [TopologicalSpace U] [ChartedSpace H U]
    [IsManifold I ∞ U] [ConnectedSpace U] [T3Space U]
    (g : SmoothRiemannianMetric I U) (p : U) : ℝ≥0∞ :=
  letI : MetricSpace U := inducedMetricSpace g
  ⨅ u : {u : ℝ // 0 < u ∧ ∃ α : integralSingularHomology 2 (Metric.ball p u),
      integralSingularHomologyMap 2 ⟨Subtype.val, continuous_subtype_val⟩ α ≠ 0},
    ENNReal.ofReal u.1

/-- A centered spatial `δ`-neck of scale `ρ` at `p`: a chart from a sufficiently long product
cylinder `{|x| ≤ L}` (`L > 50`), centered at the axial coordinate `0`, containing `B(p, 50ρ)`
with central sphere in `B(p, 6ρ)`, on which the scalar-normalized metric `ρ⁻² φ^* g` is
`C^4`-close to the round cylinder `dx² + g_S` (`paper/generic-type-i.tex`, lines 5911--5914). -/
def IsSpatialDeltaNeck
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (t : ℝ) (p : M) (δ ρ : ℝ) : Prop :=
  letI : MetricSpace M := inducedMetricSpace (F.S.family.metric t)
  0 < δ ∧ 0 < ρ ∧
    ∃ (L : ℝ) (chart : PartialDiffeomorph CylModel (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) Cyl M
        (∞ : WithTop ℕ∞)) (z₀ : Cyl),
      50 < L ∧ z₀.2 = 0 ∧ chart z₀ = p ∧
      (∀ w : Cyl, |w.2| ≤ L → w ∈ (chart).source) ∧
      chart '' {w : Cyl | w.2 = 0} ⊆ Metric.ball p (6 * ρ) ∧
      Metric.ball p (50 * ρ) ⊆ chart '' {w : Cyl | |w.2| ≤ L} ∧
      coeffCkNorm 4
        (fun w : Cyl => (ρ ^ 2)⁻¹ • pullbackCoeff (g := F.S.family.metric t) (chart : Cyl → M) w -
          slowModelCoeff 0 1 (by norm_num : (0 : ℝ) < 1) w)
        {w : Cyl | |w.2| ≤ L} ≤ ENNReal.ofReal δ

/-- The material-collar data of `lem:slow-neck-region` and the persistence theorem: a fixed
material tube `N` in the product cover, its projection to `M`, a cutoff `ξ`, and the mass
lower bound `∫ ξ dν_{z;u} > 7/8` at the selected slice `u`. -/
structure SlowCollarData
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (u : ℝ) where
  /-- Radius `B` of the protected tube. -/
  B : ℝ
  B_pos : 0 < B
  /-- The outer collar radius `B₀ > 10B`. -/
  B0 : ℝ
  B0_gt : 10 * B < B0
  /-- The material region in the product cover. -/
  N : Set Cyl
  N_nonempty : N.Nonempty
  N_bound : ∀ p : Cyl, p ∈ N → |p.2| ≤ 4 * B
  /-- The comparison chart projecting the material region to `M`. -/
  chart : PartialDiffeomorph CylModel (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) Cyl M
    (∞ : WithTop ℕ∞)
  N_subset_source : N ⊆ chart.source
  /-- Its projection to `M`, exactly the image of the material region. -/
  N_M : Set M
  N_M_eq : N_M = chart '' N
  /-- The cutoff on `M`. -/
  xi : M → ℝ
  xi_smooth : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℝ) ∞ xi
  xi_range : ∀ x : M, 0 ≤ xi x ∧ xi x ≤ 1
  /-- The mass of the reference terminal kernel on the cutoff is larger than `7/8`. -/
  mass : (∫ x, xi x ∂(z.measureVal u : Measure M)) > 7 / 8
  /-- The support of the cutoff is contained in the projected material region. -/
  support_subset : Function.support xi ⊆ N_M


/-- A chart-basis pairing of the curvature operator with a symmetric two-tensor, used to state
the bound on `λ_max(Rm_*)` in `lem:slow-reference` (manuscript line 5188).  The chart basis is
fixed; the unspecified constants in the lemma absorb the comparison with the metric-orthonormal
operator norm. -/
noncomputable def curvatureOperatorPairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
  ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
    metricRm04 (I := I) (M := M) g x ![cb x i, cb x j, cb x k, cb x l] *
      h (cb x i) (cb x k) * h (cb x j) (cb x l)

/-- The metric square norm of a chart-basis symmetric two-tensor, using the inverse Gram
matrix in the centered chart. -/
noncomputable def sym02ChartNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
  ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Operator.chartInvGramMatrix g x x i k *
      DifferentialGeometry.Geometry.Operator.chartInvGramMatrix g x x j l *
      h (cb x i) (cb x j) * h (cb x k) (cb x l)

/-- The Rayleigh-quotient maximum of the curvature quadratic form on symmetric two-tensors,
in the centered chart with the metric inverse-Gram normalization. -/
noncomputable def lambdaMaxRm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  sSup {q : ℝ | ∃ h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
    (∀ v w, h v w = h w v) ∧ 0 < sym02ChartNormSq g x h ∧
      q = curvatureOperatorPairing g x h / sym02ChartNormSq g x h}

/-- A chart component of the Riemann tensor in the centered chart at `x₀`. -/
noncomputable def rmChartComponent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j k l : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun u =>
    let y : M := (extChartAt I x₀).symm u
    metricRm04 (I := I) (M := M) g y ![cb y i, cb y j, cb y k, cb y l]

/-- A chart-based `C^k` norm `|∇^k Rm|` at a point, obtained by summing the chartwise
`C^k` norms of all curvature components. -/
noncomputable def rmJetNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M) (k : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
  ∑ l : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
    ckNormOnChart k (rmChartComponent g x i j l m)
      (Metric.ball (extChartAt I x x) 1)

/-- The Hessian norm `|∇² x|` of the axial coordinate, used in `lem:slow-reference`. -/
noncomputable def hessianNorm (g : SmoothRiemannianMetric CylModel Cyl) (f : Cyl → ℝ)
    (x : Cyl) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := CylModel) (M := Cyl) g x 2
    (hessianTensorAt g f x))


/-- The `i`-th coordinate of a model vector in the chart model basis. -/
noncomputable def modelCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) (i : Fin (Module.finrank ℝ E)) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v i

/-- The chart expression of the tension field of a map `χ : M → N` between manifolds of
dimensions `dim M` and `dim N`, generalizing Bamler--Kleinert's `chartTension` to arbitrary
model spaces.  It is the coordinate form of
`Σ_i (∇^{g_N}_{dχ(e_i)} dχ(e_i) - dχ(∇^{g_M}_{e_i} e_i))`. -/
noncomputable def chartTensionGen
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (g₁ : SmoothRiemannianMetric I₁ M₁) (g₂ : SmoothRiemannianMetric I₂ M₂)
    (χ : M₁ → M₂) (y : M₁) (k : Fin (Module.finrank ℝ E₂)) : ℝ :=
  let z : E₁ := extChartAt I₁ y y
  let F : E₁ → E₂ := fun w => extChartAt I₂ (χ y) (χ ((extChartAt I₁ y).symm w))
  ∑ i : Fin (Module.finrank ℝ E₁), ∑ j : Fin (Module.finrank ℝ E₁),
    DifferentialGeometry.Geometry.Operator.chartInvGramMatrix g₁ y y i j *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E₁) i
          (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E₁) j
            (fun u => modelCoord (F u) k) w) z
        - ∑ l : Fin (Module.finrank ℝ E₁),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g₁ y i j l z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E₁) l
                (fun u => modelCoord (F u) k) z
        + ∑ a : Fin (Module.finrank ℝ E₂), ∑ b : Fin (Module.finrank ℝ E₂),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g₂ (χ y) a b k (F z) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E₁) i
                (fun u => modelCoord (F u) a) z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E₁) j
                (fun u => modelCoord (F u) b) z)

/-- The tension vector of a map between Riemannian manifolds, assembled from the chart
components of `chartTensionGen` in the centered chart basis at the image point. -/
noncomputable def tensionVecGen
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (g₁ : SmoothRiemannianMetric I₁ M₁) (g₂ : SmoothRiemannianMetric I₂ M₂)
    (χ : M₁ → M₂) (y : M₁) : TangentSpace I₂ (χ y) :=
  ∑ k : Fin (Module.finrank ℝ E₂),
    chartTensionGen g₁ g₂ χ y k •
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I₂) (χ y) k


/-- The harmonic map heat flow equation `∂_t ψ = Δ_{g_M(t),g_N(t)} ψ`, with the tension defined
by `tensionVecGen`.  The map `ψ` is the inverse of the comparison map in
`lem:slow-one-block`; this is the equation used in the manuscript (lines 5390--5392 and
the proof of `prop:fixed-collar-extension`). -/
def IsHarmonicMapHeatFlow
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (g₁ : ℝ → SmoothRiemannianMetric I₁ M₁) (g₂ : ℝ → SmoothRiemannianMetric I₂ M₂)
    (ψ : ℝ → M₁ → M₂) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I₁) I₂ ∞ (fun q : ℝ × M₁ => ψ q.1 q.2) ∧
    ∀ (t : ℝ) (y : M₁),
      HasMFDerivAt 𝓘(ℝ, ℝ) I₂ (fun s : ℝ => ψ s y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (tensionVecGen (g₁ t) (g₂ t) (ψ t) y))


/-- The full curvature norm of the maximal flow with initial metric `g0`. -/
noncomputable def maxFlowCurvatureNorm
    (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt
    (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (maximalFlowMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 t) x 4
      (metricRm04 (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
        (maximalFlowMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 t) x))

/-- The scalar curvature of the maximal flow with initial metric `g0`. -/
noncomputable def maxFlowScalar
    (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t : ℝ) (x : M) : ℝ :=
  metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (maximalFlowMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 t) x

/-- Convert a continuous bilinear form on `TangentSpace CylModel w` into a `(0, 2)`-tensor in
`Tensor0SSpace 2 CylModel w`, for intrinsic metric-norm measurement. -/
noncomputable def slowBilinToTensor02 (w : Cyl)
    (h : TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ) :
    Tensor0SBundle.Tensor0SSpace 2 CylModel w :=
  (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := CylModel) (M := Cyl) 2 w).symm
    { toFun := fun v => h (v 0) (v 1)
      map_update_add' := fun m i a b => by
        fin_cases i
        · simp [Function.update, h.map_add]
        · simp [Function.update, (h (m 0)).map_add]
      map_update_smul' := fun m i c a => by
        fin_cases i
        · simp [Function.update]
        · simp [Function.update]
      cont := by
        have h1 : Continuous (fun v : Fin 2 → TangentSpace CylModel w => v 0) := continuous_apply 0
        have h2 : Continuous (fun v : Fin 2 → TangentSpace CylModel w => v 1) := continuous_apply 1
        exact h.continuous₂.comp (h1.prodMk h2) }

@[simp] theorem slowBilinToTensor02_apply (w : Cyl)
    (h : TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ)
    (v : Fin 2 → TangentSpace CylModel w) :
    slowBilinToTensor02 w h v = h (v 0) (v 1) := by
  unfold slowBilinToTensor02
  exact congrFun (congrArg DFunLike.coe
    (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv_symm_apply
      (I := CylModel) (M := Cyl) 2 w _)) v

/-- Intrinsic squared metric norm `|h|_{g_*}^2` of a `(0, 2)` bilinear form `h` relative to the
reference metric `gstar` at `w : Cyl`. -/
noncomputable def relMetricNormSq (gstar : SmoothRiemannianMetric CylModel Cyl) (w : Cyl)
    (h : TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ) : ℝ :=
  Tensor0SBundle.normSq0S (I := CylModel) (M := Cyl) gstar w 2 (slowBilinToTensor02 w h)

/-- Pointwise relative `C⁰` closeness `|Φ^* g - g_*|_{g_*} ≤ η` on `K ⊆ Cyl`
(`paper/generic-type-i.tex`, lines 5389 and 5514). -/
noncomputable def MetricRelC0CloseToReference
    {quot : CylinderQuotient}
    (g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)
    (Φ : CylQuotientChart M quot)
    (gstar : SmoothRiemannianMetric CylModel Cyl)
    (K : Set Cyl) (η : ℝ) : Prop :=
  K ⊆ Φ.source ∧
    ∀ w ∈ K,
      Real.sqrt (relMetricNormSq gstar w
        (pullbackCoeff (g := g) (Φ : Cyl → M) w - gstar.inner w)) ≤ η

/-- Rescale a `(0, 2)` bilinear-form field `h` on `Cyl` into block units `r > 0`:
`y = x / r` (`x = r y`) and metrics divided by `r²` (`paper/generic-type-i.tex`, lines 5404,
5752): `(r⁻² α_r^* h)(p, y)((u₁, s₁), (u₂, s₂)) = r⁻² h(p, r y)((u₁, r s₁), (u₂, r s₂))`.
On a spherical perturbation `h = r² g_S`, this returns `g_S` independent of `r`. -/
noncomputable def blockRescaledTensor (r : ℝ)
    (h : (w : Cyl) → TangentSpace CylModel w →L[ℝ] TangentSpace CylModel w →L[ℝ] ℝ)
    (y : Cyl) :
    TangentSpace CylModel y →L[ℝ] TangentSpace CylModel y →L[ℝ] ℝ :=
  (r ^ 2)⁻¹ •
    (h (y.1, r * y.2)).bilinearComp
      (ContinuousLinearMap.prodMap
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y.1))
        (r • ContinuousLinearMap.id ℝ ℝ))
      (ContinuousLinearMap.prodMap
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y.1))
        (r • ContinuousLinearMap.id ℝ ℝ))

/-- Relative `C^m` closeness of `Φ^* g - g_*` on `K ⊆ Cyl` in block units `r > 0`
(`y = x / r`, metrics divided by `r²`): combines the intrinsic pointwise relative `C⁰` bound
`|Φ^* g - g_*|_{g_*} ≤ η` on `K` with the `C^m` bound on `blockRescaledTensor r (Φ^* g - g_*)`
over `{y : Cyl | (y.1, r * y.2) ∈ K}`. -/
noncomputable def MetricBlockCkCloseToReference
    {quot : CylinderQuotient}
    (g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)
    (Φ : CylQuotientChart M quot)
    (gstar : SmoothRiemannianMetric CylModel Cyl)
    (r : ℝ) (m : ℕ) (K : Set Cyl) (η : ℝ) : Prop :=
  MetricRelC0CloseToReference g Φ gstar K η ∧
    coeffCkNorm m
      (blockRescaledTensor r
        (fun w : Cyl => pullbackCoeff (g := g) (Φ : Cyl → M) w - gstar.inner w))
      {y : Cyl | (y.1, r * y.2) ∈ K} ≤ ENNReal.ofReal η

/-- The initial `C^16` threshold in block units `r = √lam` used in `lem:slow-one-block`
(`paper/generic-type-i.tex`, lines 5385--5387). -/
noncomputable def InitialC16Threshold
    {quot : CylinderQuotient}
    (g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M)
    (Φ₀ : CylQuotientChart M quot)
    (gstar : SmoothRiemannianMetric CylModel Cyl)
    (lam l η₀ : ℝ) : Prop :=
  MetricBlockCkCloseToReference g Φ₀ gstar (Real.sqrt lam) 16
    {p : Cyl | |p.2| < l} η₀


/-- A connected open three-manifold `U` with the pulled-back metric of a Ricci flow, used as the
covering manifold of `lem:slow-cover-canonical` and the homology test.  Only the intrinsic
metric and the basepoint enter the two statements. -/
structure CoveringSetup where
  U : Type u
  [top : TopologicalSpace U]
  [chart : ChartedSpace (EuclideanSpace ℝ (Fin 3)) U]
  [smooth : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ U]
  [connected : ConnectedSpace U]
  [t2 : T2Space U]
  [sigma : SigmaCompactSpace U]
  g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U
  base : U

attribute [instance] CoveringSetup.top CoveringSetup.chart CoveringSetup.smooth
  CoveringSetup.connected CoveringSetup.t2 CoveringSetup.sigma

/-- A family of arbitrarily late pairs of material collars for a terminal kernel, as assumed in
the persistence theorem (manuscript lines 7237--7243). -/
structure SlowCollarFamily
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K) : Type u where
  Bmin : ℝ
  Bmin_pos : 0 < Bmin
  collar : ∀ (B ε : ℝ), Bmin ≤ B → 0 < ε → ∃ u : ℝ,
    T - ε < u ∧ u < T ∧
      ∃ D : SlowCollarData F K z u, D.B = B ∧ 10 * D.B < D.B0


/-- The Gaussian product integral on the model cylinder, with the axial Gaussian of variance
two and the normalized round-sphere probability (manuscript `lem:slow-good-slice`, lines
4689--4691). -/
noncomputable def gaussianProductIntegral (f : Cyl → ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi)) * (1 / (4 * Real.pi)) *
    ∫ p : ℝ × SpatialNeckSphere, f (p.2, p.1) * Real.exp (-(p.1 ^ 2) / 4)
      ∂((volume : Measure ℝ).prod
        (riemannianVolumeMeasure (I := 𝓡 2) (M := SpatialNeckSphere)
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))

/-- Sanity check for the Gaussian model measure: with the unit round sphere normalized by
`4π` and the Gaussian factor `(4π)^{-1/2}`, the model probability has total mass one. -/
theorem gaussianProductIntegral_one : gaussianProductIntegral (fun _ => 1) = 1 := by
  unfold gaussianProductIntegral
  simp only [one_mul]
  have : IsFiniteMeasure
      (riemannianVolumeMeasure (I := 𝓡 2) (M := SpatialNeckSphere)
        (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) :=
    ⟨by rw [DifferentialGeometry.Geometry.riemannianVolumeMeasure_roundMetric_sphere_univ_eq]
        exact ENNReal.ofReal_lt_top⟩
  have hprod : (∫ p : ℝ × SpatialNeckSphere, Real.exp (-(p.1 ^ 2) / 4)
      ∂(volume.prod (riemannianVolumeMeasure (I := 𝓡 2) (M := SpatialNeckSphere)
        (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))) =
      (∫ x : ℝ, Real.exp (-(x ^ 2) / 4)) *
        (∫ _ : SpatialNeckSphere, (1 : ℝ) ∂(riemannianVolumeMeasure (I := 𝓡 2)
          (M := SpatialNeckSphere)
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))) := by
    simpa [mul_comm] using (integral_prod_mul
      (μ := (volume : Measure ℝ))
      (ν := (riemannianVolumeMeasure (I := 𝓡 2) (M := SpatialNeckSphere)
        (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2))))
      (fun x : ℝ => Real.exp (-(x ^ 2) / 4))
      (fun _ : SpatialNeckSphere => (1 : ℝ)))
  rw [hprod]
  rw [integral_const]
  rw [DifferentialGeometry.Geometry.riemannianVolumeMeasure_roundMetric_sphere_univ_real_eq]
  rw [show (∫ x : ℝ, Real.exp (-(x ^ 2) / 4)) = Real.sqrt (4 * Real.pi) by
    have h := integral_gaussian (1 / 4 : ℝ)
    norm_num at h ⊢
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  field_simp [Real.sq_sqrt Real.pi_pos.le]

/-- The pushforward of the terminal-kernel measure at time `t` to the model cylinder by the
inverse of a comparison chart. -/
noncomputable def pushedKernelMeasure
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (chart : PartialDiffeomorph CylModel (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) Cyl M
      (∞ : WithTop ℕ∞)) (t : ℝ) : Measure Cyl :=
  Measure.map (chart.symm : M → Cyl) (z.measureVal t : Measure M)

/-- The full conclusion of `lem:slow-good-slice` for a terminal kernel `z` with cylindrical
tangent quotient `quot`: a family of quotient-`quot` charts for all sufficiently large `s₀`,
with the quadratic expansion, the coefficient bound, the `C^20` remainder bound, `C^16`
convergence of the remainder, and convergence of the normalized lifted kernel measures of `z`
to the Gaussian product measure. -/
structure SlowGoodSliceFamily
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient) : Type u where
  C : ℝ
  C_pos : 0 < C
  a : ℝ → ℝ
  R : ℝ → ℝ
  R_pos : ∀ s0 : ℝ, 0 < R s0
  a_pos : ∀ᶠ s0 : ℝ in atTop, 0 < a s0
  chart : ∀ s0 : ℝ,
    CylindricalChart (M := M)
      (normalizedMetric F (T - Real.exp (-s0))
        (by linarith [Real.exp_pos (-s0)])) (a s0) (R s0) (R_pos s0)
  chart_quotient : ∀ s0 : ℝ, (chart s0).quotient = quot
  radius_eq : ∀ᶠ s0 : ℝ in atTop, R s0 = Real.sqrt (15.5 * Real.log s0)
  a_bound : ∀ᶠ s0 : ℝ in atTop, |s0 * a s0 - 1 / 4| ≤ C * s0 ^ (-(7 / 8 : ℝ))
  zeta_value : ∀ᶠ s0 : ℝ in atTop, ∀ w : Cyl,
    w.2 ^ 2 ≤ (R s0) ^ 2 →
      ‖(chart s0).zeta w‖ ≤
        C * (s0⁻¹) ^ (2 - (1 / 100 : ℝ)) * Real.exp (w.2 ^ 2 / 8)
  zeta_ck : ∀ᶠ s0 : ℝ in atTop, ∀ k : ℕ, k ≤ 20 →
    coeffCkNorm k (chart s0).zeta
      {w : Cyl | |w.2| ≤ R s0} ≤ ENNReal.ofReal C
  zeta_tendsto : ∀ B₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s0 : ℝ in atTop,
    coeffCkNorm 16 (chart s0).zeta
      {w : Cyl | |w.2| ≤ B₀ + 1 + Real.sqrt (15 * Real.log s0)} ≤ ENNReal.ofReal ε
  kernel_converges : ∀ f : Cyl → ℝ, Continuous f → HasCompactSupport f →
    (∀ w : Cyl, f (quot.act w) = f w) →
    Tendsto (fun s0 : ℝ =>
      ∫ y, (chart s0).chart.descend f y
        ∂(z.measureVal (T - Real.exp (-s0)) : Measure M))
      atTop (𝓝 (gaussianProductIntegral f))


/-- The coefficient `∂_t g_* + 2 Ric(g_*)` of the comparison metric
(manuscript lines 5194--5196), written with the time-dependent family `g_*`. -/
noncomputable def ricciFlowErrorCoeff
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl) (t : ℝ) (p : Cyl)
    (v w : TangentSpace CylModel p) : ℝ :=
  deriv (fun s : ℝ => (gstar s).inner p v w) t +
    2 * ricciTensor (I := CylModel) (M := Cyl) (gstar t) p v w

/-- One chart component of the Ricci-flow error `∂_t g_* + 2 Ric(g_*)`. -/
noncomputable def ricciFlowErrorComponent
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl) (t : ℝ) (z₀ : Cyl)
    (i j : Fin (Module.finrank ℝ CylinderModelSpace))
    (u : CylinderModelSpace) : ℝ :=
  let p : Cyl := (extChartAt CylModel z₀).symm u
  deriv (fun s : ℝ => (gstar s).inner p (cb p i) (cb p j)) t +
    2 * ricciTensor (I := CylModel) (M := Cyl) (gstar t) p (cb p i) (cb p j)

/-- The chartwise `C^m` norm of the Ricci-flow error `∂_t g_* + 2 Ric(g_*)`. -/
noncomputable def ricciFlowErrorJetNorm
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl) (t : ℝ) (p : Cyl) (m : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin (Module.finrank ℝ CylinderModelSpace),
  ∑ j : Fin (Module.finrank ℝ CylinderModelSpace),
    ckNormOnChart m (ricciFlowErrorComponent gstar t p i j)
      (Metric.ball (extChartAt CylModel p p) 1)


/-- The radial coordinate projection `q ↦ q.2` on `Cyl`. -/
def slowHeightFun : Cyl → ℝ := fun q => q.2

lemma contMDiff_slowHeightFun : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ slowHeightFun :=
  contMDiff_snd

/-- One-sided time-derivative Ricci-flow error pairing `∂_t⁺ g_* + 2 Ric(g_*)` using
`derivWithin ... (Set.Ico 0 1)` so values at `t = 0` do not depend on `t < 0`. -/
def ricciFlowErrorWithinCoeff
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl) (t : ℝ) (p : Cyl)
    (v w : TangentSpace CylModel p) : ℝ :=
  derivWithin (fun s : ℝ => (gstar s).inner p v w) (Set.Ico 0 1) t +
    2 * ricciTensor (I := CylModel) (M := Cyl) (gstar t) p v w

/-- Convert a continuous bilinear form on `TangentSpace I x` to a `(0, 2)`-tensor. -/
def bilinToTensor02 {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x : M) (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 2 x).symm
    { toFun := fun v => h (v 0) (v 1)
      map_update_add' := fun m i a b => by
        fin_cases i
        · simp [Function.update, (h).map_add]
        · simp [Function.update, (h (m 0)).map_add]
      map_update_smul' := fun m i c a => by
        fin_cases i
        · simp [Function.update]
        · simp [Function.update]
      cont := by
        have h1 : Continuous (fun v : Fin 2 → TangentSpace I x => v 0) := continuous_apply 0
        have h2 : Continuous (fun v : Fin 2 → TangentSpace I x => v 1) := continuous_apply 1
        exact (h.continuous₂).comp (h1.prodMk h2) }

@[simp] lemma bilinToTensor02_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x : M) (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (v : Fin 2 → TangentSpace I x) :
    bilinToTensor02 (I := I) x h v = h (v 0) (v 1) := by
  unfold bilinToTensor02
  exact congrFun (congrArg DFunLike.coe
    (tensor0SSpaceFiberContinuousLinearEquiv_symm_apply (I := I) (M := M) 2 x _)) v

/-- Coordinate-free Lichnerowicz curvature pairing on symmetric `(0, 2)`-tensors:
`⟨Rm(h), h⟩ = ∑ R(e_i, e_j, e_k, e_l) h(e_i, e_l) h(e_j, e_k)`.
With `R(e_1, e_2, e_2, e_1) = +K_S`, this agrees with Hamilton's / manuscript's action
(`paper/generic-type-i.tex`, line 5238): `+2 K_S` on the spherical trace tensor `diag(0, 1, 1)`
(Rayleigh quotient `+K_S`), `-K_S` on spherical trace-free tensors, and `-K_r` on mixed
radial-spherical tensors. -/
def curvatureOperatorPairingInv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  let H := bilinToTensor02 (I := I) x h
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 3)
  inner0S (I := I) g x 4 (metricRm04 (I := I) g x)
    ((Tensor0SSpace.product H H).domDomCongr σ)

/-- Coordinate-free squared Hilbert-Schmidt norm `|h|_g^2` of a `(0, 2)`-bilinear form. -/
def sym02TensorNormSq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  normSq0S (I := I) g x 2 (bilinToTensor02 (I := I) x h)

/-- Metric-invariant Rayleigh-quotient maximum eigenvalue `λ_max(Rm(g, x))` on symmetric
`(0, 2)`-tensors. -/
def lambdaMaxRmInv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  sSup {q : ℝ | ∃ h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
    (∀ v w, h v w = h w v) ∧ 0 < sym02TensorNormSq g x h ∧
      q = curvatureOperatorPairingInv g x h / sym02TensorNormSq g x h}

/-- A centered spatial `δ`-neck of scale `ρ` for an arbitrary connected smooth Riemannian manifold
`U`, using a sufficiently long product neck `{|x| ≤ L}` (`L > 50`) so `B_U(p, 50ρ)` fits inside
the chart image, requiring the defining ball containments `chart '' {x = 0} ⊆ B_U(p, 6ρ)` and
`B_U(p, 50ρ) ⊆ chart '' {|x| ≤ L}`, and measuring the `C^4` error AFTER scalar normalization by
`ρ⁻²` (`paper/generic-type-i.tex`, lines 5911--5914). -/
def IsSpatialDeltaNeckMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {U : Type*} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U]
    [ConnectedSpace U] [T2Space U] [T3Space U] [SigmaCompactSpace U]
    (g : SmoothRiemannianMetric I U)
    (p : U) (δ ρ : ℝ) : Prop :=
  letI : MetricSpace U := inducedMetricSpace g
  0 < δ ∧ 0 < ρ ∧
    ∃ (L : ℝ) (chart : PartialDiffeomorph CylModel I Cyl U (∞ : WithTop ℕ∞)) (z₀ : Cyl),
      50 < L ∧ z₀.2 = 0 ∧ chart z₀ = p ∧
      (∀ w : Cyl, |w.2| ≤ L → w ∈ chart.source) ∧
      chart '' {w : Cyl | w.2 = 0} ⊆ Metric.ball p (6 * ρ) ∧
      Metric.ball p (50 * ρ) ⊆ chart '' {w : Cyl | |w.2| ≤ L} ∧
      coeffCkNorm 4
        (fun w : Cyl => (ρ ^ 2)⁻¹ • pullbackCoeff (g := g) (chart : Cyl → U) w -
          slowModelCoeff 0 1 (by norm_num : (0 : ℝ) < 1) w)
        {w : Cyl | |w.2| ≤ L} ≤ ENNReal.ofReal δ

/-- The integral second homology of `U` vanishes. -/
def ZeroSecondHomology (U : Type u) [TopologicalSpace U] : Prop :=
  Subsingleton (integralSingularHomology 2 U)

/-- The curvature product `(T-t) |Rm|` at a regular pole, extended by zero at terminal poles,
for limsup statements in the terminal topology. -/
noncomputable def terminalCurvatureProduct
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) :
    SpacetimeWithTerminalKernels F.S K → ℝ
  | Sum.inl q => (T - q.2.1) * flowCurvatureNorm F q.2.1 q.1
  | Sum.inr _ => 0

/-- The scalar product `(T-t) R` at a regular pole, extended by zero at terminal poles. -/
noncomputable def terminalScalarProduct
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) :
    SpacetimeWithTerminalKernels F.S K → ℝ
  | Sum.inl q => (T - q.2.1) * flowScalar F q.2.1 q.1
  | Sum.inr _ => 0

/-- The soliton-defect tensor `Φ = g/2 - τ Ric - τ ∇²f` at normalized time `s`
(manuscript lines 3679--3686 and 6774--6781). -/
noncomputable def solitonDefectTensor
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) (x : M) :
    Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (H := EuclideanSpace ℝ (Fin 3)) (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) 2 x :=
  let τ : ℝ := Real.exp (-s)
  let g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M :=
    F.S.family.metric (T - τ)
  (1 / 2 : ℝ) •
      DifferentialGeometry.Geometry.Operator.metricTensor0S
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g x -
    τ • metricRicciAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g x -
    τ • hessianTensorAt g (terminalKernelPotential (S := F.S) (K := K) z (T - τ)) x

/-- A chart component of the soliton-defect tensor `Φ`. -/
noncomputable def phiChartComponent
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) (x₀ : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun u =>
    let x : M := (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀).symm u
    solitonDefectTensor (F := F) (K := K) z s x ![cb x i, cb x j]

/-- The chartwise `C^j` norm `|∇^j Φ|` of the soliton-defect tensor. -/
noncomputable def phiJetNorm
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel F.S K)
    (s : ℝ) (x : M) (j : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
  ∑ l : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
    ckNormOnChart j (phiChartComponent (F := F) (K := K) z s x i l)
      (Metric.ball (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x x) 1)


/-- The conjugate heat kernel measure of a regular pole, bundled as a probability measure
using the closed-flow hypotheses. -/
noncomputable def regularKernelProb
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (p : M) (t v : ℝ) (ht : t ∈ Set.Ico 0 T) (hv : v ∈ Set.Ico 0 T) (hvt : v ≤ t) :
    ProbabilityMeasure M :=
  ⟨conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t v,
    isProbabilityMeasure_conjHeatKernelMeasure_of_closed (S := F.S) (K := K) hK ht hv hvt⟩


/-- The full conclusion of `prop:transport-good-slice` for a terminal kernel `z` with
cylindrical tangent quotient `quot`: the quadratic expansion at every sufficiently large
prescribed time in quotient-`quot` charts, with the stronger remainder bounds `s^{-1.995}` and
`C s^{-2+θ}` on `X² ≤ A log s`. -/
structure TransportGoodSliceFamily
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {T : ℝ} (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient) (η : ℝ) : Type u where
  a : ℝ → ℝ
  R : ℝ → ℝ
  R_pos : ∀ s : ℝ, 0 < R s
  a_pos : ∀ᶠ s : ℝ in atTop, 0 < a s
  chart : ∀ s : ℝ,
    CylindricalChart (M := M)
      (normalizedMetric F (T - Real.exp (-s))
        (by linarith [Real.exp_pos (-s)])) (a s) (R s) (R_pos s)
  chart_quotient : ∀ s : ℝ, (chart s).quotient = quot
  radius_eq : ∀ᶠ s : ℝ in atTop, R s = Real.sqrt ((16 - 4 * η) * Real.log s)
  a_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop,
    |s * a s - 1 / 4| ≤ C * s ^ (-(7 / 8 : ℝ))
  zeta_sharp : ∃ Cm : ℝ, 0 < Cm ∧ ∀ᶠ s : ℝ in atTop, ∀ w : Cyl,
    w.2 ^ 2 ≤ 15.5 * Real.log s →
      ‖(chart s).zeta w‖ ≤ Cm * s ^ (-(1.995 : ℝ)) * Real.exp (w.2 ^ 2 / 8)
  zeta_sharp_ck : ∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∀ᶠ s : ℝ in atTop,
    weightedCoeffCkNorm m (chart s).zeta
      {w : Cyl | w.2 ^ 2 ≤ 15.5 * Real.log s} ≤
      ENNReal.ofReal (Cm * s ^ (-(1.995 : ℝ)))
  zeta_general : ∀ (A θ : ℝ), 0 < A → A < 16 - 4 * η → η / 2 < θ →
    ∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∀ᶠ s : ℝ in atTop,
      weightedCoeffCkNorm m (chart s).zeta
        {w : Cyl | w.2 ^ 2 ≤ A * Real.log s} ≤
        ENNReal.ofReal (Cm * s ^ (-2 + θ))
  zeta_tendsto : ∀ B₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
    coeffCkNorm 16 (chart s).zeta
      {w : Cyl | |w.2| ≤ B₀ + 1 + Real.sqrt (15 * Real.log s)} ≤
      ENNReal.ofReal ε
  kernel_converges : ∀ f : Cyl → ℝ, Continuous f → HasCompactSupport f →
    (∀ w : Cyl, f (quot.act w) = f w) →
    Tendsto (fun s : ℝ =>
      ∫ y, (chart s).chart.descend f y ∂(z.measureVal (T - Real.exp (-s)) : Measure M))
      atTop (𝓝 (gaussianProductIntegral f))

/-- The logarithmic-gradient Harnack bound used in `Sec09RelativeHeatDensityDerivs`: for
`v = 1 - log(K/A)`, `|∇ log v| ≤ C` in material coordinates. -/
def LogGradientHarnackBound (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (A C : ℝ) : Prop :=
  ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 0 < τ → 0 < K τ x → K τ x ≤ A →
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      Real.log (1 - Real.log (K τ y / A))) x‖ ≤ C

/-- The constant-path Harnack inequality used in `Sec09RelativeHeatDensityDerivs`, for
`f = -log K - (3/2) log(4πτ)`. -/
def ConstantPathHarnackBound (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (C : ℝ) : Prop :=
  ∀ (τ u : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 0 < u → u ≤ τ →
    -Real.log (K u x) - (3 / 2) * Real.log (4 * Real.pi * u) ≥
      Real.sqrt (τ / u) *
        (-Real.log (K τ x) - (3 / 2) * Real.log (4 * Real.pi * τ)) - C

/-- The mixed derivative `∂_τ^a D_x^b K`, as the norm of an iterated Fréchet derivative. -/
noncomputable def mixedHeatJet (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (a b : ℕ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖iteratedFDeriv ℝ a
    (fun τ' : ℝ => iteratedFDeriv ℝ b (fun x' : EuclideanSpace ℝ (Fin 3) =>
      K τ' x') x) τ‖


/-- A family of metrics on the model cylinder solving the Ricci-flow equation. -/
def IsRicciFlowFamily (g : ℝ → SmoothRiemannianMetric CylModel Cyl) : Prop :=
  ∀ (t : ℝ) (p : Cyl) (v w : TangentSpace CylModel p),
    HasDerivAt (fun s : ℝ => (g s).inner p v w) t
      (-2 * ricciTensor (I := CylModel) (M := Cyl) (g t) p v w)

/-- A smooth positive conjugate heat density on Euclidean material coordinates, satisfying the
flat backward heat equation (kept as the flat specialization of `IsLocalConjugateHeatDensityOn`). -/
def IsEuclideanConjugateHeatDensity (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
    deriv (fun τ' : ℝ => K τ' x) τ =
      ∑ j : Fin 3,
        iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => K τ y) x
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]

/-- Uniform ellipticity and mixed spacetime derivative bounds up to order `k` for a variable
material-coordinate metric `g(τ)` on the buffered spacetime box `(τ_min, τ_max) × U`
(`paper/generic-type-i.tex`, lines 7797--7805). -/
def MaterialBoxMetricBounds
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)))
    (τ_min τ_max : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) (lam_g M_g : ℝ) : Prop :=
  (∀ i j : Fin 3,
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (g p.1).inner p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Set.Ioo τ_min τ_max ×ˢ U)) ∧
  (∀ τ ∈ Set.Ioo τ_min τ_max, ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin 3),
    lam_g * ‖v‖ ^ 2 ≤ (g τ).inner x v v ∧ (g τ).inner x v v ≤ M_g * ‖v‖ ^ 2) ∧
  (∀ (p q : ℕ), p + q ≤ k → ∀ i j : Fin 3, ∀ τ ∈ Set.Ioo τ_min τ_max, ∀ x ∈ U,
    ‖iteratedFDeriv ℝ p (fun τ' : ℝ =>
      iteratedFDeriv ℝ q (fun y : EuclideanSpace ℝ (Fin 3) =>
        (g τ').inner y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x) τ‖ ≤ M_g)

/-- Local variable-metric conjugate heat equation `∂_τ K = Δ_{g(τ)} K - R_{g(τ)} K` on the
buffered spacetime coordinate box `(τ_min, τ_max) × U`, with local smoothness `ContDiffOn ℝ ∞` on
that box (`paper/generic-type-i.tex`, lines 7797--7805). -/
def IsLocalConjugateHeatDensityOn
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)))
    (τ_min τ_max : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => K p.1 p.2)
    (Set.Ioo τ_min τ_max ×ˢ U) ∧
  ∀ τ ∈ Set.Ioo τ_min τ_max, ∀ x ∈ U,
    deriv (fun τ' : ℝ => K τ' x) τ =
      laplacian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (metricCov (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g τ)) (g τ) (K τ) x -
      metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (g τ) x * K τ x

/-- Local logarithmic-gradient Harnack bound `|∇_{g(τ)} log(1 - log(K/A))| ≤ Cg` on the buffered
box `(τ_min, τ_max) × U`. -/
def LogGradientHarnackBoundOn (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (A Cg τ_min τ_max : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ τ ∈ Set.Ioo τ_min τ_max, ∀ x ∈ U, 0 < K τ x → K τ x ≤ A →
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      Real.log (1 - Real.log (K τ y / A))) x‖ ≤ Cg

/-- Local constant-path Harnack inequality on the buffered box `(τ_min, τ_max) × U`. -/
def ConstantPathHarnackBoundOn (K : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ch τ_min τ_max : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ τ ∈ Set.Ioo τ_min τ_max, ∀ u ∈ Set.Ioo τ_min τ_max, u ≤ τ → ∀ x ∈ U,
    -Real.log (K u x) - (3 / 2) * Real.log (4 * Real.pi * u) ≥
      Real.sqrt (τ / u) *
        (-Real.log (K τ x) - (3 / 2) * Real.log (4 * Real.pi * τ)) - Ch

/-- Non-vacuity witness for the compact-box hypotheses of
`Sec09RelativeHeatDensityDerivsStatement`: the closed unit ball is compact, lies in the open
ball of radius two, is nonempty, and has a unit buffer inside the open ball. -/
theorem relativeHeatBoxExample :
    ∃ (K U : Set (EuclideanSpace ℝ (Fin 3))) (r : ℝ),
      0 < r ∧ IsCompact K ∧ IsOpen U ∧ K.Nonempty ∧ K ⊆ U ∧
        (∀ x, x ∈ K → Metric.ball x r ⊆ U) := by
  refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2, 1, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  · exact Metric.isOpen_ball
  · exact ⟨0, by simp⟩
  · exact Metric.closedBall_subset_ball (by norm_num)
  · intro x hx y hy
    rw [Metric.mem_ball] at hy ⊢
    have hx0 : dist x 0 ≤ 1 := hx
    have hyx : dist y x < 1 := hy
    have htri := dist_triangle y x 0
    nlinarith [htri, hx0, hyx]

end GenericTypeI
