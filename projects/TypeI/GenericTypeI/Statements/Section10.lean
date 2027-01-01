module

public import GenericTypeI.Defs.TerminalKernels
public import GenericTypeI.Statements.Section05Rest
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import DGExt.Geometry.Flow.RicciFlow.Entropy.Nash.Defs

/-!
# Statement layer for Section 10 (cylindrical charts on the fast branch)

This file states, as `def ...Statement : Prop` (not as assumptions and not proved), the six
results of Section 10 of `paper/generic-type-i.tex`, lines 9064--10793:

* `LemFastPotentialFamilyStatement` (`lem:fast-potential-family`, line 9070);
* `PropMaterialWindowStatement` (`prop:material-window`, line 9169);
* `PropCoherentGrowingChartsStatement` (`prop:coherent-growing-charts`, line 9514);
* `ThmSurvivorFastChartsStatement` (`thm:survivor-fast-charts`, line 9826);
* `PropRegularPoleDissipationStatement` (`prop:regular-pole-dissipation`, line 10311);
* `Sec10ReflectedDissipationSameTimeStatement` (unnumbered, line 10605).

The model is the round cylinder `dx^2 + g_S` with `g_S = 2 g_{S^2(1)}`, which is DG's
`roundThreeCylinderShrinkerMetric` at time zero.  A chart is a total local diffeomorphism
from the product cylinder; all estimates are imposed on compact axial tubes, so extending a
chart from a tube to the total cylinder is immaterial for the displayed bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.Manifold

namespace GenericTypeI

universe u

/-- The product cylinder `S^2 x R`. -/
abbrev Sec10Cyl := SpatialNeckCylinder

/-- The model with corners of the product cylinder. -/
abbrev Sec10CylModel := SpatialNeckCylinderModel

/-- The Hilbert model space of `Sec10CylModel`. -/
abbrev CylH := ModelProd SphereModelSpace ℝ

/-- The Euclidean model of a three-manifold. -/
abbrev M3 := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean model with corners. -/
abbrev I3 := 𝓘(ℝ, M3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec10LocalInst1 : MeasurableSpace M := borel M
local instance sec10LocalInst2 : BorelSpace M := ⟨rfl⟩

/-- The normalized round cylinder metric `dx^2 + 2 g_{S^2(1)}` of the manuscript. -/
noncomputable def cylinderModelMetric : SmoothRiemannianMetric Sec10CylModel Sec10Cyl :=
  DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric

/-- The three cylinder quotients used in the manuscript: the product, the untwisted
quotient `(p,x) ~ (-p,x)`, and the reflected quotient `(p,x) ~ (-p,-x)`. -/
inductive Sec10CylinderQuotient where
  | product
  | untwisted
  | reflected
  deriving DecidableEq, Repr

/-- Map the Section 10 cylinder quotient tag to the canonical `CylinderKind` of Section 5. -/
def Sec10CylinderQuotient.toCylinderKind : Sec10CylinderQuotient → CylinderKind
  | .product => CylinderKind.cover
  | .untwisted => CylinderKind.antipodal
  | .reflected => CylinderKind.diagonal

/-- The involution of the product cylinder defining each quotient. -/
def Sec10CylinderQuotient.act : Sec10CylinderQuotient → Sec10Cyl → Sec10Cyl
  | .product, p => p
  | .untwisted, p => (-p.1, p.2)
  | .reflected, p => (-p.1, -p.2)

@[simp] theorem Sec10CylinderQuotient.act_involutive (q : Sec10CylinderQuotient) :
    Function.Involutive q.act := by
  cases q <;> intro p <;> simp [Sec10CylinderQuotient.act]

/-- A cylindrical chart: a total local diffeomorphism from the product cylinder to `M`,
equivariant for the chosen quotient action.  Only the restriction to an axial tube is used. -/
structure Sec10CylChart (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M]
    [IsManifold I3 ∞ M] where
  quotient : Sec10CylinderQuotient
  toFun : Sec10Cyl → M
  smooth : ContMDiff Sec10CylModel I3 ∞ toFun
  localDiff : IsLocalDiffeomorph Sec10CylModel I3 ∞ toFun
  equivariant : ∀ z : Sec10Cyl, toFun (quotient.act z) = toFun z

/-- A chart family is smoothly varying in the logarithmic time `s`. -/
def SmoothChartFamily (C : ℝ → Sec10CylChart M) : Prop :=
  ∀ z : Sec10Cyl, ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (fun s : ℝ => (C s).toFun z)

/-- Joint spacetime smoothness of a chart family on a spacetime set `U ⊆ ℝ × Sec10Cyl`
(`paper/generic-type-i.tex:9517, 13181`).  Used for the local neighborhood of the growing
tube supplied by `prop:coherent-growing-charts`, without assuming global joint smoothness
on all of `ℝ × Sec10Cyl`. -/
def SmoothChartFamilyOn (C : ℝ → Sec10CylChart M) (U : Set (ℝ × Sec10Cyl)) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) I3 ∞ (fun p : ℝ × Sec10Cyl => (C p.1).toFun p.2) U

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- Evaluating a smooth chart family at a fixed cylinder point gives a smooth curve in time. -/
theorem SmoothChartFamily.slice {C : ℝ → Sec10CylChart M} (hC : SmoothChartFamily C)
    (z : Sec10Cyl) :
    ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (fun s : ℝ => (C s).toFun z) :=
  hC z

/-- The closed axial tube `|x| <= R`. -/
def tube (R : ℝ) : Set Sec10Cyl := {z | |z.2| ≤ R}

/-- `C` induces an embedding on the `C.quotient`-quotient of the closed tube `tube R`:
on `tube R`, two points have the same image iff they lie in the same `C.quotient.act`-orbit.
Combined with `C.equivariant`, `C.smooth`, and `C.localDiff`, this rules out retagging a
`.untwisted` or `.reflected` chart as `.product` (`paper/generic-type-i.tex:9833`). -/
def Sec10QuotientTubeEmbedding (C : Sec10CylChart M) (R : ℝ) : Prop :=
  ∀ p ∈ tube R, ∀ q ∈ tube R,
    C.toFun p = C.toFun q ↔ p = q ∨ p = C.quotient.act q

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
theorem sec10QuotientTubeEmbedding_mono {C : Sec10CylChart M} {R R' : ℝ} (h : R' ≤ R)
    (hEmb : Sec10QuotientTubeEmbedding C R) : Sec10QuotientTubeEmbedding C R' := by
  intro p hp q hq
  have hsub : tube R' ⊆ tube R := fun z hz => le_trans hz h
  exact hEmb p (hsub hp) q (hsub hq)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
theorem sec10QuotientTubeEmbedding_unique_quotient {C₁ C₂ : Sec10CylChart M} {R : ℝ}
    (hR : 0 < R) (hfun : C₁.toFun = C₂.toFun)
    (h₁ : Sec10QuotientTubeEmbedding C₁ R) (h₂ : Sec10QuotientTubeEmbedding C₂ R) :
    C₁.quotient = C₂.quotient := by
  let ω0vec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  have hω0_mem : ω0vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [ω0vec, Fin.sum_univ_three]
  let ω0 : SpatialNeckSphere := ⟨ω0vec, hω0_mem⟩
  have hω0_ne : -ω0 ≠ ω0 := by
    intro hneg
    have hcoord := congrArg (fun v : SpatialNeckSphere => (v : EuclideanSpace ℝ (Fin 3)) 0) hneg
    have hneg0 : (↑(-ω0) : EuclideanSpace ℝ (Fin 3)) 0 =
        -((ω0 : EuclideanSpace ℝ (Fin 3)) 0) := rfl
    have h1 : (ω0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
    linarith
  have hp0 : (ω0, (0 : ℝ)) ∈ tube R := by simp [tube, hR.le]
  have hpR : (ω0, R) ∈ tube R := by simp [tube, abs_of_pos hR]
  have hact0 : (-ω0, (0 : ℝ)) ∈ tube R := by simp [tube, hR.le]
  have hactR : (-ω0, R) ∈ tube R := by simp [tube, abs_of_pos hR]
  cases hq1 : C₁.quotient <;> cases hq2 : C₂.quotient
  · rfl
  · have heq : C₁.toFun (-ω0, 0) = C₁.toFun (ω0, 0) := by
      have hc := C₂.equivariant (ω0, 0)
      rw [hq2] at hc
      simpa [Sec10CylinderQuotient.act, hfun] using hc
    rcases (h₁ (-ω0, 0) hact0 (ω0, 0) hp0).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hq1] at h
      exact absurd (congrArg Prod.fst h) hω0_ne
  · have heq : C₁.toFun (-ω0, 0) = C₁.toFun (ω0, 0) := by
      have hc := C₂.equivariant (ω0, 0)
      rw [hq2] at hc
      simpa [Sec10CylinderQuotient.act, hfun] using hc
    rcases (h₁ (-ω0, 0) hact0 (ω0, 0) hp0).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hq1] at h
      exact absurd (congrArg Prod.fst h) hω0_ne
  · have heq : C₂.toFun (-ω0, 0) = C₂.toFun (ω0, 0) := by
      have hc := C₁.equivariant (ω0, 0)
      rw [hq1] at hc
      simpa [Sec10CylinderQuotient.act, hfun] using hc
    rcases (h₂ (-ω0, 0) hact0 (ω0, 0) hp0).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hq2] at h
      exact absurd (congrArg Prod.fst h) hω0_ne
  · rfl
  · have heq : C₂.toFun (-ω0, R) = C₂.toFun (ω0, R) := by
      have hc := C₁.equivariant (ω0, R)
      rw [hq1] at hc
      simpa [Sec10CylinderQuotient.act, hfun] using hc
    rcases (h₂ (-ω0, R) hactR (ω0, R) hpR).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hq2] at h
      have hsnd := congrArg Prod.snd h
      simp [Sec10CylinderQuotient.act] at hsnd
      linarith
  · have heq : C₂.toFun (-ω0, 0) = C₂.toFun (ω0, 0) := by
      have hc := C₁.equivariant (ω0, 0)
      rw [hq1] at hc
      simpa [Sec10CylinderQuotient.act, hfun] using hc
    rcases (h₂ (-ω0, 0) hact0 (ω0, 0) hp0).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hq2] at h
      exact absurd (congrArg Prod.fst h) hω0_ne
  · have heq : C₁.toFun (-ω0, R) = C₁.toFun (ω0, R) := by
      have hc := C₂.equivariant (ω0, R)
      rw [hq2] at hc
      simpa [Sec10CylinderQuotient.act, hfun] using hc
    rcases (h₁ (-ω0, R) hactR (ω0, R) hpR).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hq1] at h
      have hsnd := congrArg Prod.snd h
      simp [Sec10CylinderQuotient.act] at hsnd
      linarith
  · rfl

/-- The model potential `fbar(y) = y^2/4 + log(2/d)` of the cylindrical model, where
`d = 1` on the product and `d = 2` on the two degree-two quotients
(`paper/generic-type-i.tex:1082--1091` and `:9070`).  Thus the added constant is `log 2` on
`.product` and `0` on `.untwisted` and `.reflected`. -/
def modelPotential (q : Sec10CylinderQuotient) (z : Sec10Cyl) : ℝ :=
  z.2 ^ 2 / 4 + if q = .product then Real.log 2 else 0

/-- On the product quotient the model potential is `x^2/4 + log 2`. -/
@[simp] theorem modelPotential_product (z : Sec10Cyl) :
    modelPotential .product z = z.2 ^ 2 / 4 + Real.log 2 := by
  simp [modelPotential]

/-- On the untwisted quotient the model potential is `x^2/4`. -/
@[simp] theorem modelPotential_untwisted (z : Sec10Cyl) :
    modelPotential .untwisted z = z.2 ^ 2 / 4 := by
  simp [modelPotential]

/-- On the reflected quotient the model potential is `x^2/4`. -/
@[simp] theorem modelPotential_reflected (z : Sec10Cyl) :
    modelPotential .reflected z = z.2 ^ 2 / 4 := by
  simp [modelPotential]

/-- The pullback of a metric on `M` by a cylindrical chart. -/
noncomputable def chartMetric (C : Sec10CylChart M) (g : SmoothRiemannianMetric I3 M) :
    SmoothRiemannianMetric Sec10CylModel Sec10Cyl :=
  localPullMetric g C.toFun C.localDiff

/-- The rescaled pullback metric `Q = e^s F_s^* g(T-e^{-s})`. -/
noncomputable def scaledChartMetric (C : Sec10CylChart M)
    (g : SmoothRiemannianMetric I3 M) (s : ℝ) :
    SmoothRiemannianMetric Sec10CylModel Sec10Cyl :=
  scaleMetric (Real.exp s) (Real.exp_pos s) (chartMetric C g)

/-- A `C^k` metric error on a tube, measured against the round model.  The supremum is
taken in `ℝ≥0∞`, so an unbounded error is `∞` rather than an arbitrary real number. -/
noncomputable def metricCkError (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (k : ℕ)
    (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ a ∈ Finset.range (k + 1),
    ⨆ x ∈ K, ENNReal.ofReal
      (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := Sec10CylModel)
        (M := Sec10Cyl) a Q cylinderModelMetric cylinderModelMetric x)

/-- The squared norm of the Ricci tensor in a metric. -/
noncomputable def ricciNormSqAt (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (x : Sec10Cyl) : ℝ :=
  Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) Q x 2
    (metricRicci (I := Sec10CylModel) (M := Sec10Cyl) Q x)

/-- The norm of `∇Ric`. -/
noncomputable def ricciGradNorm (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (x : Sec10Cyl) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) Q x 3
    (metricNablaRic (I := Sec10CylModel) (M := Sec10Cyl) Q x))

/-- The norm of `∇^2 Ric`. -/
noncomputable def ricciHessNorm (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (x : Sec10Cyl) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) Q x 4
    (metricNabla2Ric (I := Sec10CylModel) (M := Sec10Cyl) Q x))

/-- The maximum sectional curvature at a point of a three-manifold. -/
noncomputable def maxSectionalAt (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (x : Sec10Cyl) : ℝ :=
  sSup {r : ℝ | ∃ v w : TangentSpace Sec10CylModel x,
    LinearIndependent ℝ ![v, w] ∧ r = sectionalCurvature Q x v w}

/-- The curvature quantity appearing in the fast-curvature estimates. -/
noncomputable def curvatureErrorAt (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (x : Sec10Cyl) : ℝ :=
  |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| +
    |2 * maxSectionalAt Q x - 1| + ricciGradNorm Q x + ricciHessNorm Q x

/-- The curvature quantity of the compact-slab estimate (without the sectional term). -/
noncomputable def slabCurvatureErrorAt (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (x : Sec10Cyl) : ℝ :=
  |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| +
    ricciGradNorm Q x + ricciHessNorm Q x

/-- A `C^k` bound for the *difference* `E_v^* f_z - fbar` of the terminal potential from
the model potential, measured through a bundled zero-form.  The form is the difference,
not the potential itself; this is the quantity estimated in `lem:fast-potential-family`. -/
noncomputable def scalarCkError (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 0)
    (k : ℕ) (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ j ∈ Finset.range (k + 1),
    ⨆ x ∈ K, ENNReal.ofReal (Real.sqrt
      (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) Q x (0 + j)
        (iteratedCovariantDerivative (leviCivitaConnection Q)
          (fun _ hu => leviCivitaConnection_contMDiffCovariantDerivativeLocally Q hu)
          0 form j x)))

/-- A one-form representing a velocity field.  The field is kept as data so that its
`C^k` norm is the norm of an actual smooth section. -/
structure VelocityForm (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (V : (z : Sec10Cyl) → TangentSpace Sec10CylModel z) where
  form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
    (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1
  form_eq : ∀ (z : Sec10Cyl) (w : TangentSpace Sec10CylModel z),
    form z (fun _ => w) = Q.inner z (V z) w

/-- A `C^k` bound for a velocity field, measured through a representing one-form. -/
noncomputable def velocityCkError (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1)
    (k : ℕ) (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ j ∈ Finset.range (k + 1),
    ⨆ x ∈ K, ENNReal.ofReal (Real.sqrt
      (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl) Q x (1 + j)
        (iteratedCovariantDerivative (leviCivitaConnection Q)
          (fun _ hu => leviCivitaConnection_contMDiffCovariantDerivativeLocally Q hu)
          1 form j x)))

/-- The spacetime map of a family of charts. -/
def spacetimeMap (F : ℝ → Sec10Cyl → M) :
    ℝ × Sec10Cyl → ℝ × M := fun q => (q.1, F q.1 q.2)

/-- The model velocity `-(x/2) ∂_x` to which the material velocity tends. -/
def modelVelocity (z : Sec10Cyl) : TangentSpace Sec10CylModel z := (0, -z.2 / 2)

/-- `V` is the material velocity of the family `F`: its pushforward is `∂_s F`, i.e.
`V = (dF)^{-1} ∂_s F` (no sign change). -/
def IsMaterialVelocity (F : ℝ → Sec10Cyl → M)
    (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z) : Prop :=
  ∀ (s : ℝ) (z : Sec10Cyl),
    mfderiv (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓘(ℝ, ℝ).prod I3)
      (spacetimeMap F) (s, z) (0, V s z) =
        (0, (mfderiv (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓘(ℝ, ℝ).prod I3)
          (spacetimeMap F) (s, z) (1, 0)).2)

/-- The rescaled flow metric `e^s g(T-e^{-s})` on `M`. -/
noncomputable def rescaledFlowMetric {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (s : ℝ) : SmoothRiemannianMetric I3 M :=
  scaleMetric (Real.exp s) (Real.exp_pos s) (S.base.metric (T - Real.exp (-s)))

/-- The terminal potential is transported by the negative gradient of the terminal
potential, `∂_v E_v = -(∇ f_z) o E_v`. -/
def IsGradientVelocity (S : SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)) (z : TerminalKernel (S := S) (K := K))
    (F : ℝ → Sec10Cyl → M) (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z) : Prop :=
  ∀ (v : ℝ) (y : Sec10Cyl),
    mfderiv Sec10CylModel I3 (F v) y (V v y) =
      - gradientFun (I := I3) (rescaledFlowMetric (S := S) v)
          (terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-v))) (F v y)

/-- `p` is an `H_3`-center of the probability `ν` at backward scale `τ`. -/
def Sec10IsH3CenterFor (g : SmoothRiemannianMetric I3 M) (ν : ProbabilityMeasure M)
    (τ : ℝ) (p : M) : Prop :=
  letI : MetricSpace M := inducedMetricSpace g
  variance (diracProba p) ν ≤ ENNReal.ofReal (H3Const * τ)

/-- `p` is an `H_3`-center at time `s` for the terminal kernel `z`. -/
def Sec10IsH3CenterAt {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K))
    (s : ℝ) (p : M) : Prop :=
  Sec10IsH3CenterFor (S.base.metric s) (z.measureVal s) (T - s) p

/-- The central section of a chart is a bounded rescaled distance from every `H_3`-center. -/
def CentralSectionBounded {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K))
    (C : ℝ → Sec10CylChart M) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ p : M,
    Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
      ∃ y : Sec10Cyl, y.2 = 0 ∧
        riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p ((C s).toFun y) ≤
          ENNReal.ofReal B

/-- `z` has a cylindrical tangent: a chart family whose rescaled pullbacks converge to the
round cylinder in `C^k` on every fixed tube, with central sections staying a bounded
distance from the `H_3`-centers. -/
def Sec10HasCylindricalTangent {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K)) : Prop :=
  ∃ C : ℝ → Sec10CylChart M,
    (∀ (k : ℕ) (R : ℝ), 0 < R →
      Tendsto (fun s => metricCkError
        (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k (tube R))
        atTop (𝓝 0)) ∧
      CentralSectionBounded (S := S) (K := K) z C

/-- `D_z(s) = Θ_z - W_z(e^{-s})` decays faster than every inverse power of `s`. -/
def Sec10RapidEntropyDecay {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K)) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
    0 < s ∧ |entropyDeficit (S := S) (K := K) z s| ≤ C * s ^ (-(N : ℝ))

/-- A fast cylindrical endpoint: cylindrical tangent and rapid entropy decay. -/
def IsFastEndpoint {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K)) : Prop :=
  Sec10HasCylindricalTangent (S := S) (K := K) z ∧
    Sec10RapidEntropyDecay (S := S) (K := K) z

/-- The norm of the Riemann tensor `|Rm|`. -/
noncomputable def rmNormAt (g : SmoothRiemannianMetric I3 M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) g x 4
    (metricRm04At (I := I3) (M := M) g x))

/-- The heat-kernel densities of the poles `(p_i,t_i)` converge on every fixed past
spacetime slab to the density of `z`. -/
def PoleKernelLimit {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K))
    (p : ℕ → M) (t : ℕ → ℝ) : Prop :=
  ∀ s ∈ Set.Ico 0 T,
    SmoothConvergesOn (I' := 𝓘(ℝ, ℝ).prod I3) (N := ℝ × M)
      (Set.Ico 0 T ×ˢ (Set.univ : Set M))
      (fun i q => K (p i) (t i) q.2 q.1)
      (fun q => terminalKernelDensity (S := S) (K := K) z q.1 q.2)

/-- **Fixed-slice weak convergence of the approximating kernels.**

For every earlier regular slice `s ∈ [0, baseT)` and every bounded continuous test `u`, the
conjugate heat kernels of the approximating flows `flow i` with their own kernels `K i`,
based at the same poles `(pole i, time i)`, converge weakly to the terminal kernel
`terminal` of the base flow (`paper/generic-type-i.tex`, line 10320).  The measure is the
totalized `conjHeatKernelMeasure`; eventually `s < time i`, so on each fixed slice this is
the genuine heat-kernel density. -/
def ApproximatingKernelLimit
    {baseT : ℝ} {baseTpos : 0 < baseT}
    (baseFlow : SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closedOpen 0 baseT baseTpos))
    (baseK : M → ℝ → M → ℝ → ℝ)
    (terminal : TerminalKernel (S := baseFlow) (K := baseK))
    (T : ℕ → ℝ) (Tpos : ∀ i, 0 < T i)
    (flow : ∀ i, SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closedOpen 0 (T i) (Tpos i)))
    (K : ℕ → M → ℝ → M → ℝ → ℝ)
    (pole : ℕ → M) (time : ℕ → ℝ) : Prop :=
  ∀ s ∈ Set.Ico 0 baseT, ∀ u : BoundedContinuousFunction M ℝ,
    Tendsto (fun i => ∫ x, u x ∂conjHeatKernelMeasure (S := flow i) (K := K i)
        (pole i) (time i) s) atTop
      (𝓝 (∫ x, u x ∂(terminal.measureVal s : Measure M)))

/-- Lemma `lem:fast-potential-family` (manuscript lines 9070--9137). -/
def LemFastPotentialFamilyStatement (S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)) (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    ∃ (C : ℝ → Sec10CylChart M) (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
      (Ff : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
        (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 0),
      IsMaterialVelocity (fun v => (C v).toFun) V ∧
      IsGradientVelocity (S := S) (K := K) z (fun v => (C v).toFun) V ∧
      (∀ v y, Ff v y (fun i => Fin.elim0 i) =
        terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-v))
          ((C v).toFun y) - modelPotential (C v).quotient y) ∧
      ∀ (A P : ℝ) (k : ℕ), 0 < A → 0 < P →
        ∃ (v0 Cb : ℝ), 0 ≤ Cb ∧ ∀ v ≥ v0,
          metricCkError
            (scaledChartMetric (C v) (S.base.metric (T - Real.exp (-v))) v) k
            (tube (Real.sqrt (A * Real.log v) + 2)) ≤ ENNReal.ofReal (Cb * v ^ (-P)) ∧
          scalarCkError
            (scaledChartMetric (C v) (S.base.metric (T - Real.exp (-v))) v)
            (Ff v) k (tube (Real.sqrt (A * Real.log v) + 2)) ≤
              ENNReal.ofReal (Cb * v ^ (-P))

/-- Proposition `prop:material-window` (manuscript lines 9169--9215).  The radius `R_d` is
chosen once, independently of `m,N,k`, and the retained central mass is greater than
`3/4`, as in the proposition's proof. -/
def PropMaterialWindowStatement (S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)) (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    ∃ Rd : ℝ, 0 < Rd ∧ ∀ (m N : ℝ) (k : ℕ) (d : ℝ),
      0 < m → 0 < N → 2 ≤ k → 0 < d →
      ∃ (S0 Cb : ℝ), 0 ≤ Cb ∧ ∀ Sf ≥ S0,
        ∃ (C : ℝ → Sec10CylChart M) (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z),
          SmoothChartFamily C ∧ IsMaterialVelocity (fun v => (C v).toFun) V ∧
          (∀ s ∈ Set.Icc (Sf - d) Sf,
            metricCkError
              (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
              (tube (Sf ^ m)) ≤ ENNReal.ofReal (Cb * Sf ^ (-N))) ∧
          (∀ s ∈ Set.Icc (Sf - d) Sf,
            (z.measureVal (T - Real.exp (-s)) : Measure M)
              {p : M | ∃ y : Sec10Cyl, |y.2| ≤ Rd ∧ (C s).toFun y = p} >
                ENNReal.ofReal (3 / 4)) ∧
          (∀ s ∈ Set.Icc (Sf - d) Sf, ∀ p : M,
            Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
              ∃ y : Sec10Cyl, |y.2| ≤ Rd ∧
                riemannianEDistOf (I := I3)
                  (rescaledFlowMetric (S := S) s) p ((C s).toFun y) ≤ ENNReal.ofReal Cb)

/-- Proposition `prop:coherent-growing-charts` (manuscript lines 9514--9545), in the
manuscript's per-parameter quantifier order: the chart family is chosen after `m, N, k`
are fixed.  The single simultaneous family required by `thm:survivor-fast-charts` is
*not* a consequence of this proposition; it is supplied by the Step 3 gluing input
`Sec10Step3SimultaneousGluing` in `Section10/FastChartsClose.lean`. -/
def PropCoherentGrowingChartsStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ (q : Sec10CylinderQuotient) (C : ℝ → Sec10CylChart M)
        (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
        (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
          (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1),
        Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
          q.toCylinderKind ∧
        (∀ s : ℝ, (C s).quotient = q) ∧
        SmoothChartFamily C ∧ IsMaterialVelocity (fun v => (C v).toFun) V ∧
        (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
          Vf s y (fun _ => w) =
            (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
              (V s y - modelVelocity y) w) ∧
        ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧
          (∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
            {p : ℝ × Sec10Cyl | s0 ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ m)} ⊆ U ∧
            SmoothChartFamilyOn C U) ∧
          ∀ s ≥ s0,
            Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
            metricCkError
              (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
              (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
            velocityCkError
              (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
              (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
            (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
              ∃ y : Sec10Cyl, y.2 = 0 ∧
                riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
                  ((C s).toFun y) ≤ ENNReal.ofReal Cb)

/-- The chart conclusion of `thm:survivor-fast-charts`.  The quotient kind `q` is pinned
once and for all, matching the unique tangent kind of the terminal kernel
(`paper/generic-type-i.tex:9826--9851`); the chart family is not allowed to change quotient
type with the logarithmic time `s`, every late chart induces a `q`-quotient embedding on
`tube (s^m)`, and `(s, z) ↦ (C s).toFun z` is jointly smooth on an open neighborhood of
the certified late tube (`paper/generic-type-i.tex:9517--9519`). -/
def SurvivorFastChartConclusion (S : SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)) (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  ∃ (q : Sec10CylinderQuotient) (C : ℝ → Sec10CylChart M)
    (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
    (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1),
    Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
      q.toCylinderKind ∧
    (∀ s : ℝ, (C s).quotient = q) ∧
    SmoothChartFamily C ∧ IsMaterialVelocity (fun v => (C v).toFun) V ∧
    (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
      Vf s y (fun _ => w) =
        (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
          (V s y - modelVelocity y) w) ∧
    ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧
        (∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
          {p : ℝ × Sec10Cyl | s0 ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ m)} ⊆ U ∧
          SmoothChartFamilyOn C U) ∧
        (∀ s ≥ s0,
          Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
          metricCkError
            (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
            (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
          velocityCkError
            (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
            (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N))) ∧
        (∀ s ≥ s0, ∀ p : M,
          Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
            ∃ y : Sec10Cyl, y.2 = 0 ∧
              riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
                ((C s).toFun y) ≤ ENNReal.ofReal Cb)

/-- Theorem `thm:survivor-fast-charts` (manuscript lines 9826--9851). -/
def ThmSurvivorFastChartsStatement (S : SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)) (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    (∀ (p : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico 0 T) →
      Tendsto t atTop (𝓝 T) →
      Tendsto (fun i => (T - t i) * rmNormAt (S.base.metric (t i)) (p i)) atTop atTop →
      ∀ z : TerminalKernel (S := S) (K := K), HasSmoothDensity (S := S) (K := K) z →
        PoleKernelLimit (S := S) (K := K) z p t →
          SurvivorFastChartConclusion (S := S) (K := K) z) ∧
      (∀ z : TerminalKernel (S := S) (K := K), HasSmoothDensity (S := S) (K := K) z →
        IsFastEndpoint (S := S) (K := K) z →
          SurvivorFastChartConclusion (S := S) (K := K) z)

/-- The reference reflected density `m_v` of `prop:regular-pole-dissipation`, the equal
mixture of the two Gaussians `N(±d, 2v)` on the line. -/
noncomputable def reflectedMixtureDensity (d v x : ℝ) : ℝ :=
  (1 / 2) * ((Real.sqrt (4 * Real.pi * v))⁻¹ * Real.exp (-((x - d) ^ 2) / (4 * v)) +
    (Real.sqrt (4 * Real.pi * v))⁻¹ * Real.exp (-((x + d) ^ 2) / (4 * v)))

/-- The Gaussian density `N(0,2v)` on the line. -/
noncomputable def gaussianDensity (v x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (4 * v))

/-- The relative entropy `J_d(v)` of the reflected endpoint in `prop:regular-pole-dissipation`. -/
noncomputable def reflectedJ (d v : ℝ) : ℝ :=
  (1 / 2) * (∫ x, gaussianDensity v (x - d) *
      Real.log (gaussianDensity v (x - d) / reflectedMixtureDensity d v x) +
    ∫ x, gaussianDensity v (x + d) *
      Real.log (gaussianDensity v (x + d) / reflectedMixtureDensity d v x))

/-- The model dissipation density
`d^4/(8v^2) ∫ m_v(x) / cosh^4(d x/(2v)) dx` of `prop:regular-pole-dissipation`. -/
noncomputable def reflectedDissipationDensity (d v : ℝ) : ℝ :=
  d ^ 4 / (8 * v ^ 2) *
    ∫ x, reflectedMixtureDensity d v x / Real.cosh (d * x / (2 * v)) ^ 4

/-- **Pointed smooth Bryant convergence of the rescaled approximating flows.**

This is the convergence asserted in `prop:regular-pole-dissipation`
(`paper/generic-type-i.tex`, lines 10320--10328): there are a Bryant steady soliton
`(h,f)`, a fixed basepoint `p` of the model, and partial diffeomorphisms `φ i` whose
sources exhaust the model and which send `p` to the *same* pole `pole i`, such that
`Q i • g_i(time i + σ / Q i)` converges to the Bryant flow on every compact set
`K × [-A, 0]`, in every `C^k` and to every tolerance.  Here `g_i` is the maximal Ricci
flow of `g0 i`, so the approximating flows are the actual flows of the statement and the
scales and poles are the ones used by the entropies `N i` and `W i`. -/
def PointedBryantBlowUp
    (g0 : ℕ → SmoothRiemannianMetric I3 M) (pole : ℕ → M)
    (time Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) : Prop :=
  ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hB : IsBryantSoliton h f) (p : BryantSpace)
    (φ : ℕ → PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞),
    (∀ i, 0 ≤ time i ∧ ENNReal.ofReal (time i) < maximalTime (g0 i)) ∧
    Tendsto Q atTop atTop ∧
    ExhaustsByOpen (fun i => (φ i).source) ∧
    (∀ i, p ∈ (φ i).source ∧ φ i p = pole i) ∧
    ∀ (K : Set BryantSpace), IsCompact K → ∀ A : ℝ, 0 < A →
      ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        (∀ t ∈ Icc (time i - A / Q i) (time i),
          0 ≤ t ∧ ENNReal.ofReal t < maximalTime (g0 i)) ∧
        K ⊆ (φ i).source ∧
        Nonempty (MetricComparisonOn
          (fun s => steadyFlow h f hB.1 s)
          (fun s => scaleMetric (Q i) (hQ i)
            (maximalFlowMetric (g0 i) (time i + s / Q i)))
          (φ i) K (Icc (-A) 0) k η)

/-- Proposition `prop:regular-pole-dissipation` (manuscript lines 10311--10377).

The pointed entropies are tied to the actual `pointedNashEntropy` and `pointedWEntropy`
of the flow and pole.  The tangent type is a quotient of the cylinder, and the dissipation
density is defined from `W_i` by the logarithmic time derivative, not left arbitrary. -/
structure RegularPoleDissipationData (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [ConnectedSpace M] [T3Space M]
    (K : M → ℝ → M → ℝ → ℝ) where
  /-- The first singular time of the base flow. -/
  baseT : ℝ
  baseTpos : 0 < baseT
  /-- The base Ricci flow. -/
  baseFlow : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 baseT baseTpos)
  /-- `baseT` is exactly the first singular time of the base flow. -/
  baseT_eq_maximalTime : maximalTime (baseFlow.base.metric 0) = ENNReal.ofReal baseT
  /-- On `[0, baseT)` the base flow is the maximal flow of its initial metric. -/
  baseFlow_eq_maximal : ∀ t : ℝ, 0 ≤ t → t < baseT →
    baseFlow.base.metric t = maximalFlowMetric (baseFlow.base.metric 0) t
  /-- The heat kernel of the base flow. -/
  baseK : M → ℝ → M → ℝ → ℝ
  baseK_closed : IsClosedRicciFlowHeatKernel (S := baseFlow) (K := baseK)
  /-- The initial metrics of the approximating flows. -/
  g0 : ℕ → SmoothRiemannianMetric I3 M
  /-- The maximal existence time `T_i ∈ (0, ∞]` of the `i`-th flow. -/
  Tmax : ℕ → ℝ≥0∞
  Tmax_pos : ∀ i, 0 < Tmax i
  /-- `Tmax i` is the maximal existence time of `g0 i`. -/
  Tmax_eq : ∀ i, Tmax i = maximalTime (g0 i)
  /-- A finite right endpoint of the interval on which the `i`-th heat kernel is used.
  The actual flow lives on the maximal interval `[0, Tmax i)`, which this endpoint
  truncates. -/
  T : ℕ → ℝ
  Tpos : ∀ i, 0 < T i
  T_le_Tmax : ∀ i, ENNReal.ofReal (T i) ≤ Tmax i
  /-- The `i`-th approximating Ricci flow, restricted to `[0, T i)`. -/
  flow : ∀ i, SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 (T i) (Tpos i))
  flowSolution : ∀ i, IsSolutionOn (I := I3) (flow i)
  flow_zero : ∀ i, (flow i).base.metric 0 = g0 i
  flow_eq_maximal : ∀ i t, 0 ≤ t → t < T i →
    (flow i).base.metric t = maximalFlowMetric (g0 i) t
  /-- Each approximating flow's own heat kernel. -/
  K : ℕ → M → ℝ → M → ℝ → ℝ
  K_closed : ∀ i, IsClosedRicciFlowHeatKernel (S := flow i) (K := K i)
  /-- The regular poles of the approximating flows. -/
  pole : ℕ → M
  time : ℕ → ℝ
  htime : ∀ i, time i ∈ Set.Ico 0 (T i)
  time_tendsto : Tendsto time atTop (𝓝 baseT)
  initial_convergence :
    DifferentialGeometry.CheegerGromovCompactness.MetricCInfConvergenceOnCompacts
      (fun i => (flow i).base.metric 0) (baseFlow.base.metric 0) (baseFlow.base.metric 0)
  /-- The terminal kernel of the base flow. -/
  terminal : TerminalKernel (S := baseFlow) (K := baseK)
  probability_convergence :
    ApproximatingKernelLimit baseFlow baseK terminal T Tpos flow K pole time
  Q : ℕ → ℝ
  Qpos : ∀ i, 0 < Q i
  Qgrowth : Tendsto Q atTop atTop
  /-- **Pointed Bryant convergence at the same poles and scales.** -/
  bryant_convergence : PointedBryantBlowUp g0 pole time Q Qpos
  /-- The pointed Nash entropies `N_i(u)` of the `i`-th flow and its own heat kernel. -/
  N : ℕ → ℝ → ℝ
  /-- The pointed Perelman entropies `W_i(u)` of the `i`-th flow and its own heat kernel. -/
  W : ℕ → ℝ → ℝ
  N_eq : ∀ i u, N i u =
    pointedNashEntropy (I := I3) (M := M) (flow i) (K i) (pole i) (time i) u
  W_eq : ∀ i u, W i u =
    pointedWEntropy (I := I3) (M := M) (flow i) (K i) (pole i) (time i) u
  /-- The tangent quotient at the terminal kernel. -/
  tangent : Sec10CylinderQuotient
  /-- Geometric witness that `terminal` actually has a cylindrical tangent flow of type
  `tangent` (in the canonical metric-flow sense of Section 5). -/
  tangent_witness :
    Sec05RestHasCylindricalTangent (S := baseFlow) (K := baseK) (T := baseT)
      terminal tangent.toCylinderKind

/-- The ordinary cylindrical alternative. -/
def RegularPoleDissipationData.ordinaryTangent (D : RegularPoleDissipationData (M := M) (K := K)) :
    Prop := D.tangent = .product ∨ D.tangent = .untwisted

/-- The axially reflected alternative. -/
def RegularPoleDissipationData.reflectedTangent (D : RegularPoleDissipationData (M := M) (K := K)) :
    Prop := D.tangent = .reflected

/-- The dissipation density `-dW/d log v = -(v w_i) W_i'(v w_i)` in the logarithmic
clock `log v`, as in `paper/generic-type-i.tex`, lines 10338--10344.  It is linear in the
positive scale `v`, so substituting `v = e^y` gives `-(e^y w_i) W_i'(e^y w_i)` without a
second exponentiation. -/
noncomputable def physicalDissipationDensity (D : RegularPoleDissipationData (M := M) (K := K))
    (w : ℕ → ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  - (v * w i) * deriv (fun u => D.W i u) (v * w i)

/-- The physical-time dissipation density, truncated to physical times.  With
`v = (t_i - t) / w_i` and `u = t_i - t = v w_i`, the logarithmic density
`-(v w_i) W_i'(v w_i)` divided by the Jacobian `u` is `-W_i'(u)`, the density of the
positive dissipation measure in the original physical time variable (lines
10624--10630). -/
noncomputable def physicalTimeDensity (D : RegularPoleDissipationData (M := M) (K := K))
    (w : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if 0 < D.time i - t then
    physicalDissipationDensity D w i ((D.time i - t) / w i) / (D.time i - t)
  else 0

/-- The ordinary-tangent half of `prop:regular-pole-dissipation`.  The duration
admissibility `0 < a_i ≤ b_i` of lines 10335--10337 is required only eventually, together
with the physical support condition `0 ≤ t_i - b_i`, so a finite prefix cannot vacate the
asymptotic conclusion. -/
def RegularPoleOrdinaryConclusion (D : RegularPoleDissipationData (M := M) (K := K)) : Prop :=
  ∀ (a b : ℕ → ℝ),
    (∀ᶠ i in atTop, 0 < a i ∧ a i ≤ b i ∧ 0 ≤ D.time i - b i) →
    Tendsto (fun i => D.Q i * a i) atTop atTop →
    Tendsto b atTop (𝓝 0) →
      Tendsto (fun i => D.W i (a i) - D.W i (b i)) atTop (𝓝 0)

/-- The reflected-tangent half of `prop:regular-pole-dissipation`, with the conclusions
restored for *every* entropy-crossing choice `w` and with the truncated `L¹` convergence
of lines 10350--10368.  The crossing admissibility and the crossing equation are combined
under one `∀ᶠ i in atTop`, so a finite prefix (for example `time 0 = 0`) cannot make the
quantifier vacuous; this is the finite-prefix-insensitive form of lines 10335--10344. -/
def RegularPoleReflectedConclusion (D : RegularPoleDissipationData (M := M) (K := K)) : Prop :=
  ∀ η : ℝ, -1 < η → η < Real.log 2 - 1 →
    ∃ d : ℝ, 0 < d ∧ -1 + reflectedJ d 1 = η ∧
      (∀ d' : ℝ, 0 < d' → -1 + reflectedJ d' 1 = η → d' = d) ∧
      (∀ᶠ i in atTop, ∃ u : ℝ, 0 < u ∧ 0 ≤ D.time i - u ∧ D.N i u = η) ∧
      ∀ w : ℕ → ℝ,
        (∀ᶠ i in atTop, 0 < w i ∧ 0 ≤ D.time i - w i ∧ D.N i (w i) = η) →
          Tendsto w atTop (𝓝 0) ∧
          Tendsto (fun i => D.Q i * w i) atTop atTop ∧
          (∀ v : ℝ, 0 < v →
            Tendsto (fun i => D.N i (v * w i)) atTop (𝓝 (-1 + reflectedJ d v))) ∧
          (∀ (φ : ℝ → ℝ), Continuous φ → HasCompactSupport φ →
            Tendsto (fun i => ∫ y, φ y * physicalDissipationDensity D w i (Real.exp y)
                ∂MeasureTheory.volume)
              atTop (𝓝 (∫ y, φ y * reflectedDissipationDensity d (Real.exp y)
                ∂MeasureTheory.volume))) ∧
          (∀ (a b : ℕ → ℝ), Tendsto (fun i => D.Q i * a i) atTop atTop →
            Tendsto (fun i => a i / w i) atTop (𝓝 0) →
            Tendsto (fun i => b i / w i) atTop atTop →
            Tendsto b atTop (𝓝 0) →
              (Tendsto (fun i => D.W i (a i) - D.W i (b i)) atTop (𝓝 (Real.log 2))) ∧
              Tendsto (fun i => ∫ y,
                |((Set.Icc (Real.log (a i / w i)) (Real.log (b i / w i))).indicator
                    (fun s => physicalDissipationDensity D w i (Real.exp s)) y) -
                  reflectedDissipationDensity d (Real.exp y)| ∂MeasureTheory.volume)
                atTop (𝓝 0)) ∧
          (∀ᶠ i in atTop, D.Tmax i < ⊤) ∧
          Tendsto (fun i => ((D.Tmax i).toReal - D.time i) / w i) atTop (𝓝 0)

/-- Proposition `prop:regular-pole-dissipation` (line 10311). -/
def PropRegularPoleDissipationStatement : Prop :=
  ∀ D : RegularPoleDissipationData (M := M) (K := K),
    (D.ordinaryTangent → RegularPoleOrdinaryConclusion D) ∧
      (D.reflectedTangent → RegularPoleReflectedConclusion D)

/-- The unnumbered reflected-dissipation comparison at the same physical times
(manuscript lines 10605--10622).  The two densities are the physical-time dissipation
densities of two reflected pole sequences, tied to their `W_i` by
`physicalDissipationDensity`, and truncated to the manuscript's physical-time windows
`[t_{i,±} - b_{i,±}, t_{i,±} - a_{i,±}]` (line 10624), not to the duration windows
`[a_{i,±}, b_{i,±}]`. -/
def Sec10ReflectedDissipationSameTimeStatement : Prop :=
  ∀ eta : ℝ, -1 < eta → eta < Real.log 2 - 1 →
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (Dplus Dminus : RegularPoleDissipationData (M := M) (K := K))
        (wPlus wMinus aPlus bPlus aMinus bMinus : ℕ → ℝ),
        Dplus.reflectedTangent → Dminus.reflectedTangent →
        (∀ᶠ i in atTop,
          0 < wPlus i ∧ 0 ≤ Dplus.time i - wPlus i ∧
          0 < wMinus i ∧ 0 ≤ Dminus.time i - wMinus i ∧
          0 < aPlus i ∧ aPlus i ≤ bPlus i ∧ 0 ≤ Dplus.time i - bPlus i ∧
          0 < aMinus i ∧ aMinus i ≤ bMinus i ∧ 0 ≤ Dminus.time i - bMinus i ∧
          Dplus.N i (wPlus i) = eta ∧ Dminus.N i (wMinus i) = eta) →
        (Tendsto aPlus atTop (𝓝 0) ∧ Tendsto aMinus atTop (𝓝 0) ∧
          Tendsto bPlus atTop (𝓝 0) ∧ Tendsto bMinus atTop (𝓝 0)) →
        (Tendsto (fun i => aPlus i / wPlus i) atTop (𝓝 0) ∧
          Tendsto (fun i => aMinus i / wMinus i) atTop (𝓝 0)) →
        (Tendsto (fun i => bPlus i / wPlus i) atTop atTop ∧
          Tendsto (fun i => bMinus i / wMinus i) atTop atTop) →
        Tendsto (fun i => Dplus.Q i * aPlus i) atTop atTop →
        Tendsto (fun i => Dminus.Q i * aMinus i) atTop atTop →
        let r : ℕ → ℝ := fun i => wMinus i / wPlus i
        let h : ℕ → ℝ := fun i => min 1 (|Real.log (r i)| +
          |(Dminus.Tmax i).toReal - (Dplus.Tmax i).toReal| / wPlus i)
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
          c * h i - ε i ≤
            (∫ t, |(if Dplus.time i - bPlus i ≤ t ∧ t ≤ Dplus.time i - aPlus i then
                physicalTimeDensity Dplus wPlus i t else 0) -
              (if Dminus.time i - bMinus i ≤ t ∧ t ≤ Dminus.time i - aMinus i then
                physicalTimeDensity Dminus wMinus i t else 0)|) ∧
          (∫ t, |(if Dplus.time i - bPlus i ≤ t ∧ t ≤ Dplus.time i - aPlus i then
                physicalTimeDensity Dplus wPlus i t else 0) -
              (if Dminus.time i - bMinus i ≤ t ∧ t ≤ Dminus.time i - aMinus i then
                physicalTimeDensity Dminus wMinus i t else 0)|) ≤
            C * h i + ε i

end GenericTypeI
