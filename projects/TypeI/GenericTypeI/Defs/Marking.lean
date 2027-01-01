/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Metric.SpaceOfMetrics.Defs
public import DGExt.Geometry.Metric.SpaceOfMetrics.Baire
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.MaximalTime
public import DGExt.Analysis.Measure.Wasserstein.Defs
public import DGExt.Analysis.Measure.Wasserstein.Variance
public import GenericTypeI.Defs.TerminalKernels
public import GenericTypeI.Statements.Section05Rest
public import GenericTypeI.Category.ImmortalDecay
public import DGExt.Geometry.Flow.RicciFlow.Linearized.LieDerivative
public import DifferentialGeometry.Geometry.LieDerivative.Tensor
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePullbackMetric
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature.Defs
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel.Defs
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Topology.Homology.IntegralChainMaps
public import DifferentialGeometry.Topology.Homology.SingularPair
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Geometry.Curvature.RoundCylinder

/-!
# Marking, marked witnesses, and the comparison data of Sections 14 and 15

This file formalizes the objects that Sections 14 and 15 of
`paper/generic-type-i.tex` use but never define on their own terms:

* the model round cylinder `S²_{√2} × ℝ` with its product metric `ḡ` (line 15780), its axial
  coordinate `x`, its Gaussian probability `dμ̄` (line 2573), its central section `{x = 0}`, the
  tubes `{|x| < c s^m}` and the two deck involutions of the quotients (lines 14753, 15730);
* the rescaled metrics `Q_s = e^s F_s^* g(1 - e^{-s})` and `g^{[s]} = e^s g(t_s)` with
  `t_s = 1 - e^{-s}` (lines 15116, 16590, 16630);
* the `C^k` norms of scalar functions, of one-form fields and of symmetric two-tensors on the
  cylinder, used for the chart estimates \eqref{eq:proper-fast-coherent} and
  \eqref{eq:marked-intrinsic-balls} (lines 9521, 15119);
* the exponents that the Marking Definition (lines 15213--15263) fixes once and for all
  (`E`, `β`, `D`, `α`, `a₀`, `m`, `k`, `P`, `ℓ`), with the inequalities that Section 15
  requires of them (lines 15700--15715); the two external exponents `E_cyl` and `β_cyl` of the
  cited corollaries are carried as parameters of `ExponentChoices`, because they are not
  available in the snapshot;
* the entropy deficit `D_z(s)` and the finite-exponential-order condition
  `D_z(s) = O_N(s^{-N})` for every `N` (lines 14569, 11569);
* `FastHasCylindricalTangent` and `IsFastCylindricalEndpoint`, the "terminal kernel whose
  normalized tangent is a unique round cylinder up to quotient and isometry" of
  `thm:fast-meagre` (lines 14566--14569);
* the material central surface `Σ_z`, its graph `x = φ_s(ω)`, the forced-axis estimate
  \eqref{eq:proper-forced-axis}, the transverse arc and the reflected material plane class
  (lines 14580--14740, 14753--14790);
* `Marking` and `MarkedWitness`, verbatim from the Definition "Marking and marked witness"
  (lines 15213--15263), together with `markedMetricSet` and `arcPosition`;
* the comparison data of Section 15: the stopped comparison interval `[a, S_stop]` with the
  first-exit rule at level `S^ℓ` (lines 16660--16690), the harmonic comparison map `φ_t` on the
  extended cylinder (lines 16330--16360), the finite-difference scalar test functionals `M_η` of
  `prop:test` (lines 16980--16990), and the fast secants `(g'-g)/γ` of
  `lem:uniform-fast-secants` (lines 17545--17560).

## Design notes (faithfulness)

* All `C^k` bounds are covariant-derivative sup norms computed with the Levi-Civita connection
  of `ḡ` (`normSq0S ∘ iterCov`), i.e. exactly `‖·‖_{C^k}`.
* The velocity error `Z_s` of \eqref{eq:proper-fast-coherent} is encoded as the one-form `Z_s^♭`
  metrically dual to `Z_s`; `FastChartBounds` requires the full duality
  `∀ v, Z_s^♭(v) = ḡ(Z_s, v)` for all `s ≥ J`. Covariant differentiation commutes with the
  musical isomorphism because `∇ḡ = 0`, so the two `C^k` norms agree exactly.
* The reflected quotients are handled on the product cover with their deck involutions, as the
  manuscript prescribes (line 15730). For the nonorientable ambient manifold the statements are
  applied on the orientation double `M̂`; the covering is ambient data of a comparison and not an
  entry of the marking (line 15190).
* `dμ̄` is the probability of line 2573: `(4π)^{-1/2} e^{-x²/4} dx ⊗ dV_{g_S}/(8π)`, i.e. the
  axial Gaussian of variance `2` and the round area measure of `S²_{√2}` normalized by `8π`.
  `cylinderGaussianMeasure_univ` and `integral_one_cylinderGaussianMeasure` prove that it is a
  probability measure.
* "The normalized tangent is a unique round cylinder up to quotient and isometry" is formalized
  by `FastHasCylindricalTangent` as the existence of a coherent cylindrical chart family of one of
  the three cylinder types with power-law accuracy, plus uniqueness of the cylinder type among
  all such families. This is the form in which Section 14 uses the condition (lines 14574--14592).

## Sources
* Manuscript (`paper/generic-type-i.tex`), Sections 14 and 15, lines 14564--18232; Section 13,
  lines 13181--13380; line 2573 for `dμ̄`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace ThreeModel)
open scoped ENNReal Topology BigOperators Manifold ContDiff RealInnerProductSpace

namespace GenericTypeI

universe u uE uH

/-! ## The model round cylinder -/

/-- The unit round two-sphere `S² ⊂ ℝ³` on which the model cylinder is built. -/
abbrev CylinderSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance sphereMeasurableSpace : MeasurableSpace CylinderSphere := borel CylinderSphere

local instance sphereBorelSpace : BorelSpace CylinderSphere := ⟨rfl⟩

/-- The model cylinder `S²_{√2} × ℝ` of `paper/generic-type-i.tex`, line 15780. -/
abbrev Cylinder : Type := CylinderSphere × ℝ

/-- The smooth model of the cylinder `S²_{√2} × ℝ`. -/
abbrev CylinderModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

/-- The model space of the cylinder, `ℝ² × ℝ`. -/
abbrev CylE := EuclideanSpace ℝ (Fin 2) × ℝ

/-- The dimension of the cylinder model, `3`. -/
abbrev CylDim : ℕ := Module.finrank ℝ CylE

/-- The round metric of the `√2`-sphere `S²_{√2}`: DG's unit round metric scaled by `2`, so
that `Ric = (1/2) g_S` and `scalar = 1`, as in `paper/generic-type-i.tex`, line 15780. -/
def sphereMetric : SmoothRiemannianMetric (𝓡 2) CylinderSphere :=
  scaleMetric 2 (by norm_num)
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

/-- The product metric `ḡ = g_S + dx²` of the model cylinder `S²_{√2} × ℝ`
(`paper/generic-type-i.tex`, lines 9521 and 15780). -/
def cylinderMetric : SmoothRiemannianMetric CylinderModel Cylinder :=
  DifferentialGeometry.Geometry.Metric.roundCylinderMetric
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

/-- The axial coordinate `x` of the model cylinder (`paper/generic-type-i.tex`, line 15732). -/
def axial (p : Cylinder) : ℝ := p.2

/-- The central section `{x = 0}` of the model cylinder (line 14753). -/
def centralSection : Set Cylinder := {p : Cylinder | axial p = 0}

/-- The polynomial tube `{|x| < c s^m}` (lines 14584 and 14783). -/
def axialTube (c : ℝ) (m : ℕ) (s : ℝ) : Set Cylinder := {p : Cylinder | |axial p| < c * s ^ m}

/-- The deck involution `(p, x) ↦ (-p, -x)` of the reflected quotient (line 14753). -/
def reflectedMap (p : Cylinder) : Cylinder := (-p.1, -p.2)

/-- The deck involution `(p, x) ↦ (-p, x)` of the untwisted quotient `ℝP² × ℝ` (line 15730). -/
def projectiveMap (p : Cylinder) : Cylinder := (-p.1, p.2)

/-- The axial dilation vector field `-x/2 ∂_x` of every chart of
\eqref{eq:proper-fast-coherent} (`paper/generic-type-i.tex`, line 16400). -/
def dilationVec (p : Cylinder) : TangentSpace CylinderModel p := (0, -axial p / 2)

/-- The axial component of a tangent vector to the model cylinder, i.e. its `x`-coordinate in
the product chart `CylE = ℝ² × ℝ` (`paper/generic-type-i.tex`, line 14690). -/
noncomputable def tangentAxial {p : Cylinder} (v : TangentSpace CylinderModel p) : ℝ :=
  (show CylE from v).2

/-- The `ḡ`-norm of a tangent vector to the model cylinder, i.e. the `|·|_{\bar g}` used in
\eqref{eq:proper-forced-axis} (`paper/generic-type-i.tex`, line 14720). -/
noncomputable def tangentNorm {p : Cylinder} (v : TangentSpace CylinderModel p) : ℝ :=
  Real.sqrt (cylinderMetric.inner p v v)

lemma reflectedMap_involutive (p : Cylinder) : reflectedMap (reflectedMap p) = p := by
  simp [reflectedMap]

lemma projectiveMap_involutive (p : Cylinder) : projectiveMap (projectiveMap p) = p := by
  simp [projectiveMap]

lemma axial_reflectedMap (p : Cylinder) : axial (reflectedMap p) = -axial p := rfl

lemma axial_projectiveMap (p : Cylinder) : axial (projectiveMap p) = axial p := rfl

/-- The three cylinder types of `paper/generic-type-i.tex` (lines 14740--14760 and 15730). -/
inductive CylinderType
  /-- The round cylinder `S²_{√2} × ℝ` with its product metric. -/
  | product
  /-- The untwisted quotient `ℝP² × ℝ`. -/
  | projective
  /-- The reflected quotient, the nontrivial interval bundle over `ℝP²`. -/
  | reflected
  deriving DecidableEq, Repr

/-- Whether the cylinder type has a reflected (sign-reversing) axis (line 15705). -/
def CylinderType.isReflected : CylinderType → Prop
  | CylinderType.reflected => True
  | _ => False

instance (k : CylinderType) : Decidable (k.isReflected) := by
  cases k <;> unfold CylinderType.isReflected <;> infer_instance

/-- The deck involution of a cylinder type, acting on the product cover (line 15730). -/
def CylinderType.deck : CylinderType → Cylinder → Cylinder
  | CylinderType.product => id
  | CylinderType.projective => projectiveMap
  | CylinderType.reflected => reflectedMap

/-- The sign with which the axial coordinate transforms under the deck action of a cylinder
type: `+1` on a signed axis and `-1` on a reflected axis (line 14760). -/
def CylinderType.axialSign : CylinderType → ℝ
  | CylinderType.reflected => -1
  | _ => 1

/-- Invariance of a function on the cylinder under the deck action of a cylinder type. -/
def DeckInvariant (k : CylinderType) (f : Cylinder → ℝ) : Prop :=
  ∀ p : Cylinder, f (k.deck p) = f p

/-- The reflection `ω ↦ -ω` of the spherical factor. -/
def sphereAntipode (q : CylinderSphere) : CylinderSphere := -q

/-- The spherical deck relation induced by a cylinder type: two sphere points have the same
image under the quotient chart when they are equal or, on the projective and reflected
quotients, antipodal (`paper/generic-type-i.tex`, lines 14645--14660 and 14753). -/
def SphereDeckRelated (k : CylinderType) (q q' : CylinderSphere) : Prop :=
  q = q' ∨ (k ≠ CylinderType.product ∧ q = sphereAntipode q')

/-- The paper's equivariance of the material graph `φ_s` under the spherical reflection
(line 14760): `φ_s(-ω) = φ_s(ω)` in the untwisted product and `φ_s(-ω) = -φ_s(ω)` in the
reflected case. The graph is a function of the sphere variable, not of `x`. -/
def DeckEquivariantSphere (k : CylinderType) (f : CylinderSphere → ℝ) : Prop :=
  match k with
  | CylinderType.reflected => ∀ q : CylinderSphere, f (sphereAntipode q) = -f q
  | _ => ∀ q : CylinderSphere, f (sphereAntipode q) = f q

lemma sphereAntipode_involutive (q : CylinderSphere) : sphereAntipode (sphereAntipode q) = q := by
  simp [sphereAntipode]

/-- Map a `CylinderType` to the Section 5 `CylinderKind`
(`paper/generic-type-i.tex`, lines 14740--14760 and 15730). -/
def CylinderType.toCylinderKind : CylinderType → CylinderKind
  | CylinderType.product => CylinderKind.cover
  | CylinderType.projective => CylinderKind.antipodal
  | CylinderType.reflected => CylinderKind.diagonal

lemma CylinderType.toCylinderKind_injective : Function.Injective CylinderType.toCylinderKind := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-! ## The Gaussian probability `dμ̄` of the cylinder -/

/-- The round area measure of `S²_{√2}`, normalized by `8π` so that it is a probability
measure: the area of `S²_{√2}` is `8π` (`sphereMetric_volume_univ`) and `paper/generic-type-i.tex`
line 2573 uses `dV_{g_S}/(8π)`. -/
def sphereAreaMeasure : Measure CylinderSphere :=
  (ENNReal.ofReal (8 * Real.pi))⁻¹ •
    riemannianVolumeMeasure (I := 𝓡 2) (M := CylinderSphere) sphereMetric

/-- The Gaussian probability `dμ̄ = (4π)^{-1/2} e^{-x²/4} dx ⊗ dV_{g_S}/(8π)` of
`paper/generic-type-i.tex`, line 2573: the axial Gaussian of variance `2` and the normalized
round area on the sphere. -/
def cylinderGaussianMeasure : Measure Cylinder :=
  sphereAreaMeasure.prod (ProbabilityTheory.gaussianReal 0 2)

lemma sphereMetric_volume_univ :
    riemannianVolumeMeasure (I := 𝓡 2) (M := CylinderSphere) sphereMetric Set.univ =
      ENNReal.ofReal (8 * Real.pi) := by
  have h := DifferentialGeometry.Integral.Measure.volume_scale_apply (I := 𝓡 2)
    (M := CylinderSphere) 2 (by norm_num) (DifferentialGeometry.Geometry.roundMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) Set.univ
  rw [sphereMetric, h,
    DifferentialGeometry.Geometry.riemannianVolumeMeasure_roundMetric_sphere_univ_eq,
    finrank_euclideanSpace_fin]
  have hsqrt : ENNReal.ofReal (Real.sqrt 2) ^ 2 = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]
    norm_num
  rw [hsqrt, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma sphereAreaMeasure_univ : sphereAreaMeasure Set.univ = 1 := by
  have hne : ENNReal.ofReal (8 * Real.pi) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have htop : ENNReal.ofReal (8 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [sphereAreaMeasure, Measure.smul_apply, sphereMetric_volume_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne htop

lemma cylinderGaussianMeasure_univ : cylinderGaussianMeasure Set.univ = 1 := by
  rw [cylinderGaussianMeasure, Measure.prod_apply MeasurableSet.univ]
  simp [sphereAreaMeasure_univ]

lemma cylinderGaussianMeasure_real_univ : cylinderGaussianMeasure.real Set.univ = 1 := by
  rw [Measure.real_def, cylinderGaussianMeasure_univ]
  norm_num

lemma integral_one_cylinderGaussianMeasure :
    ∫ _x : Cylinder, (1 : ℝ) ∂cylinderGaussianMeasure = 1 := by
  rw [MeasureTheory.integral_const, cylinderGaussianMeasure_real_univ]
  norm_num
/-! ## The product heat operator of Section 15 -/

/-- The Laplace--Beltrami operator of the model cylinder, applied to a real function
(`paper/generic-type-i.tex`, line 16571: the divergence-form operator of the interior estimate). -/
def manifoldLaplacian (f : Cylinder → ℝ) (x : Cylinder) : ℝ :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := CylinderModel) cylinderMetric
    (hessianTensorAt cylinderMetric f x)

/-- The spherical Laplacian `Δ_S` of the round factor, applied to a function of the sphere
variable (`paper/generic-type-i.tex`, line 15916), as the trace of the Hessian. -/
def sphereLaplacian (f : CylinderSphere → ℝ) (q : CylinderSphere) : ℝ :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := 𝓡 2) sphereMetric
    (hessianTensorAt sphereMetric f q)

/-- The operator `∂_x² - (x/2) ∂_x + Δ_S + B` of the "Spatial Hölder estimates for the product
heat equation" (`paper/generic-type-i.tex`, lines 15916--15920), written with Mathlib's total
`deriv` and the spherical Laplacian above. `B` is the fixed scalar endomorphism. -/
def productHeatOperator (B : ℝ) (u : Cylinder → ℝ) (p : Cylinder) : ℝ :=
  deriv (fun y : ℝ => deriv (fun x : ℝ => u (p.1, x)) y) p.2
    - (axial p / 2) * deriv (fun x : ℝ => u (p.1, x)) p.2
    + sphereLaplacian (fun q : CylinderSphere => u (q, axial p)) p.1
    + B * u p

/-- A heat kernel of the product heat operator `∂_x² - (x/2)∂_x + Δ_S + B` on the cylinder,
characterized by smoothness on `t > 0`, the pointwise heat equation in `(t, x)`, and the
initial-value (fundamental solution) property against continuous test functions. This is the
operator `P_t` of `paper/generic-type-i.tex`, lines 15916--15930. -/
structure ProductHeatKernel where
  /-- The fixed scalar endomorphism `B` of the operator. -/
  B : ℝ
  /-- The scalar heat kernel `P_t(x, y)`. -/
  kernel : ℝ → Cylinder → Cylinder → ℝ
  /-- Smoothness in the source variable, for positive time. -/
  smooth_left : ∀ t : ℝ, 0 < t → ∀ y : Cylinder,
    ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ (fun x : Cylinder => kernel t x y)
  /-- The kernel is integrable in the second variable, uniformly in the observation point
  `x`, for positive time.  This is the off-diagonal integrability used by
  `productHeatDuhamel` and by the initial-value property, and it implies the diagonal case
  `x = y`. -/
  integrable : ∀ t : ℝ, 0 < t → ∀ x : Cylinder,
    Integrable (fun y : Cylinder => kernel t x y) cylinderGaussianMeasure
  /-- The pointwise heat equation `∂_t P_t(·, y) = (∂_x² - (x/2)∂_x + Δ_S + B) P_t(·, y)`. -/
  solves : ∀ t : ℝ, 0 < t → ∀ x y : Cylinder,
    HasDerivAt (fun s : ℝ => kernel s x y) (productHeatOperator B (fun z => kernel t z y) x) t
  /-- The fundamental-solution property at time `0` against continuous test functions. -/
  initial : ∀ (φ : Cylinder → ℝ), Continuous φ → ∀ x : Cylinder,
    Tendsto (fun t : ℝ => ∫ y, kernel t x y * φ y ∂cylinderGaussianMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (φ x))

/-- The Duhamel solution `v(t) = ∫_0^t P_{t-u} F(u) du` of the inhomogeneous product heat
equation, written pointwise as a double integral
(`paper/generic-type-i.tex`, lines 15920--15925). -/
def productHeatDuhamel (P : ProductHeatKernel) (F : ℝ → Cylinder → ℝ) (t : ℝ)
    (x : Cylinder) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) t, ∫ y, P.kernel (t - u) x y * F u y ∂cylinderGaussianMeasure

/-! ## `C^k` norms on the model cylinder -/

/-- Smooth tensor fields of arity `s` on the model cylinder, bundled with their smoothness. -/
abbrev CylinderTensor (s : ℕ) : Type :=
  Tensor0SField (𝕜 := ℝ) (I := CylinderModel) (M := Cylinder) (n := (∞ : WithTop ℕ∞)) s

/-- Smooth tensor fields of arity `s` on the round `√2`-sphere. -/
abbrev SphereTensor (s : ℕ) : Type :=
  Tensor0SField (𝕜 := ℝ) (I := 𝓡 2) (M := CylinderSphere) (n := (∞ : WithTop ℕ∞)) s

/-- The `C^j` norm of a smooth scalar function on the cylinder, as the sum over `a ≤ j` of the
pointwise norms of the first `a` iterated covariant derivatives with respect to `ḡ`
(`paper/generic-type-i.tex`, lines 9521 and 15119). -/
def scalarCNorm (j : ℕ) (f : CylinderTensor 0) (x : Cylinder) : ℝ :=
  ∑ a ∈ Finset.range (j + 1), Real.sqrt
    (normSq0S (I := CylinderModel) cylinderMetric x (0 + a)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 0 f a x))

/-- Supremum of `scalarCNorm` over a set. -/
def scalarCNormSupOn (K : Set Cylinder) (j : ℕ) (f : CylinderTensor 0) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ K, r = scalarCNorm j f x}

/-- The `C^j` norm of a smooth function of the sphere variable. -/
def sphereCNorm (j : ℕ) (f : SphereTensor 0) (q : CylinderSphere) : ℝ :=
  ∑ a ∈ Finset.range (j + 1), Real.sqrt
    (normSq0S (I := 𝓡 2) sphereMetric q (0 + a)
      (CheegerGromovCompactness.iterCov (I := 𝓡 2) sphereMetric 0 f a q))

/-- Supremum of `sphereCNorm` over the sphere, i.e. the `C^j` norm of the material graph
`φ_s` of `lem:free-material-graph` (`paper/generic-type-i.tex`, lines 14610--14615 and 15242). -/
def sphereCNormSup (j : ℕ) (f : SphereTensor 0) : ℝ :=
  sSup {r : ℝ | ∃ q : CylinderSphere, r = sphereCNorm j f q}

/-- The `C^k` norm of a smooth one-form field on the cylinder, i.e. of the metric dual of the
velocity error `Z_s` (`paper/generic-type-i.tex`, line 9521). -/
def oneFormCNorm (k : ℕ) (om : CylinderTensor 1) (x : Cylinder) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), Real.sqrt
    (normSq0S (I := CylinderModel) cylinderMetric x (1 + a)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1 om a x))

/-- Supremum of `oneFormCNorm` over a set. -/
def oneFormCNormSupOn (K : Set Cylinder) (k : ℕ) (om : CylinderTensor 1) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ K, r = oneFormCNorm k om x}

/-! ## The exponents fixed by the Marking Definition -/

/-- The exponent choices of the Marking Definition (lines 15213--15240) and Section 15
(lines 15700--15715), together with all the inequalities that Section 15 requires of them.
The external exponents `E_cyl`, `β_cyl` and `E_under` of the cited corollaries are parameters,
because they are not available in the published snapshot; the comparisons with them are fields. -/
structure CylinderExponents where
  /-- The external curvature exponent `E_cyl` of `cor:fast-center-balls`. -/
  ECyl : ℝ
  /-- The external decay exponent `β_cyl` of `cor:fast-center-balls`. -/
  betaCyl : ℝ
  /-- The external lower exponent `E_under`. -/
  EUnder : ℝ
  /-- The exponent `E > 1` of \eqref{eq:proper-bk-bound}. -/
  Eexp : ℝ
  /-- The curvature-decay exponent `β` of \eqref{eq:marked-intrinsic-balls}. -/
  beta : ℝ
  /-- The exponent `D` of `H = D log(1/γ)` on a signed axis. -/
  D : ℝ
  /-- The exponent `D` of `H = D log(1/γ)` on a reflected axis (line 15706). -/
  Dref : ℝ
  /-- The arc-position exponent `α` with `D/2 < α < 1`. -/
  alpha : ℝ
  /-- The incoming time exponent `a₀` of `S = a₀ log(1/γ)`. -/
  a0 : ℝ
  /-- The radius power `ℓ` with `1/2 < ℓ < m`. -/
  ell : ℝ
  /-- The integer radius power `m ≥ 2`. -/
  m : ℕ
  /-- The harmonic-map comparison derivative order `k_hm ≥ 4`
  (`paper/generic-type-i.tex:16021`, `lem:signed-long-harmonic`), which requires metric
  estimates in `C^{k_hm+3,α}` and velocity estimates in `C^{k_hm+2,α}`. -/
  kHarmonic : ℕ
  /-- The finite chart derivative order `k` (`paper/generic-type-i.tex:14587, 15624`), chosen
  after the comparison horizon `K = H / S` so that `k ≥ kHarmonic + 4` (hence `k ≥ 8`, giving
  strictly higher metric order `k > kHarmonic + 3` and velocity order `k - 1 > kHarmonic + 2`
  with Lipschitz/Hölder control on the top derivatives of `lem:signed-long-harmonic`). -/
  k : ℕ
  /-- The accuracy power `P`. -/
  P : ℝ
  E_gt_one : 1 < Eexp
  E_ge_cyl : ECyl ≤ Eexp
  E_ge_under : EUnder ≤ Eexp
  beta_pos : 0 < beta
  beta_lt : beta < 1 / 9216
  beta_lt_cyl : beta < betaCyl
  D_gt_one : 1 < D
  D_lt_two : D < 2
  D_beta_signed : 1 < D * (beta + 1 / 2)
  Dref_gt_inv_beta : 1 / beta < Dref
  Dref_beta_reflected : 1 < Dref * (beta + 0)
  alpha_gt : D / 2 < alpha
  alpha_lt_one : alpha < 1
  a0_pos : 0 < a0
  a0_lt_D : a0 < D
  a0_lt_inv : a0 < (2 * Eexp + 2)⁻¹
  a0_signed : a0 * (Eexp - 1 / 2) < 1 - D / 2
  two_a0 : 2 * a0 < (1 + 1 / 2) * D
  m_ge_two : 2 ≤ m
  kHarmonic_ge_four : 4 ≤ kHarmonic
  k_ge_harmonic : kHarmonic + 4 ≤ k
  k_ge_five : 5 ≤ k
  P_gt : (m : ℝ) + 3 < P
  ell_gt_half : 1 / 2 < ell
  ell_lt_m : ell < (m : ℝ)

/-- The signed-axis comparison horizon `K = H / S = D / a₀ > 1`
(`paper/generic-type-i.tex:15614--15615`). -/
def CylinderExponents.signedHorizon (X : CylinderExponents) : ℝ := X.D / X.a0

/-- The reflected-axis comparison horizon `K = H / S = D_ref / a₀ > 1`
(`paper/generic-type-i.tex:15611, 15614--15615`). -/
def CylinderExponents.reflectedHorizon (X : CylinderExponents) : ℝ := X.Dref / X.a0

lemma CylinderExponents.one_lt_signedHorizon (X : CylinderExponents) :
    1 < X.signedHorizon := by
  unfold CylinderExponents.signedHorizon
  exact (one_lt_div X.a0_pos).mpr X.a0_lt_D

lemma CylinderExponents.one_lt_reflectedHorizon (X : CylinderExponents) :
    1 < X.reflectedHorizon := by
  unfold CylinderExponents.reflectedHorizon
  have h1 : (1 : ℝ) < X.Dref := by
    have hinv : (1 : ℝ) < 1 / X.beta :=
      (one_lt_div X.beta_pos).mpr (lt_trans X.beta_lt (by norm_num))
    exact lt_trans hinv X.Dref_gt_inv_beta
  have ha0_lt_1 : X.a0 < 1 := by
    have h4 : (4 : ℝ) < 2 * X.Eexp + 2 := by linarith [X.E_gt_one]
    have hinv : (2 * X.Eexp + 2)⁻¹ < (4 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by linarith [X.E_gt_one]) (by norm_num)).mpr h4
    linarith [X.a0_lt_inv]
  exact (one_lt_div X.a0_pos).mpr (lt_trans ha0_lt_1 h1)

/-- The parameterized numeric exponent choices of the Marking Definition and Section 15
(`paper/generic-type-i.tex:15610--15625`), choosing the finite chart derivative order
`k = kOrder K_signed K_ref ≥ kHarmonic + 4` **after** the signed and reflected comparison
horizons `K_signed = D / a₀ > 1` and `K_ref = D_ref / a₀ > 1` are known. -/
def defaultExponentsWith (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref) :
    CylinderExponents :=
  let E : ℝ := max (max ECyl EUnder) 2
  let β : ℝ := min (1 / 18432) (betaCyl / 2)
  let Dval : ℝ := ((β + 1 / 2)⁻¹ + 2) / 2
  let DrefVal : ℝ := 1 / β + 1
  let a0Val : ℝ := min ((2 * E + 2)⁻¹ / 2) ((1 - Dval / 2) / (2 * E))
  have hβ_pos : 0 < β := lt_min (by norm_num) (half_pos hbeta)
  have hβ_le : β ≤ 1 / 18432 := min_le_left _ _
  have hβ_half_pos : 0 < β + 1 / 2 := by linarith
  have hβ_lt_one : β + 1 / 2 < 1 := by linarith
  have hinv_gt : 1 < (β + 1 / 2)⁻¹ := (one_lt_inv₀ hβ_half_pos).mpr hβ_lt_one
  have hinv_lt : (β + 1 / 2)⁻¹ < 2 := by
    rw [inv_lt_iff_one_lt_mul₀ hβ_half_pos]
    linarith
  have hD_gt_inv : (β + 1 / 2)⁻¹ < Dval := by dsimp [Dval]; linarith
  have hD_gt_one : 1 < Dval := lt_trans hinv_gt hD_gt_inv
  have hD_lt_two : Dval < 2 := by dsimp [Dval]; linarith
  have hE_ge_two : 2 ≤ E := le_max_right _ _
  have ha0_pos : 0 < a0Val :=
    lt_min (half_pos (inv_pos.mpr (by linarith))) (div_pos (by linarith) (by linarith))
  have ha0_lt_inv : a0Val < (2 * E + 2)⁻¹ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (inv_pos.mpr (by linarith)))
  have hinv_le : (2 * E + 2)⁻¹ ≤ 1 / 6 := by
    have h6 : (6 : ℝ) ≤ 2 * E + 2 := by linarith
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 6) h6
    linarith
  have hK_signed : 1 < Dval / a0Val := (one_lt_div ha0_pos).mpr (by linarith)
  have hDref_gt_one : 1 < DrefVal := by
    have hpos : 0 < 1 / β := one_div_pos.mpr hβ_pos
    dsimp [DrefVal]
    linarith
  have hK_ref : 1 < DrefVal / a0Val := (one_lt_div ha0_pos).mpr (by linarith)
  have hk_ge_h : kHarmonic + 4 ≤ kOrder (Dval / a0Val) (DrefVal / a0Val) :=
    hkOrder (Dval / a0Val) (DrefVal / a0Val) hK_signed hK_ref
  { ECyl := ECyl
    betaCyl := betaCyl
    EUnder := EUnder
    Eexp := E
    beta := β
    D := Dval
    Dref := DrefVal
    alpha := (Dval / 2 + 1) / 2
    a0 := a0Val
    ell := 1
    m := 2
    kHarmonic := kHarmonic
    k := kOrder (Dval / a0Val) (DrefVal / a0Val)
    P := 6
    E_gt_one := by linarith
    E_ge_cyl := le_trans (le_max_left ECyl EUnder) (le_max_left _ 2)
    E_ge_under := le_trans (le_max_right ECyl EUnder) (le_max_left _ 2)
    beta_pos := hβ_pos
    beta_lt := lt_of_le_of_lt hβ_le (by norm_num)
    beta_lt_cyl := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hbeta)
    D_gt_one := hD_gt_one
    D_lt_two := hD_lt_two
    D_beta_signed := by
      calc (1 : ℝ) = (β + 1 / 2)⁻¹ * (β + 1 / 2) := (inv_mul_cancel₀ hβ_half_pos.ne').symm
        _ < Dval * (β + 1 / 2) := mul_lt_mul_of_pos_right hD_gt_inv hβ_half_pos
    Dref_gt_inv_beta := by dsimp [DrefVal]; linarith
    Dref_beta_reflected := by
      dsimp [DrefVal]
      rw [add_zero, add_mul, one_div_mul_cancel hβ_pos.ne']
      linarith
    alpha_gt := by linarith
    alpha_lt_one := by linarith
    a0_pos := ha0_pos
    a0_lt_D := by linarith
    a0_lt_inv := ha0_lt_inv
    a0_signed := by
      have hle : a0Val ≤ (1 - Dval / 2) / (2 * E) := min_le_right _ _
      have h1 : 0 < 1 - Dval / 2 := by linarith
      have h2 : E - 1 / 2 < 2 * E := by linarith
      calc a0Val * (E - 1 / 2)
          ≤ ((1 - Dval / 2) / (2 * E)) * (E - 1 / 2) :=
            mul_le_mul_of_nonneg_right hle (by linarith)
        _ < ((1 - Dval / 2) / (2 * E)) * (2 * E) :=
            mul_lt_mul_of_pos_left h2 (div_pos h1 (by linarith))
        _ = 1 - Dval / 2 := div_mul_cancel₀ _ (by linarith)
    two_a0 := by linarith
    m_ge_two := by norm_num
    kHarmonic_ge_four := hkH
    k_ge_harmonic := hk_ge_h
    k_ge_five := by omega
    P_gt := by norm_num
    ell_gt_half := by norm_num
    ell_lt_m := by norm_num }

/-- The default numeric exponent choices of the Marking Definition, instantiated at the minimal
admissible harmonic-map order `kHarmonic = 4` and chart order `k = 8` (giving metric estimates
through order `8 > 7` and velocity estimates through order `7 > 6`, with full Lipschitz/Hölder
control on the top derivatives of `lem:signed-long-harmonic`). -/
def defaultExponents (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl) :
    CylinderExponents :=
  defaultExponentsWith ECyl betaCyl EUnder hbeta 4 le_rfl (fun _ _ => 8) (fun _ _ _ _ => le_rfl)

/-- The chart derivative order strictly exceeds the metric order `kHarmonic + 3` of
`lem:signed-long-harmonic` (`paper/generic-type-i.tex:16025`), leaving at least one full extra
derivative for Hölder control. -/
lemma CylinderExponents.harmonic_metric_order_lt_k (X : CylinderExponents) :
    X.kHarmonic + 3 < X.k := by
  have := X.k_ge_harmonic
  omega

/-- The chart velocity derivative order `k - 1` strictly exceeds the velocity order
`kHarmonic + 2` of `lem:signed-long-harmonic` (`paper/generic-type-i.tex:16025`), leaving at
least one full extra derivative for Hölder control. -/
lemma CylinderExponents.harmonic_velocity_order_lt_k_sub_one (X : CylinderExponents) :
    X.kHarmonic + 2 < X.k - 1 := by
  have := X.k_ge_harmonic
  omega

/-- The chart derivative order is at least the manuscript's `k ≥ 5` (line 14587). -/
lemma CylinderExponents.five_le_k (X : CylinderExponents) : 5 ≤ X.k := X.k_ge_five

/-- The radius power is at least `2`. -/
lemma CylinderExponents.two_le_m (X : CylinderExponents) : 2 ≤ X.m := X.m_ge_two

/-- `O_N(s^{-N})` for every `N`: the finite-exponential-order decay used for the entropy
deficit in `thm:fast-meagre` (`paper/generic-type-i.tex`, lines 14569 and 11569). The bound is
imposed for `s ≥ 1`, which is the content of `s → ∞`. -/
def HasFiniteExponentialDecay (f : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → |f s| ≤ C * s ^ (-(N : ℝ))

/-- A chart family `F` induces a topological embedding on the `kind`-quotient of the axial
tube `{|x| < c s^m}` for all `s ≥ J` (`paper/generic-type-i.tex`, line 15237: "a smooth
family of embeddings of `{|x| < c_* s^m}`" modulo the deck involution). -/
def IsQuotientTubeEmbedding {M : Type*} [TopologicalSpace M]
    (X : CylinderExponents) (F : ℝ → Cylinder → M)
    (J c : ℝ) (kind : CylinderType) : Prop :=
  ∀ s : ℝ, J ≤ s →
    (∀ p ∈ axialTube c X.m s, F s (kind.deck p) = F s p) ∧
    (∀ p ∈ axialTube c X.m s, ∀ q ∈ axialTube c X.m s,
      F s p = F s q ↔ p = q ∨ p = kind.deck q) ∧
    (∀ U : Set Cylinder, IsOpen U → (∀ p ∈ U, kind.deck p ∈ U) →
      IsOpen (F s '' (U ∩ axialTube c X.m s)))

lemma isOpen_axialTube (c : ℝ) (m : ℕ) (s : ℝ) : IsOpen (axialTube c m s) :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

lemma axialTube_deck_invariant (kind : CylinderType) (c : ℝ) (m : ℕ) (s : ℝ)
    {p : Cylinder} (hp : p ∈ axialTube c m s) : kind.deck p ∈ axialTube c m s := by
  cases kind with
  | product => exact hp
  | projective => simpa [axialTube, CylinderType.deck, projectiveMap, axial] using hp
  | reflected => simpa [axialTube, CylinderType.deck, reflectedMap, axial, abs_neg] using hp

lemma isQuotientTubeEmbedding_mono {M : Type*} [TopologicalSpace M]
    {X : CylinderExponents} {F : ℝ → Cylinder → M} {J J' c c' : ℝ} {kind : CylinderType}
    (hJ : J ≤ J') (hJ'_nn : 0 ≤ J') (hc' : c' ≤ c)
    (h : IsQuotientTubeEmbedding X F J c kind) :
    IsQuotientTubeEmbedding X F J' c' kind := by
  intro s hs
  have hsJ : J ≤ s := hJ.trans hs
  have hsnn : 0 ≤ s := hJ'_nn.trans hs
  have hsub : axialTube c' X.m s ⊆ axialTube c X.m s := by
    intro p hp
    simp only [axialTube, Set.mem_ofPred_eq] at hp ⊢
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_right hc' (pow_nonneg hsnn _))
  obtain ⟨hdeck, hinj, hopen⟩ := h s hsJ
  refine ⟨fun p hp => hdeck p (hsub hp),
    fun p hp q hq => hinj p (hsub hp) q (hsub hq), ?_⟩
  intro U hU hU_deck
  have hU' : IsOpen (U ∩ axialTube c' X.m s) := hU.inter (isOpen_axialTube c' X.m s)
  have hU'_deck : ∀ p ∈ U ∩ axialTube c' X.m s, kind.deck p ∈ U ∩ axialTube c' X.m s :=
    fun p ⟨hpU, hpT⟩ => ⟨hU_deck p hpU, axialTube_deck_invariant kind c' X.m s hpT⟩
  have heq : (U ∩ axialTube c' X.m s) ∩ axialTube c X.m s = U ∩ axialTube c' X.m s := by
    ext p
    exact ⟨fun ⟨hp, _⟩ => hp, fun ⟨hpU, hpT⟩ => ⟨⟨hpU, hpT⟩, hsub hpT⟩⟩
  rw [← heq]
  exact hopen (U ∩ axialTube c' X.m s) hU' hU'_deck

lemma isQuotientTubeEmbedding_unique_kind {M : Type*} [TopologicalSpace M]
    {X : CylinderExponents} {F : ℝ → Cylinder → M} {J c : ℝ}
    {kind₁ kind₂ : CylinderType}
    (hcJ : 0 < c * J ^ X.m)
    (h₁ : IsQuotientTubeEmbedding X F J c kind₁)
    (h₂ : IsQuotientTubeEmbedding X F J c kind₂) :
    kind₁ = kind₂ := by
  let q0vec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  have hq0_mem : q0vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [q0vec, Fin.sum_univ_three]
  let q0 : CylinderSphere := ⟨q0vec, hq0_mem⟩
  have hq0_ne : -q0 ≠ q0 := by
    intro hneg
    have hcoord := congrArg (fun v : CylinderSphere => (v : EuclideanSpace ℝ (Fin 3)) 0) hneg
    have hneg0 : (↑(-q0) : EuclideanSpace ℝ (Fin 3)) 0 =
        -((q0 : EuclideanSpace ℝ (Fin 3)) 0) := rfl
    have h1 : (q0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
    linarith
  let x : ℝ := (c * J ^ X.m) / 2
  have hx_pos : 0 < x := half_pos hcJ
  have hx_lt : x < c * J ^ X.m := half_lt_self hcJ
  have hp0_mem : (q0, (0 : ℝ)) ∈ axialTube c X.m J := by
    simpa [axialTube, axial] using hcJ
  have hpx_mem : (q0, x) ∈ axialTube c X.m J := by
    simpa [axialTube, axial, abs_of_pos hx_pos] using hx_lt
  obtain ⟨hdeck₁, hinj₁, _⟩ := h₁ J le_rfl
  obtain ⟨hdeck₂, hinj₂, _⟩ := h₂ J le_rfl
  cases kind₁ <;> cases kind₂
  · rfl
  · have hEq : F J (projectiveMap (q0, 0)) = F J (q0, 0) := hdeck₂ (q0, 0) hp0_mem
    have hmem : projectiveMap (q0, (0 : ℝ)) ∈ axialTube c X.m J :=
      axialTube_deck_invariant .projective c X.m J hp0_mem
    rcases (hinj₁ (projectiveMap (q0, 0)) hmem (q0, 0) hp0_mem).mp hEq with h | h
    · exact absurd (congrArg Prod.fst h) hq0_ne
    · exact absurd (congrArg Prod.fst h) hq0_ne
  · have hEq : F J (reflectedMap (q0, 0)) = F J (q0, 0) := hdeck₂ (q0, 0) hp0_mem
    have hmem : reflectedMap (q0, (0 : ℝ)) ∈ axialTube c X.m J :=
      axialTube_deck_invariant .reflected c X.m J hp0_mem
    rcases (hinj₁ (reflectedMap (q0, 0)) hmem (q0, 0) hp0_mem).mp hEq with h | h
    · exact absurd (congrArg Prod.fst h) hq0_ne
    · exact absurd (congrArg Prod.fst h) hq0_ne
  · have hEq : F J (projectiveMap (q0, 0)) = F J (q0, 0) := hdeck₁ (q0, 0) hp0_mem
    have hmem : projectiveMap (q0, (0 : ℝ)) ∈ axialTube c X.m J :=
      axialTube_deck_invariant .projective c X.m J hp0_mem
    rcases (hinj₂ (projectiveMap (q0, 0)) hmem (q0, 0) hp0_mem).mp hEq with h | h
    · exact absurd (congrArg Prod.fst h) hq0_ne
    · exact absurd (congrArg Prod.fst h) hq0_ne
  · rfl
  · have hEq : F J (projectiveMap (q0, x)) = F J (q0, x) := hdeck₁ (q0, x) hpx_mem
    have hmem : projectiveMap (q0, x) ∈ axialTube c X.m J :=
      axialTube_deck_invariant .projective c X.m J hpx_mem
    rcases (hinj₂ (projectiveMap (q0, x)) hmem (q0, x) hpx_mem).mp hEq with h | h
    · exact absurd (congrArg Prod.fst h) hq0_ne
    · have hxneg : x = -x := congrArg Prod.snd h
      linarith
  · have hEq : F J (reflectedMap (q0, 0)) = F J (q0, 0) := hdeck₁ (q0, 0) hp0_mem
    have hmem : reflectedMap (q0, (0 : ℝ)) ∈ axialTube c X.m J :=
      axialTube_deck_invariant .reflected c X.m J hp0_mem
    rcases (hinj₂ (reflectedMap (q0, 0)) hmem (q0, 0) hp0_mem).mp hEq with h | h
    · exact absurd (congrArg Prod.fst h) hq0_ne
    · exact absurd (congrArg Prod.fst h) hq0_ne
  · have hEq : F J (projectiveMap (q0, x)) = F J (q0, x) := hdeck₂ (q0, x) hpx_mem
    have hmem : projectiveMap (q0, x) ∈ axialTube c X.m J :=
      axialTube_deck_invariant .projective c X.m J hpx_mem
    rcases (hinj₁ (projectiveMap (q0, x)) hmem (q0, x) hpx_mem).mp hEq with h | h
    · exact absurd (congrArg Prod.fst h) hq0_ne
    · have hxneg : x = -x := congrArg Prod.snd h
      linarith
  · rfl
/-! ## Fast endpoints, rescaled metrics, and chart estimates -/

/-! ## The manifold context of a closed three-manifold -/

section ManifoldContext

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [I.Boundaryless]

local instance markingLocalInst1 : MeasurableSpace M := borel M

local instance markingLocalInst2 : BorelSpace M := ⟨rfl⟩

/-- The entropy deficit `D_z(s) = Θ_z - W_z(e^{-s})` has finite exponential order, i.e.
`D(s) = O_N(s^{-N})` for every `N > 0` (`paper/generic-type-i.tex`, lines 14569 and 11569). -/
def HasFastEntropyDecay {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) : Prop :=
  HasFiniteExponentialDecay (fun s : ℝ => entropyDeficit z s)

/-- The rescaled time `t_s = 1 - e^{-s}` of the flow of lifespan one
(`paper/generic-type-i.tex`, lines 15116 and 16400). -/
def rescaledTime (s : ℝ) : ℝ := 1 - Real.exp (-s)

lemma rescaledTime_mem_Ico {s : ℝ} (hs : 0 ≤ s) : rescaledTime s ∈ Set.Ico (0 : ℝ) 1 := by
  constructor
  · have h : Real.exp (-s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    simp only [rescaledTime]
    linarith
  · have h : 0 < Real.exp (-s) := Real.exp_pos _
    simp only [rescaledTime]
    linarith

/-- A point `o` is an `H₃`-center of the terminal kernel `z` at time `t` if its second moment
against the terminal measure is at most `H₃ (T - t)`
(`paper/generic-type-i.tex`, line 1122: `∫ d_{g(s)}(p,y)^2 dν(y) ≤ H₃ τ`). -/
def IsH3Center {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) (t : ℝ) (o : M) : Prop :=
  ∫ y, (riemannianEDistOf (S.base.metric t) o y).toReal ^ 2 ∂(z.measureVal t : Measure M)
    ≤ H3Const * (T - t)

/-- The rescaled metric `g^{[s]} = e^s g(t_s)` in the original manifold
(`paper/generic-type-i.tex`, lines 15117 and 16630). -/
def rescaledMetric (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    SmoothRiemannianMetric I M :=
  scaleMetric (Real.exp s) (Real.exp_pos s) (g (rescaledTime s))

/-- The rescaled ball `B_{g^{[s]}}(o, s^{m+1})` of \eqref{eq:marked-intrinsic-balls}
(`paper/generic-type-i.tex`, line 15125). -/
def rescaledBall (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) (o : M) (m : ℕ) : Set M :=
  {x : M | riemannianEDistOf (rescaledMetric g s) x o < ENNReal.ofReal (s ^ (m + 1))}

/-- The chart metric `Q_s = e^s F_s^* g(t_s)` of \eqref{eq:proper-fast-coherent}
(`paper/generic-type-i.tex`, line 9520), obtained by pulling the rescaled metric back along the
chart. -/
def chartPullback (g : ℝ → SmoothRiemannianMetric I M) (F : Cylinder → M)
    (hF : ContMDiff CylinderModel I ∞ F)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel I F p)) (s : ℝ) :
    SmoothRiemannianMetric CylinderModel Cylinder :=
  Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞)
    (rescaledMetric g s) F hF hinj le_rfl (by rw [ENat.coe_top_add_one])

/-- `V_s = (dF_s)^{-1} ∂_s F_s`: the chart velocity equation `∂_s F_s = dF_s V_s` of
`paper/generic-type-i.tex`, line 9520, as the Fréchet derivative of `s' ↦ F_{s'}(p)`. -/
def ChartVelocityEq (F : ℝ → Cylinder → M) (s : ℝ) (p : Cylinder)
    (v : TangentSpace CylinderModel p) : Prop :=
  HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s' => F s' p) s
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (mfderiv (I := CylinderModel) (I' := I) (F s) p v))

/-- The square of the gradient norm `|dq|_{g^{[s]}}^2` of the normalized scalar curvature
`q_s = τ R` in \eqref{eq:marked-intrinsic-balls} (`paper/generic-type-i.tex`, line 15121). -/
def gradNormSq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : ℝ :=
  g.inner x (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f x)
    (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f x)

/-- The chart estimates \eqref{eq:proper-fast-coherent} of `prop:coherent-growing-charts`
(`paper/generic-type-i.tex`, lines 9521--9524), condition (M1) of the Marking Definition: on
the tube `{|x| < c s^m}` for `s ≥ J`,
* the metric error `‖Q_s - ḡ‖_{C^k} ≤ C s^{-P}`,
* the velocity error `‖Z_s‖_{C^{k-1}} ≤ C s^{-P}`, measured through the metrically dual one-form
  `Z_s^♭` (the covariant derivative of a one-form costs two slots, so `k - 1` here is the
  manuscript's `C^{k-1}` bound on `Z_s`; see `oneFormCNorm`),
* the full duality `Z_s^♭(v) = ḡ(Z_s, v)` for every tangent vector `v`,
* the chart velocity equation `∂_s F_s = dF_s V_s` with `V_s = -x/2 ∂_x + Z_s`. -/
def FastChartBounds (X : CylinderExponents)
    (g : ℝ → SmoothRiemannianMetric I M) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel I ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel I (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J c C : ℝ) : Prop :=
  (∀ s : ℝ, J ≤ s → 0 < c * s ^ X.m) ∧
  (∀ s : ℝ, J ≤ s → ∀ (p : Cylinder) (v : TangentSpace CylinderModel p),
    (Zform s p) (fun _ => v) = cylinderMetric.inner p (Zvec s p) v) ∧
  (∀ s : ℝ, J ≤ s →
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube c X.m s) X.k (chartPullback (I := I) (M := M) g (F s) (hF s) (hinj s) s)
      cylinderMetric cylinderMetric ≤ C * s ^ (-X.P)) ∧
  (∀ s : ℝ, J ≤ s →
    oneFormCNormSupOn (axialTube c X.m s) (X.k - 1) (Zform s) ≤ C * s ^ (-X.P)) ∧
  (∀ s : ℝ, J ≤ s → ∀ p : Cylinder, p ∈ axialTube c X.m s →
    ChartVelocityEq (I := I) F s p (dilationVec p + Zvec s p))

/-- Joint spacetime smoothness of a cylindrical chart family `F : ℝ → Cylinder → M` on a
spacetime subset `U ⊆ ℝ × Cylinder` (`paper/generic-type-i.tex:9517, 15237`). -/
def ChartFamilySmoothOn (F : ℝ → Cylinder → M) (U : Set (ℝ × Cylinder)) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod CylinderModel) I ∞ (fun p : ℝ × Cylinder => F p.1 p.2) U

/-- Local joint spacetime smoothness of `F` on an open neighborhood of the certified late
spacetime tube `{(s, q) | J ≤ s ∧ q ∈ axialTube c X.m s}` (`paper/generic-type-i.tex:15237`). -/
def HasJointChartSmoothness (X : CylinderExponents) (F : ℝ → Cylinder → M) (J c : ℝ) : Prop :=
  ∃ U : Set (ℝ × Cylinder), IsOpen U ∧
    {p : ℝ × Cylinder | J ≤ p.1 ∧ p.2 ∈ axialTube c X.m p.1} ⊆ U ∧
    ChartFamilySmoothOn (I := I) F U

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [IsManifold I ∞ M] [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- Monotonicity of `HasJointChartSmoothness` under enlarging onset `J ≤ J'` (with `0 ≤ J'`)
and shrinking tube radius `c' ≤ c`. -/
lemma hasJointChartSmoothness_mono {X : CylinderExponents} {F : ℝ → Cylinder → M}
    {J J' c c' : ℝ} (hJ : J ≤ J') (hJ'_nn : 0 ≤ J') (hc' : c' ≤ c)
    (h : HasJointChartSmoothness (I := I) X F J c) :
    HasJointChartSmoothness (I := I) X F J' c' := by
  obtain ⟨U, hU_open, hU_sub, hU_sm⟩ := h
  refine ⟨U, hU_open, fun p hp => hU_sub ⟨hJ.trans hp.1, ?_⟩, hU_sm⟩
  have hsnn : 0 ≤ p.1 := hJ'_nn.trans hp.1
  have htube : |axial p.2| < c' * p.1 ^ X.m := hp.2
  exact lt_of_lt_of_le htube (mul_le_mul_of_nonneg_right hc' (pow_nonneg hsnn _))

/-- The maximum sectional curvature at a point, as the supremum over orthonormal pairs
(`paper/generic-type-i.tex`, line 15130: `max sec`). -/
def maxSectionalCurvatureAt (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  sSup {r : ℝ | ∃ v w : TangentSpace I x,
    g.inner x v v = 1 ∧ g.inner x w w = 1 ∧ g.inner x v w = 0 ∧
      r = DifferentialGeometry.Geometry.Riemannian.sectionalCurvature (I := I) g x v w}

end ManifoldContext
/-! ## Conditions (M2), (M3), (M5) of the Marking Definition -/

section WitnessData

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [I.Boundaryless]

local instance markingLocalInst3 : MeasurableSpace M := borel M

local instance markingLocalInst4 : BorelSpace M := ⟨rfl⟩

/-- The scalar-curvature part of condition (M2), \eqref{eq:marked-intrinsic-balls}
(`paper/generic-type-i.tex`, lines 15119--15127): for every `H₃`-center `o` and every `s ≥ J`,
on the rescaled ball of radius `s^{m+1}` about `o`, the normalized scalar curvature `τ R`, its
gradient and the material derivative `τ² ∂_t R` are within `C e^{-β s}` of `1`. -/
def IntrinsicScalarBounds (X : CylinderExponents)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (J C : ℝ) : Prop :=
  ∀ s : ℝ, J ≤ s → ∀ o : M, IsH3Center z (rescaledTime s) o →
    ∀ x ∈ rescaledBall (fun t => S.base.metric t) s o X.m,
      |Real.exp (-s) * metricScalarAt (I := I) (M := M) (S.base.metric (rescaledTime s)) x - 1|
          + Real.sqrt (gradNormSq (rescaledMetric (fun t => S.base.metric t) s)
              (fun y => Real.exp (-s) *
                metricScalarAt (I := I) (M := M) (S.base.metric (rescaledTime s)) y) x)
          + |Real.exp (-2 * s) * deriv (fun t : ℝ =>
              metricScalarAt (I := I) (M := M) (S.base.metric t) x) (rescaledTime s) - 1|
        ≤ C * Real.exp (-(X.beta * s))

/-- The transverse part of condition (M2), the display after \eqref{eq:marked-intrinsic-balls}
(`paper/generic-type-i.tex`, lines 15129--15135): `|2τ max sec - 1| + τ^{3/2}|∇Ric| +
τ²|∇²Ric| ≤ C e^{-β s}` on the rescaled balls. The curvature jets are DG's `curvDerivNorm 1`
and `curvDerivNorm 2`, which dominate `|∇Ric|` and `|∇²Ric|` up to a constant absorbed in the
marking constant. -/
def IntrinsicCurvatureBounds (X : CylinderExponents)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (J C : ℝ) : Prop :=
  ∀ s : ℝ, J ≤ s → ∀ o : M, IsH3Center z (rescaledTime s) o →
    ∀ x ∈ rescaledBall (fun t => S.base.metric t) s o X.m,
      |2 * Real.exp (-s) * maxSectionalCurvatureAt
          (S.base.metric (rescaledTime s)) x - 1|
        + Real.exp (-(3 * s / 2)) *
          CheegerGromovCompactness.curvDerivNorm (I := I) (M := M) 1
            (S.base.metric (rescaledTime s)) x
        + Real.exp (-(2 * s)) *
          CheegerGromovCompactness.curvDerivNorm (I := I) (M := M) 2
            (S.base.metric (rescaledTime s)) x
        ≤ C * Real.exp (-(X.beta * s))

/-- The center-distance part of condition (M2) (`paper/generic-type-i.tex`, lines 15123--15124):
every `H₃`-center is within `C₀` of the image of the central section of the chart. -/
def IntrinsicCenterBounds (F : ℝ → Cylinder → M)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (J C₀ : ℝ) : Prop :=
  ∀ s : ℝ, J ≤ s → ∀ o : M, IsH3Center z (rescaledTime s) o →
    ∃ q : Cylinder, q ∈ centralSection ∧
      (riemannianEDistOf (rescaledMetric (fun t => S.base.metric t) s) o (F s q)).toReal ≤ C₀

/-- Condition (M2) of the Marking Definition (`paper/generic-type-i.tex`, lines 15243--15245). -/
def IntrinsicChartBounds (X : CylinderExponents) (F : ℝ → Cylinder → M)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (J C₀ C : ℝ) : Prop :=
  IntrinsicCenterBounds F S K z J C₀ ∧
  IntrinsicScalarBounds X S K z J C ∧
  IntrinsicCurvatureBounds X S K z J C

/-- The two linear functionals `𝓣_b` and `Λ_b` attached to a chart
(`paper/generic-type-i.tex`, lines 13183 and 15244), pinned by the normalization identities of
`prop:proper-early-seed` (line 13230): `𝓣_b(g(0)) = T`, `𝓣_b(2 Ric(g(0))) = 1`,
`Λ_b(g(0)) = Λ_b(2 Ric(g(0))) = 0`, and both vanish on Lie derivatives `𝓛_Y g(0)`. -/
structure ChartFunctionals (I : ModelWithCorners ℝ E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The time-translation functional `𝓣_b`. -/
  time : SymmTensor02Field I M →ₗ[ℝ] ℝ
  /-- The axial-shape functional `Λ_b`. -/
  shape : SymmTensor02Field I M →ₗ[ℝ] ℝ
  /-- The reflected `dx²` coefficient functional `c_b`
  (`paper/generic-type-i.tex:13308, 15489`), zero on non-reflected axes. -/
  reflectedCoeff : SymmTensor02Field I M →ₗ[ℝ] ℝ


/-- A functional is bounded by `C` in the fixed background `C⁰` norm, condition (M5) of the
Marking Definition (`paper/generic-type-i.tex`, line 15256). -/
def FunctionalBoundedBy (gRef : SmoothRiemannianMetric I M)
    (f : SymmTensor02Field I M →ₗ[ℝ] ℝ) (C : ℝ) : Prop :=
  ∀ A : SymmTensor02Field I M,
    |f A| ≤ C * sSup {r : ℝ | ∃ x : M,
      r = CheegerGromovCompactness.tensor02CovDerivNormWith (I := I) 0
        A.toTensor0SField gRef gRef x}

end WitnessData
/-! ## Mod-two homology and plane classes -/

/-- The coefficient module `F₂` for singular homology. -/
noncomputable def modTwoCoeff : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))

/-- Singular homology with coefficients in `F₂` (`paper/generic-type-i.tex`, line 14735:
classes in `H₁(P; F₂)` and `H₂(Y; F₂)`), as a genuine `F₂`-vector space: the homology of the
singular chain complex with coefficients in `ModuleCat (ZMod 2)`. -/
noncomputable abbrev ModTwoHomology (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} (ZMod 2) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj modTwoCoeff).obj
    (TopCat.of X)

/-- The underlying type of `H_n(X; F₂)`; its elements are the mod-two classes. -/
abbrev ModTwoClass (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  (ModTwoHomology X n : Type u)

/-- The map `i_* : H_n(P; F₂) → H_n(X; F₂)` induced by the inclusion of a subspace
(`paper/generic-type-i.tex`, line 14735: `i_* : H₁(P; F₂) → H₁(Y; F₂)`). -/
noncomputable abbrev ModTwoHomologyMap {X : Type u} [TopologicalSpace X] (P : Set X) (n : ℕ) :
    ModTwoHomology ↥P n ⟶ ModTwoHomology X n :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj modTwoCoeff).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-! ## The material central surface, transverse arcs, and plane classes -/

section Material

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [I.Boundaryless]

/-- Evaluation of a `0`-ary smooth tensor field, i.e. of a smooth function. -/
noncomputable def tensor0Fun (f : SphereTensor 0) : CylinderSphere → ℝ :=
  fun q => (f q) (fun i => Fin.elim0 i)

/-- The material points of `lem:free-material-graph` (`paper/generic-type-i.tex`, lines
14600--14605, 15237): the points `p ∈ M` whose trajectories stay in the certified chart tube
`axialTube cstar X.m s` (`{|x| < c_* s^m}`) for the entire late tail `s ≥ J`.  This depends only
on the chart values `F s q` for `s ≥ J` and `q ∈ axialTube cstar X.m s`. -/
def IsMaterialPoint (X : CylinderExponents) (F : ℝ → Cylinder → M)
    (J cstar : ℝ) (p : M) : Prop :=
  ∀ s : ℝ, J ≤ s → ∃ q ∈ axialTube cstar X.m s, F s q = p

/-- The material central surface `Σ_z` (`paper/generic-type-i.tex`, lines 14600 and 14630)
for the certified late-tail chart family `(F_s)_{s ≥ J}` on `axialTube cstar X.m s`. -/
def materialSurface (X : CylinderExponents) (F : ℝ → Cylinder → M)
    (J cstar : ℝ) : Set M :=
  {p : M | IsMaterialPoint X F J cstar p}

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] in
/-- Changing a chart family before the onset `J` or outside the certified tube
`axialTube cstar X.m s` leaves `IsMaterialPoint` unchanged. -/
theorem isMaterialPoint_congr_on_certified_tube
    (X : CylinderExponents) (F F' : ℝ → Cylinder → M) (J cstar : ℝ)
    (hEq : ∀ s : ℝ, J ≤ s → ∀ q ∈ axialTube cstar X.m s, F s q = F' s q) (p : M) :
    IsMaterialPoint X F J cstar p ↔ IsMaterialPoint X F' J cstar p := by
  constructor
  · intro h s hs
    obtain ⟨q, hq_tube, hFq⟩ := h s hs
    exact ⟨q, hq_tube, (hEq s hs q hq_tube).symm.trans hFq⟩
  · intro h s hs
    obtain ⟨q, hq_tube, hFq⟩ := h s hs
    exact ⟨q, hq_tube, (hEq s hs q hq_tube).trans hFq⟩

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] in
/-- Changing a chart family before the onset `J` or outside the certified tube
`axialTube cstar X.m s` leaves `materialSurface` unchanged. -/
theorem materialSurface_congr_on_certified_tube
    (X : CylinderExponents) (F F' : ℝ → Cylinder → M) (J cstar : ℝ)
    (hEq : ∀ s : ℝ, J ≤ s → ∀ q ∈ axialTube cstar X.m s, F s q = F' s q) :
    materialSurface X F J cstar = materialSurface X F' J cstar := by
  ext p
  exact isMaterialPoint_congr_on_certified_tube X F F' J cstar hEq p

/-- The material surface is a graph `x = φ_s(ω)` in the certified chart at time `s ≥ J`
(`paper/generic-type-i.tex`, lines 14607--14610, 15237): for every `s ≥ J`, the graph lies in
`axialTube cstar X.m s`, every point of the graph is a material point, and every material point
represented in `axialTube cstar X.m s` has axial coordinate within `C s^{-P}` of the graph. -/
def IsMaterialGraph (X : CylinderExponents) (F : ℝ → Cylinder → M)
    (J cstar : ℝ) (φ : ℝ → SphereTensor 0) (C : ℝ) : Prop :=
  (∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
    (q, tensor0Fun (φ s) q) ∈ axialTube cstar X.m s ∧
    F s (q, tensor0Fun (φ s) q) ∈ materialSurface X F J cstar) ∧
  (∀ s : ℝ, J ≤ s → ∀ p : M, p ∈ materialSurface X F J cstar →
    ∀ q ∈ axialTube cstar X.m s, F s q = p →
      |axial q - tensor0Fun (φ s) q.1| ≤ C * s ^ (-X.P))

/-- The `C^2` graph bound `‖φ_s‖_{C^2} ≤ C s^{-P}` of `lem:free-material-graph` on the late tail
`s ≥ J` (`paper/generic-type-i.tex`, line 14612, 15238). -/
def GraphC2Bound (X : CylinderExponents) (J : ℝ)
    (φ : ℝ → SphereTensor 0) (C : ℝ) : Prop :=
  ∀ s : ℝ, J ≤ s → sphereCNormSup 2 (φ s) ≤ C * s ^ (-X.P)

lemma graphC2Bound_mono {X : CylinderExponents} {J J' C C' : ℝ}
    {φ : ℝ → SphereTensor 0} (hJ : J ≤ J') (hJ' : 0 < J') (hC : C ≤ C')
    (h : GraphC2Bound X J φ C) : GraphC2Bound X J' φ C' := by
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le hJ' hs
  exact (h s (hJ.trans hs)).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hs_pos.le _))

/-- The forced-axis estimate \eqref{eq:proper-forced-axis}
(`paper/generic-type-i.tex`, lines 14690--14723, 15237): for every path `z` staying in the
certified late-tail chart tube `axialTube cstar X.m v` (`J ≤ u ≤ v ≤ s`, with no caller-chosen
radius inflation) and following the **full** velocity equation `z' = -V_s(z) + E(s)` with forcing
continuous on the interval `[u, s]`, the axial graph coordinate `r_s = x - φ_s(ω)` satisfies
`e^{-s/2}|r_s(z_s)| ≤ C e^{-u/2}|r_u(z_u)| + C ∫_u^s e^{-v/2}|E(v)| dv`.
The error `E` is a full tangent vector along the path, not only its axial component, so the
angular part of the velocity equation is retained, and continuity of `E` is required only on
`Set.Icc u s` (never globally on `ℝ`). -/
def ForcedAxisBound (X : CylinderExponents) (J cstar : ℝ)
    (V : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (φ : ℝ → SphereTensor 0) (C : ℝ) : Prop :=
  ∀ (z : ℝ → Cylinder) (E : (v : ℝ) → TangentSpace CylinderModel (z v))
    (u s : ℝ), J ≤ u → u ≤ s →
    (∀ v ∈ Set.Icc u s, z v ∈ axialTube cstar X.m v) →
    (∀ v ∈ Set.Icc u s, HasMFDerivAt 𝓘(ℝ, ℝ) CylinderModel z v
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-(V v (z v)) + E v))) →
    ContinuousOn (fun v : ℝ => tangentAxial (E v)) (Set.Icc u s) →
    ContinuousOn (fun v : ℝ => tangentNorm (E v)) (Set.Icc u s) →
    Real.exp (-(s / 2)) * |axial (z s) - tensor0Fun (φ s) (z s).1| ≤
      C * Real.exp (-(u / 2)) * |axial (z u) - tensor0Fun (φ u) (z u).1|
        + C * ∫ v in Set.Ioc u s, Real.exp (-(v / 2)) * tangentNorm (E v)

lemma forcedAxisBound_mono {X : CylinderExponents} {J J' cstar C C' : ℝ}
    {V : ℝ → (p : Cylinder) → TangentSpace CylinderModel p}
    {φ : ℝ → SphereTensor 0} (hJ : J ≤ J') (hC : C ≤ C')
    (h : ForcedAxisBound X J cstar V φ C) : ForcedAxisBound X J' cstar V φ C' := by
  intro z E u s hu hus htube hderiv hax hnorm
  have h1 := h z E u s (hJ.trans hu) hus htube hderiv hax hnorm
  have hterm1 : 0 ≤ Real.exp (-(u / 2)) * |axial (z u) - tensor0Fun (φ u) (z u).1| :=
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hterm2 : 0 ≤ ∫ v in Set.Ioc u s, Real.exp (-(v / 2)) * tangentNorm (E v) :=
    MeasureTheory.integral_nonneg fun v =>
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hle1 : C * Real.exp (-(u / 2)) * |axial (z u) - tensor0Fun (φ u) (z u).1| ≤
      C' * Real.exp (-(u / 2)) * |axial (z u) - tensor0Fun (φ u) (z u).1| := by
    rw [mul_assoc C, mul_assoc C']
    exact mul_le_mul_of_nonneg_right hC hterm1
  have hle2 : C * ∫ v in Set.Ioc u s, Real.exp (-(v / 2)) * tangentNorm (E v) ≤
      C' * ∫ v in Set.Ioc u s, Real.exp (-(v / 2)) * tangentNorm (E v) :=
    mul_le_mul_of_nonneg_right hC hterm2
  linarith

/-- The scalar-equation coefficient bound of `lem:free-material-graph` and (M1)
(`paper/generic-type-i.tex:14710--14715, 15241--15244`): on the certified tube
`axialTube cstar X.m s` (`s ≥ J`), the Lipschitz variation of the axial and spherical
velocity errors `Zvec` relative to the material graph `φ_s` is bounded by
`C * s ^ (-X.P) * |axial q - φ_s(q.1)|`. -/
def ScalarCoeffBound (X : CylinderExponents) (J cstar : ℝ)
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (φ : ℝ → SphereTensor 0) (C : ℝ) : Prop :=
  ∀ s : ℝ, J ≤ s → ∀ q ∈ axialTube cstar X.m s,
    |tangentAxial (Zvec s q) - tangentAxial (Zvec s (q.1, tensor0Fun (φ s) q.1))| +
      |show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (tensor0Fun (φ s)) q.1
        ((Zvec s q).1 - (Zvec s (q.1, tensor0Fun (φ s) q.1)).1)| ≤
      C * s ^ (-X.P) * |axial q - tensor0Fun (φ s) q.1|

/-- Monotonicity of `ScalarCoeffBound` in onset `J ≤ J'`, tube radius `cstar' ≤ cstar`, and
constant `C ≤ C'` (`paper/generic-type-i.tex:15274--15280`). -/
theorem scalarCoeffBound_mono {X : CylinderExponents} {J J' cstar cstar' C C' : ℝ}
    {Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p}
    {φ : ℝ → SphereTensor 0}
    (hJ : J ≤ J') (hJ_pos : 0 < J') (hc : cstar' ≤ cstar) (hC : C ≤ C')
    (h : ScalarCoeffBound X J cstar Zvec φ C) :
    ScalarCoeffBound X J' cstar' Zvec φ C' := by
  intro s hs q hq
  have hs_pos : 0 < s := lt_of_lt_of_le hJ_pos hs
  have hq' : q ∈ axialTube cstar X.m s := by
    change |axial q| < cstar * s ^ X.m
    have hpow : 0 ≤ s ^ X.m := pow_nonneg hs_pos.le X.m
    exact lt_of_lt_of_le hq (mul_le_mul_of_nonneg_right hc hpow)
  have h1 := h s (hJ.trans hs) q hq'
  have hfac : 0 ≤ s ^ (-X.P) * |axial q - tensor0Fun (φ s) q.1| :=
    mul_nonneg (Real.rpow_nonneg hs_pos.le _) (abs_nonneg _)
  have hle : C * (s ^ (-X.P) * |axial q - tensor0Fun (φ s) q.1|) ≤
      C' * (s ^ (-X.P) * |axial q - tensor0Fun (φ s) q.1|) :=
    mul_le_mul_of_nonneg_right hC hfac
  linarith

/-- A transverse arc on a signed axis (`paper/generic-type-i.tex`, lines 15155--15160 and
15224--15230): a smooth arc with a parameter `y` in a bounded interval, meeting the material
surface transversely in its interior, contained in a closed coordinate box of rational width. -/
structure TransverseArc where
  /-- The parameterised arc in the chart. -/
  curve : ℝ → Cylinder
  /-- The left endpoint of the parameter interval. -/
  paramLo : ℚ
  /-- The right endpoint of the parameter interval. -/
  paramHi : ℚ
  lo_le_hi : paramLo ≤ paramHi
  curve_smooth : ContMDiff 𝓘(ℝ, ℝ) CylinderModel ∞ curve
  /-- The arc meets the central region in its interior. -/
  interior_parameter : ∃ y : ℝ, (paramLo : ℝ) < y ∧ y < (paramHi : ℝ)
  /-- The transverse intersection point with the material surface. -/
  mark : ℝ
  mark_mem : (paramLo : ℝ) ≤ mark ∧ mark ≤ (paramHi : ℝ)
  /-- Transversality: the axial component of the arc velocity does not vanish. -/
  transverse : deriv (fun y : ℝ => axial (curve y)) mark ≠ 0

end Material
/-! ## Fast cylindrical endpoints -/

section FastEndpoint

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold ThreeModel M]

local instance markingLocalInst5 : MeasurableSpace M := borel M

local instance markingLocalInst6 : BorelSpace M := ⟨rfl⟩

/-- The defining data of a coherent cylindrical chart family of a prescribed cylinder type at a
terminal kernel: the chart estimates \eqref{eq:proper-fast-coherent} with a power-law accuracy,
the bounded-distance condition of the central section from every `H₃`-center of the kernel,
global deck invariance, quotient-tube embedding of `F_s` on `{|x| < c s^m}`, and agreement of
`kind` with the Section 5 cylindrical tangent classification
(`paper/generic-type-i.tex`, lines 9514--9524). -/
def HasCoherentChartFamilyData (X : CylinderExponents)
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (F : ℝ → Cylinder → M) (hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J c C C₀ : ℝ) (kind : CylinderType) : Prop :=
  FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform J c C ∧
  HasJointChartSmoothness (I := ThreeModel) X F J c ∧
  IntrinsicCenterBounds F S K z J C₀ ∧
  IntrinsicScalarBounds X S K z J C ∧
  IntrinsicCurvatureBounds X S K z J C ∧
  (∀ (s : ℝ) (p : Cylinder), F s (kind.deck p) = F s p) ∧
  IsQuotientTubeEmbedding X F J c kind ∧
  Sec05RestHasUniqueCylindricalTangent (S := S) (K := K) (T := 1) (hT := one_pos)
    z kind.toCylinderKind

/-- A coherent cylindrical chart family of a prescribed cylinder type at a terminal kernel. -/
def HasCoherentChartFamily (X : CylinderExponents)
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (kind : CylinderType) : Prop :=
  ∃ (F : ℝ → Cylinder → M) (hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J c C C₀ : ℝ),
    HasCoherentChartFamilyData X S K z F hF hinj Zvec Zform J c C C₀ kind

/-- The normalized tangent of the terminal kernel is a *unique* round cylinder up to quotient
and isometry (`paper/generic-type-i.tex`, lines 14566--14568): one of the three cylinder types
admits a coherent chart family, and every cylinder type with a coherent chart family is that
one. The roundness is built into `cylinderMetric`. -/
def FastHasCylindricalTangent (X : CylinderExponents)
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) : Prop :=
  ∃ kind : CylinderType, HasCoherentChartFamily X S K z kind ∧
    ∀ kind' : CylinderType, HasCoherentChartFamily X S K z kind' → kind' = kind

/-- "A fast cylindrical endpoint": a finite-lifespan metric whose normalized flow has a
terminal kernel with a unique round-cylinder normalized tangent and finite-exponential-order
entropy deficit `D(s) = O_N(s^{-N})` (`paper/generic-type-i.tex`, lines 14566--14569). -/
def IsFastCylindricalEndpoint (X : CylinderExponents) (g : Met ThreeModel M) : Prop :=
  maximalTime g.toMetric < ⊤ ∧
    ∃ (T : ℝ) (_hT : 0 < T), maximalTime g.toMetric = ENNReal.ofReal T ∧
      ∃ (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
        (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
        IsClosedRicciFlowHeatKernel S K ∧
        S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr ‹0 < T›) g.toMetric ∧
        HasFastEntropyDecay z ∧ FastHasCylindricalTangent X S K z

end FastEndpoint

/-! ## Chart-tied response functionals (`paper:13290--13302, 15248`) -/

section ChartResponse

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold ThreeModel M]

local instance markingLocalInst5a : MeasurableSpace M := borel M

local instance markingLocalInst6a : BorelSpace M := ⟨rfl⟩

/-- The Ricci tensor of a smooth Riemannian metric as a smooth symmetric `(0,2)`-tensor field. -/
def ricciSymmTensor (g : SmoothRiemannianMetric ThreeModel M) :
    SymmTensor02Field ThreeModel M where
  toTensor0SField := metricRicci (I := ThreeModel) (M := M) g
  symm' x v w := by
    have h1 : (![v, w] : Fin 2 → TangentSpace ThreeModel x) = vec2 v w := by
      funext i; fin_cases i <;> rfl
    have h2 : (![w, v] : Fin 2 → TangentSpace ThreeModel x) = vec2 w v := by
      funext i; fin_cases i <;> rfl
    change (metricRicci (I := ThreeModel) (M := M) g x) ![v, w] =
      (metricRicci (I := ThreeModel) (M := M) g x) ![w, v]
    rw [h1, h2, metricRicci_apply,
      metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    exact ricciTensor_symm g x v w

/-- The axial tensor `dx²` on the model cylinder (`paper/generic-type-i.tex`, line 13198). -/
def cylAxialTensor (y : Cylinder) :
    Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  TensorLieDeriv.mpullbackTensor0S (I := CylinderModel) (M := Cylinder)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (fun y : Cylinder => y.2)
    (fun t => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (euclideanMetric (E := ℝ)) t) y

/-- The spherical profile `e₀ = g_S = ḡ - dx²` on the model cylinder. -/
def cylE0 (y : Cylinder) : Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  Tensor0SBundle.metricTensorField (I := CylinderModel) (M := Cylinder) cylinderMetric y -
    cylAxialTensor y

/-- The signed-axis profile `e₁ = x g_S` (`paper:13198`). -/
def cylE1 (y : Cylinder) : Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  y.2 • cylE0 y

/-- The reflected-axis profile `e₂ = (x² - 2) g_S` (`paper:13198`). -/
def cylE2 (y : Cylinder) : Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  (y.2 ^ 2 - 2) • cylE0 y

/-- The Gaussian `L²` pairing `(A, B) = ∫ ⟨A, B⟩_ḡ dμ̄` of cylinder `(0,2)`-tensors
(`paper:13195--13199`). -/
def cylL2Inner
    (A B : (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y) : ℝ :=
  ∫ y, Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
    (A y) (B y) ∂cylinderGaussianMeasure

/-- The rescaled pullback tensor `K_h(s) = e^s F_s^* h(1 - e^{-s})` along a normalized flow
(`paper:13298`). -/
def cylPullbackTensor
    (h : ℝ → (x : M) → Tensor02At (I := ThreeModel) x) (F : Cylinder → M) (s : ℝ) :
    (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  fun y => Real.exp s •
    (TensorLieDeriv.mpullbackTensor0S (I := CylinderModel) (M := Cylinder)
      (I' := ThreeModel) (M' := M) F (fun x => h (rescaledTime s) x) y)

/-- The time-translation profile `C_s = 2 Ric(Q_s)` (`paper:13199`). -/
def cylRicciProfile (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  fun y => (2 : ℝ) • metricRicci (I := CylinderModel) (M := Cylinder) Q y

/-- The chart time-projection coefficient `A_s(K) = (χ_s K, e₀)/(χ_s C_s, e₀)`
(`paper:13299--13300`). -/
def cylACoeff (Q : SmoothRiemannianMetric CylinderModel Cylinder) (χ : Cylinder → ℝ)
    (K : (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y) : ℝ :=
  cylL2Inner (fun y => χ y • K y) cylE0 /
    cylL2Inner (fun y => χ y • cylRicciProfile Q y) cylE0

/-- The projected tensor `v_s(K) = χ_s K - A_s(K) χ_s C_s` (`paper:13300`). -/
def cylProjV (Q : SmoothRiemannianMetric CylinderModel Cylinder) (χ : Cylinder → ℝ)
    (K : (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y) :
    (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y :=
  let a := cylACoeff Q χ K
  fun y => χ y • K y - a • (χ y • cylRicciProfile Q y)

/-- The mode coefficient `L_kind(v) = (v, e_i)/‖e_i‖²` (`paper:13300--13302`), where
`i = 1` on a signed axis and `i = 2` on a reflected axis. -/
def cylLCoeff (kind : CylinderType)
    (v : (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y) : ℝ :=
  let e : (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y :=
    if kind.isReflected then cylE2 else cylE1
  cylL2Inner v e / cylL2Inner e e

/-- The `dx²`-projection coefficient `(V, dx²) / (dx², dx²)` in Gaussian `L²` on the cylinder
(`paper/generic-type-i.tex:13308`). -/
def cylCCoeff
    (v : (y : Cylinder) → Tensor02At (I := CylinderModel) (M := Cylinder) y) : ℝ :=
  cylL2Inner v cylAxialTensor / cylL2Inner cylAxialTensor cylAxialTensor

/-- The exponential rate `λ` of Section 13: `0` under axial reflection and `1/2` otherwise. -/
def cylLambda (kind : CylinderType) : ℝ :=
  if kind.isReflected then 0 else 1 / 2

/-- A smooth symmetric solution of the Lichnerowicz heat equation `∂_t h = Δ_L h` on `[0, 1) × M`
(`paper/generic-type-i.tex`, line 13205). -/
structure SolvesLichnerowiczHeatOn
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)) where
  h : ℝ → (x : M) → Tensor02At (I := ThreeModel) x
  hField : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := ThreeSpace) (H := ThreeSpace)
    (I := ThreeModel) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  hField_eq : ∀ t : ℝ, t < 1 → ∀ x : M, hField t x = h t x
  symm : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ (x : M) (v w : TangentSpace ThreeModel x),
    h t x (vec2 v w) = h t x (vec2 w v)
  normSq_continuousOn : ContinuousOn
    (fun q : ℝ × M => Tensor0SBundle.normSq0S (I := ThreeModel) (M := M)
      (S.base.metric q.1) q.2 2 (h q.1 q.2))
    (Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set M))
  /-- Joint spacetime smoothness of the coordinate components of `h` on `(0, 1) × M`
  (matching `MetricFamilySmoothOn.frameCompSmooth`). -/
  frameCompSmooth :
    ∀ {Idx : Type} [Fintype Idx]
      (frame : Idx → (x : M) → TangentSpace ThreeModel x) {u : Set M},
      IsLocalFrameOn ThreeModel ThreeSpace (∞ : WithTop ℕ∞) frame u →
      ∀ i j : Idx,
        ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => h p.1 p.2 (vec2 (frame i p.2) (frame j p.2)))
          (Set.Ioo (0 : ℝ) 1 ×ˢ u)
  equation : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ (x : M) (e : Fin 3 → TangentSpace ThreeModel x),
    (∀ i : Fin 3, (S.base.metric t).inner x (e i) (e i) = 1) →
    (∀ i j : Fin 3, i ≠ j → (S.base.metric t).inner x (e i) (e j) = 0) →
    ∀ i j : Fin 3,
      HasDerivAt (fun s : ℝ => h s x (vec2 (e i) (e j)))
        (DifferentialGeometry.RicciFlow.Linearized.brendleLichnerowiczLaplacian
          (fun a b c d : Fin 3 => -metricRm04At (I := ThreeModel) (M := M) (S.base.metric t) x
            (vec4 (e a) (e b) (e c) (e d)))
          (fun a b : Fin 3 => if a = b then 1 else 0)
          (fun a b : Fin 3 => metricRicciAt (I := ThreeModel) (M := M) (S.base.metric t) x
            (vec2 (e a) (e b)))
          (fun a b : Fin 3 => h t x (vec2 (e a) (e b)))
          (fun a b : Fin 3 => h t x (vec2 (e a) (e b)))
          (fun a b : Fin 3 => ∑ k : Fin 3,
            DifferentialGeometry.CheegerGromovCompactness.tensor02CovDeriv
              (I := ThreeModel) (M := M) (hField t) (S.base.metric t) 2 x
              (vec4 (e k) (e k) (e a) (e b))) i j) t

/-- A fixed smooth even axial cutoff profile `η : ℝ → ℝ` (`paper/generic-type-i.tex`,
lines 13191--13193): `η = 1` on `[-1/2, 1/2]` and `supp η ⊂ (-1, 1)`. -/
structure ChartCutoffProfile where
  fn : ℝ → ℝ
  smooth : ContDiff ℝ ∞ fn
  even : ∀ x : ℝ, fn (-x) = fn x
  nonneg : ∀ x : ℝ, 0 ≤ fn x
  le_one : ∀ x : ℝ, fn x ≤ 1
  eq_one_on : ∀ x : ℝ, |x| ≤ 1 / 2 → fn x = 1
  support_in : ∀ x : ℝ, fn x ≠ 0 → |x| < 1

/-- Canonical smooth even axial cutoff profile built from `Real.smoothTransition`. -/
def standardCutoffProfile : ChartCutoffProfile where
  fn := fun x => Real.smoothTransition ((4 - 4 * x ^ 2) / 3)
  smooth := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const 3)
  even x := by simp
  nonneg x := Real.smoothTransition.nonneg _
  le_one x := Real.smoothTransition.le_one _
  eq_one_on x hx := by
    have hxsq : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hge : (1 : ℝ) ≤ (4 - 4 * x ^ 2) / 3 := by linarith
    exact Real.smoothTransition.one_of_one_le hge
  support_in x hne := by
    by_contra hnot
    rw [not_lt] at hnot
    have hxsq : (1 : ℝ) ≤ x ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ zero_le_one hnot 2
      simpa [sq_abs] using h1
    have hle : (4 - 4 * x ^ 2) / 3 ≤ 0 := by linarith
    exact hne (Real.smoothTransition.zero_of_nonpos hle)

/-- The scaled cutoff `χ_s(y) = η(y.2 / (c s^m))` on `Cylinder`. -/
def ChartCutoffProfile.scaled (η : ChartCutoffProfile) (X : CylinderExponents)
    (c s : ℝ) (y : Cylinder) : ℝ :=
  if 0 < c * s ^ X.m then η.fn (y.2 / (c * s ^ X.m)) else 0

lemma ChartCutoffProfile.scaled_smooth (η : ChartCutoffProfile) (X : CylinderExponents)
    (c s : ℝ) : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ (η.scaled X c s) := by
  by_cases hR : 0 < c * s ^ X.m
  · have hfun : η.scaled X c s = fun y : Cylinder => η.fn (y.2 / (c * s ^ X.m)) := by
      funext y
      simp [ChartCutoffProfile.scaled, hR]
    rw [hfun]
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => η.fn (t / (c * s ^ X.m))) :=
      η.smooth.contMDiff.comp (contDiff_id.div_const (c * s ^ X.m)).contMDiff
    exact hsm.comp (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))
  · have hfun : η.scaled X c s = fun _ : Cylinder => (0 : ℝ) := by
      funext y
      simp [ChartCutoffProfile.scaled, hR]
    rw [hfun]
    exact contMDiff_const

lemma ChartCutoffProfile.scaled_axial (η : ChartCutoffProfile) (X : CylinderExponents)
    (c s : ℝ) (y z : Cylinder) (hyz : y.2 = z.2) :
    η.scaled X c s y = η.scaled X c s z := by
  simp [ChartCutoffProfile.scaled, hyz]

lemma ChartCutoffProfile.scaled_even (η : ChartCutoffProfile) (X : CylinderExponents)
    (c s : ℝ) (y : Cylinder) :
    η.scaled X c s (y.1, -y.2) = η.scaled X c s y := by
  by_cases hR : 0 < c * s ^ X.m
  · simp [ChartCutoffProfile.scaled, hR, neg_div, η.even]
  · simp [ChartCutoffProfile.scaled, hR]

lemma ChartCutoffProfile.scaled_nonneg (η : ChartCutoffProfile) (X : CylinderExponents)
    (c s : ℝ) (y : Cylinder) : 0 ≤ η.scaled X c s y := by
  by_cases hR : 0 < c * s ^ X.m
  · simp [ChartCutoffProfile.scaled, hR, η.nonneg]
  · simp [ChartCutoffProfile.scaled, hR]

lemma ChartCutoffProfile.scaled_le_one (η : ChartCutoffProfile) (X : CylinderExponents)
    (c s : ℝ) (y : Cylinder) : η.scaled X c s y ≤ 1 := by
  by_cases hR : 0 < c * s ^ X.m
  · simp [ChartCutoffProfile.scaled, hR, η.le_one]
  · simp [ChartCutoffProfile.scaled, hR]

lemma ChartCutoffProfile.scaled_support (η : ChartCutoffProfile) (X : CylinderExponents)
    {c s : ℝ} (hR : 0 < c * s ^ X.m) {y : Cylinder} (hy : η.scaled X c s y ≠ 0) :
    y ∈ axialTube c X.m s := by
  simp only [ChartCutoffProfile.scaled, hR, ↓reduceIte] at hy
  have hlt : |y.2 / (c * s ^ X.m)| < 1 := η.support_in _ hy
  rw [abs_div, abs_of_pos hR, div_lt_one hR] at hlt
  exact hlt

lemma ChartCutoffProfile.scaled_eq_one (η : ChartCutoffProfile) (X : CylinderExponents)
    {c s : ℝ} (hR : 0 < c * s ^ X.m) {y : Cylinder}
    (hy : |axial y| ≤ (c / 2) * s ^ X.m) : η.scaled X c s y = 1 := by
  simp only [ChartCutoffProfile.scaled, hR, ↓reduceIte]
  have hy' : |y.2| ≤ (c * s ^ X.m) / 2 := by
    simpa [axial, mul_div_assoc, div_mul_eq_mul_div] using hy
  have hdiv : |y.2 / (c * s ^ X.m)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    linarith
  exact η.eq_one_on _ hdiv

lemma ChartCutoffProfile.scaled_tendsto_one (η : ChartCutoffProfile) (X : CylinderExponents)
    {c : ℝ} (hc : 0 < c) (y : Cylinder) :
    Tendsto (fun s => η.scaled X c s y) atTop (𝓝 1) := by
  have hm : X.m ≠ 0 := by have := X.m_ge_two; omega
  have hpow : Tendsto (fun s : ℝ => c * s ^ X.m) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_pow_atTop hm)
  have hev : ∀ᶠ s : ℝ in atTop, η.scaled X c s y = 1 := by
    filter_upwards [hpow.eventually_gt_atTop 0,
      hpow.eventually_ge_atTop (2 * |y.2|)] with s hs_pos hs_big
    refine η.scaled_eq_one X hs_pos ?_
    change |y.2| ≤ (c / 2) * s ^ X.m
    linarith
  exact tendsto_const_nhds.congr' (hev.mono fun _ hs => hs.symm)

private lemma cylinderMetric_inner_eq (y : Cylinder)
    (v w : TangentSpace CylinderModel y) :
    cylinderMetric.inner y v w = sphereMetric.inner y.1 v.1 w.1 + v.2 * w.2 := by
  have hL : cylinderMetric.inner y v w =
      2 * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v.1 w.1 + v.2 * w.2 := by
    rw [cylinderMetric, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
    rfl
  have hR (a b : TangentSpace (𝓡 2) y.1) :
      sphereMetric.inner y.1 a b =
        2 * (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 a b := by
    rw [sphereMetric, scaleMetric_inner]
  rw [hL, hR v.1 w.1]

private lemma cylAxialTensor_apply (y : Cylinder)
    (u : Fin 2 → TangentSpace CylinderModel y) :
    cylAxialTensor y u = (u 0).2 * (u 1).2 := by
  have hd (v : TangentSpace CylinderModel y) :
      mfderiv CylinderModel 𝓘(ℝ, ℝ) (fun z : Cylinder => z.2) y v = v.2 := by
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd y v = v.2
    rw [mfderiv_snd]
    rfl
  have heuc (a b : ℝ) :
      (euclideanMetric (E := ℝ)).inner y.2
        (show TangentSpace 𝓘(ℝ, ℝ) y.2 from a)
        (show TangentSpace 𝓘(ℝ, ℝ) y.2 from b) = a * b := by
    rw [euclideanMetric_inner]
    change b * a = a * b
    exact mul_comm b a
  change ((euclideanMetric (E := ℝ)).inner y.2)
    (mfderiv CylinderModel 𝓘(ℝ, ℝ) (fun z : Cylinder => z.2) y (u 0))
    (mfderiv CylinderModel 𝓘(ℝ, ℝ) (fun z : Cylinder => z.2) y (u 1)) = (u 0).2 * (u 1).2
  rw [hd (u 0), hd (u 1)]
  exact heuc (u 0).2 (u 1).2

/-- On the exact model cylinder, `2 Ric(ḡ) = g_S = cylE0`. -/
theorem cylRicciProfile_cylinderMetric (y : Cylinder) :
    cylRicciProfile cylinderMetric y = cylE0 y := by
  apply Tensor0SBundle.tensor0SSpace_ext 2 y
  intro u
  have hu : u = vec2 (u 0) (u 1) := by
    funext i
    fin_cases i <;> rfl
  change (2 : ℝ) * metricRicci (I := CylinderModel) (M := Cylinder) cylinderMetric y u =
    Tensor0SBundle.metricTensorField (I := CylinderModel) (M := Cylinder) cylinderMetric y u -
      cylAxialTensor y u
  rw [hu, metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, cylinderMetric,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_roundCylinder]
  have h1 : Tensor0SBundle.metricTensorField (I := CylinderModel) (M := Cylinder)
      (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) y (vec2 (u 0) (u 1)) =
      2 * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 (u 0).1 (u 1).1 +
        (u 0).2 * (u 1).2 := by
    rw [Tensor0SBundle.metricTensorField_apply,
      DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
    rfl
  rw [h1, ← hu, cylAxialTensor_apply]
  norm_num

private lemma cylE0_apply (y : Cylinder) (u : Fin 2 → TangentSpace CylinderModel y) :
    cylE0 y u = sphereMetric.inner y.1 (u 0).1 (u 1).1 := by
  have hu : u = vec2 (u 0) (u 1) := by
    funext i
    fin_cases i <;> rfl
  change Tensor0SBundle.metricTensorField (I := CylinderModel) (M := Cylinder) cylinderMetric y u -
    cylAxialTensor y u = sphereMetric.inner y.1 (u 0).1 (u 1).1
  rw [cylAxialTensor_apply, hu, Tensor0SBundle.metricTensorField_apply, cylinderMetric_inner_eq]
  change sphereMetric.inner y.1 (u 0).1 (u 1).1 + (u 0).2 * (u 1).2 - (u 0).2 * (u 1).2 =
    sphereMetric.inner y.1 (u 0).1 (u 1).1
  ring

/-- Pointwise norm squared of `cylE0` on the model cylinder equals `2`. -/
theorem inner0S_cylE0_cylE0 (y : Cylinder) :
    Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
      (cylE0 y) (cylE0 y) = 2 := by
  obtain ⟨bS, hbS⟩ := Tensor0SBundle.exists_orthonormal_basis
    (I := 𝓡 2) sphereMetric y.1
  let bR : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let bCyl : Module.Basis (Fin (Module.finrank ℝ (TangentSpace (𝓡 2) y.1)) ⊕ Unit) ℝ
      (TangentSpace CylinderModel y) := bS.prod bR
  have hL_fst : ∀ a, (bCyl (Sum.inl a)).1 = bS a := fun a => by
    change ((bS.prod bR) (Sum.inl a)).1 = bS a
    simp
  have hL_snd : ∀ a, (bCyl (Sum.inl a)).2 = 0 := fun a => by
    change ((bS.prod bR) (Sum.inl a)).2 = 0
    simp
  have hR_fst : (bCyl (Sum.inr ())).1 = 0 := by
    change ((bS.prod bR) (Sum.inr ())).1 = 0
    simp
  have hR_snd : (bCyl (Sum.inr ())).2 = 1 := by
    change ((bS.prod bR) (Sum.inr ())).2 = 1
    simp [bR]
  have hzero_l (w : TangentSpace (𝓡 2) y.1) : sphereMetric.inner y.1 0 w = 0 := by
    have hsm : sphereMetric.inner y.1 (0 : TangentSpace (𝓡 2) y.1) w =
        2 * (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 0 w := by
      rw [sphereMetric, scaleMetric_inner]
    rw [hsm, DifferentialGeometry.Geometry.roundMetric_inner, map_zero, inner_zero_left, mul_zero]
  have hzero_r (v : TangentSpace (𝓡 2) y.1) : sphereMetric.inner y.1 v 0 = 0 := by
    have hsm : sphereMetric.inner y.1 v (0 : TangentSpace (𝓡 2) y.1) =
        2 * (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v 0 := by
      rw [sphereMetric, scaleMetric_inner]
    rw [hsm, DifferentialGeometry.Geometry.roundMetric_inner, map_zero, inner_zero_right, mul_zero]
  have hON : ∀ i j, cylinderMetric.inner y (bCyl i) (bCyl j) = if i = j then 1 else 0 := by
    intro i j
    rcases i with a | ⟨⟩ <;> rcases j with b | ⟨⟩
    · simp only [Sum.inl.injEq]
      rw [cylinderMetric_inner_eq, hL_fst, hL_fst, hL_snd, hL_snd, mul_zero, add_zero]
      exact hbS a b
    · rw [cylinderMetric_inner_eq, hL_fst, hL_snd, hR_fst, zero_mul, add_zero]
      exact hzero_r (bS a)
    · rw [cylinderMetric_inner_eq, hL_fst, hL_snd, hR_fst, mul_zero, add_zero]
      exact hzero_l (bS b)
    · simp only [↓reduceIte]
      rw [cylinderMetric_inner_eq, hR_fst, hR_snd]
      change sphereMetric.inner y.1 0 0 + 1 * 1 = 1
      rw [hzero_l 0, zero_add, one_mul]
  have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := CylinderModel)
    cylinderMetric bCyl hON
  rw [Tensor0SBundle.inner0S_two_eq_coord (I := CylinderModel) cylinderMetric y bCyl _ hinv]
  have hterm : ∀ i j,
      (∑ k, ∑ l,
        Tensor0SBundle.identityInvMetric i k * Tensor0SBundle.identityInvMetric j l *
          cylE0 y (fun a : Fin 2 => if a = 0 then bCyl i else bCyl j) *
            cylE0 y (fun a : Fin 2 => if a = 0 then bCyl k else bCyl l)) =
        (cylE0 y (fun a : Fin 2 => if a = 0 then bCyl i else bCyl j)) ^ 2 := by
    intro i j
    dsimp only [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro l _ hjl
        simp [hjl.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hik
      apply Finset.sum_eq_zero
      intro l _
      simp [hik.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hterm]
  rw [Fintype.sum_sum_type]
  have hr : ∀ i,
      (cylE0 y (fun a : Fin 2 => if a = 0 then bCyl i else bCyl (Sum.inr ()))) ^ 2 = 0 := by
    intro i
    rw [cylE0_apply]
    simp only [↓reduceIte, one_ne_zero, hR_fst]
    change (sphereMetric.inner y.1 (bCyl i).1 0) ^ 2 = 0
    rw [hzero_r (bCyl i).1, sq, mul_zero]
  have hl : ∀ b,
      (cylE0 y (fun a : Fin 2 => if a = 0 then bCyl (Sum.inr ()) else bCyl (Sum.inl b))) ^ 2 =
        0 := by
    intro b
    rw [cylE0_apply]
    simp only [↓reduceIte, one_ne_zero, hR_fst, hL_fst]
    change (sphereMetric.inner y.1 0 (bS b)) ^ 2 = 0
    rw [hzero_l (bS b), sq, mul_zero]
  simp only [Fintype.sum_sum_type, hr, hl, add_zero, Finset.sum_const_zero]
  have hleft : ∀ a b,
      (cylE0 y (fun c : Fin 2 =>
        if c = 0 then bCyl (Sum.inl a) else bCyl (Sum.inl b))) ^ 2 =
        if a = b then 1 else 0 := by
    intro a b
    rw [cylE0_apply]
    simp only [↓reduceIte, one_ne_zero]
    rw [hL_fst, hL_fst, hbS a b]
    split_ifs <;> norm_num
  simp_rw [hleft]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- On the exact model cylinder, `‖e₀‖_{L²(dμ̄)}² = 2`. -/
theorem cylL2Inner_cylE0_cylE0 : cylL2Inner cylE0 cylE0 = 2 := by
  unfold cylL2Inner
  simp_rw [inner0S_cylE0_cylE0]
  rw [MeasureTheory.integral_const, cylinderGaussianMeasure_real_univ]
  norm_num

private lemma inner0S_smul_left (g : SmoothRiemannianMetric CylinderModel Cylinder) (y : Cylinder)
    (c : ℝ) (A B : Tensor02At (I := CylinderModel) (M := Cylinder) y) :
    Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) g y 2 (c • A) B =
      c * Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) g y 2 A B := by
  simp [Tensor0SBundle.inner0S, Tensor0SBundle.MetricFiberData.inner, map_smul]

/-- For any fixed cutoff profile `η`, the `cylACoeff` denominator on `cylinderMetric` converges
to `2` (`paper:13195`). -/
theorem cylACoeff_denom_cylinderMetric_tendsto_two (η : ChartCutoffProfile)
    (X : CylinderExponents) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s => cylL2Inner
        (fun y => η.scaled X c s y • cylRicciProfile cylinderMetric y) cylE0)
      atTop (𝓝 2) := by
  have heq : (fun s : ℝ => cylL2Inner
        (fun y => η.scaled X c s y • cylRicciProfile cylinderMetric y) cylE0) =
      fun s : ℝ => ∫ y : Cylinder, 2 * η.scaled X c s y ∂cylinderGaussianMeasure := by
    funext s
    unfold cylL2Inner
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [cylRicciProfile_cylinderMetric, inner0S_smul_left, inner0S_cylE0_cylE0]
    ring
  rw [heq]
  have : IsProbabilityMeasure cylinderGaussianMeasure := ⟨cylinderGaussianMeasure_univ⟩
  have hbound : Integrable (fun _ : Cylinder => (2 : ℝ)) cylinderGaussianMeasure :=
    integrable_const 2
  have hlim : Tendsto (fun s => ∫ y : Cylinder, 2 * η.scaled X c s y ∂cylinderGaussianMeasure)
      atTop (𝓝 (∫ _ : Cylinder, (2 : ℝ) ∂cylinderGaussianMeasure)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
      (Eventually.of_forall fun s =>
        (continuous_const.mul (η.scaled_smooth X c s).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (η.scaled_nonneg X c s y))]
        linarith [η.scaled_le_one X c s y])
      hbound
      (Eventually.of_forall fun y => by
        simpa using (η.scaled_tendsto_one X hc y).const_mul 2)
  have hint2 : ∫ _ : Cylinder, (2 : ℝ) ∂cylinderGaussianMeasure = 2 := by
    rw [MeasureTheory.integral_const, cylinderGaussianMeasure_real_univ]
    norm_num
  rwa [hint2] at hlim

/-- For any fixed cutoff profile `η`, the `cylACoeff` denominator on `cylinderMetric` is
eventually nonzero. -/
theorem cylACoeff_denom_cylinderMetric_eventually_ne_zero (η : ChartCutoffProfile)
    (X : CylinderExponents) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ s in atTop, cylL2Inner
        (fun y => η.scaled X c s y • cylRicciProfile cylinderMetric y) cylE0 ≠ 0 :=
  (cylACoeff_denom_cylinderMetric_tendsto_two η X hc).eventually_ne (by norm_num)

private lemma cylRicciProfile_continuous (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    Continuous (fun y : Cylinder =>
      Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
        (cylRicciProfile Q y) (cylE0 y)) := by
  have hcon : Continuous (fun y : Cylinder =>
      Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
        (((2 : ℝ) • metricRicci (I := CylinderModel) (M := Cylinder) Q) y)
        (((2 : ℝ) • metricRicci (I := CylinderModel) (M := Cylinder) cylinderMetric) y)) :=
    Tensor0SBundle.inner0S_continuous (I := CylinderModel) cylinderMetric
      ((2 : ℝ) • metricRicci (I := CylinderModel) (M := Cylinder) Q)
      ((2 : ℝ) • metricRicci (I := CylinderModel) (M := Cylinder) cylinderMetric)
  refine hcon.congr fun y => ?_
  rw [show ((2 : ℝ) • metricRicci (I := CylinderModel) (M := Cylinder) cylinderMetric) y =
      cylRicciProfile cylinderMetric y from rfl, cylRicciProfile_cylinderMetric]
  rfl

/-- Perturbed-chart denominator convergence: if `⟨2 Ric(Q_s) - e₀, e₀⟩_ḡ → 0` uniformly on
`axialTube c X.m s`, then the `cylACoeff` denominator converges to `2` for any fixed `η`. -/
theorem cylACoeff_denom_tendsto_two_of_ricci_close
    (η : ChartCutoffProfile) (X : CylinderExponents) {c : ℝ} (hc : 0 < c)
    (Q : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (ε : ℝ → ℝ) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hRicci : ∀ᶠ s in atTop, ∀ y ∈ axialTube c X.m s,
      |Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
        (cylRicciProfile (Q s) y - cylE0 y) (cylE0 y)| ≤ ε s) :
    Tendsto (fun s => cylL2Inner
        (fun y => η.scaled X c s y • cylRicciProfile (Q s) y) cylE0)
      atTop (𝓝 2) := by
  let denom0 : ℝ → ℝ := fun s => cylL2Inner
    (fun y => η.scaled X c s y • cylRicciProfile cylinderMetric y) cylE0
  let denomQ : ℝ → ℝ := fun s => cylL2Inner
    (fun y => η.scaled X c s y • cylRicciProfile (Q s) y) cylE0
  have hm : X.m ≠ 0 := by have := X.m_ge_two; omega
  have : IsProbabilityMeasure cylinderGaussianMeasure := ⟨cylinderGaussianMeasure_univ⟩
  have hpow : Tendsto (fun s : ℝ => c * s ^ X.m) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_pow_atTop hm)
  have hdiff_tendsto : Tendsto (fun s => denomQ s - denom0 s) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [max_self] using hε_tendsto.max (tendsto_const_nhds (x := (0 : ℝ))))
    filter_upwards [hpow.eventually_gt_atTop 0, hRicci] with s hs_pos hs_ric
    let f0 : Cylinder → ℝ := fun y =>
      η.scaled X c s y * Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder)
        cylinderMetric y 2 (cylRicciProfile cylinderMetric y) (cylE0 y)
    let fQ : Cylinder → ℝ := fun y =>
      η.scaled X c s y * Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder)
        cylinderMetric y 2 (cylRicciProfile (Q s) y) (cylE0 y)
    have hdenom0 : denom0 s = ∫ y : Cylinder, f0 y ∂cylinderGaussianMeasure := by
      unfold denom0 cylL2Inner
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact inner0S_smul_left cylinderMetric y _ _ _
    have hdenomQ : denomQ s = ∫ y : Cylinder, fQ y ∂cylinderGaussianMeasure := by
      unfold denomQ cylL2Inner
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact inner0S_smul_left cylinderMetric y _ _ _
    have hf0_int : Integrable f0 cylinderGaussianMeasure := by
      have hf0_eq : f0 = fun y => 2 * η.scaled X c s y := by
        funext y
        dsimp [f0]
        rw [cylRicciProfile_cylinderMetric, inner0S_cylE0_cylE0]
        ring
      rw [hf0_eq]
      refine Integrable.mono' (integrable_const (2 : ℝ))
        (continuous_const.mul (η.scaled_smooth X c s).continuous).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (η.scaled_nonneg X c s y))]
      linarith [η.scaled_le_one X c s y]
    have hfQ_int : Integrable fQ cylinderGaussianMeasure := by
      have hfQ_cont : Continuous fQ :=
        (η.scaled_smooth X c s).continuous.mul (cylRicciProfile_continuous (Q s))
      let K : Set Cylinder := (Set.univ : Set CylinderSphere) ×ˢ
        Set.Icc (-(c * s ^ X.m)) (c * s ^ X.m)
      have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
      have hsupp : Function.support fQ ⊆ K := by
        intro y hy
        have hηne : η.scaled X c s y ≠ 0 := fun h0 => hy (by simp [fQ, h0])
        have htub := η.scaled_support X hs_pos hηne
        have hle : |y.2| ≤ c * s ^ X.m := le_of_lt htub
        exact ⟨Set.mem_univ y.1, abs_le.mp hle⟩
      exact hfQ_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_comp hsupp)
    rw [hdenomQ, hdenom0, ← MeasureTheory.integral_sub hfQ_int hf0_int]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y : Cylinder, ‖fQ y - f0 y‖ ≤ max (ε s) 0 := by
      intro y
      by_cases hy : y ∈ axialTube c X.m s
      · have hsub : fQ y - f0 y = η.scaled X c s y *
            Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
              (cylRicciProfile (Q s) y - cylE0 y) (cylE0 y) := by
          dsimp [fQ, f0]
          rw [cylRicciProfile_cylinderMetric, Tensor0SBundle.inner0S_sub_left]
          ring
        rw [hsub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (η.scaled_nonneg X c s y)]
        have hbd := hs_ric y hy
        have h1 : η.scaled X c s y ≤ 1 := η.scaled_le_one X c s y
        have hnn : 0 ≤ |Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder)
            cylinderMetric y 2 (cylRicciProfile (Q s) y - cylE0 y) (cylE0 y)| := abs_nonneg _
        calc η.scaled X c s y * |Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder)
              cylinderMetric y 2 (cylRicciProfile (Q s) y - cylE0 y) (cylE0 y)|
            ≤ 1 * ε s := mul_le_mul h1 hbd hnn zero_le_one
          _ = ε s := one_mul _
          _ ≤ max (ε s) 0 := le_max_left _ _
      · have h0 : η.scaled X c s y = 0 := by
          by_contra hne
          exact hy (η.scaled_support X hs_pos hne)
        simp [fQ, f0, h0]
    have hint_le : ∫ y : Cylinder, ‖fQ y - f0 y‖ ∂cylinderGaussianMeasure ≤
        ∫ _ : Cylinder, max (ε s) 0 ∂cylinderGaussianMeasure := by
      refine integral_mono (hfQ_int.sub hf0_int).norm (integrable_const _) hpt
    refine hint_le.trans ?_
    rw [MeasureTheory.integral_const, cylinderGaussianMeasure_real_univ]
    norm_num
  have hlim := (cylACoeff_denom_cylinderMetric_tendsto_two η X hc).add hdiff_tendsto
  simpa [denomQ, denom0] using hlim

/-- Perturbed-chart denominator is eventually nonzero for any fixed profile `η`. -/
theorem cylACoeff_denom_eventually_ne_zero_of_ricci_close
    (η : ChartCutoffProfile) (X : CylinderExponents) {c : ℝ} (hc : 0 < c)
    (Q : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (ε : ℝ → ℝ) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hRicci : ∀ᶠ s in atTop, ∀ y ∈ axialTube c X.m s,
      |Tensor0SBundle.inner0S (I := CylinderModel) (M := Cylinder) cylinderMetric y 2
        (cylRicciProfile (Q s) y - cylE0 y) (cylE0 y)| ≤ ε s) :
    ∀ᶠ s in atTop, cylL2Inner
        (fun y => η.scaled X c s y • cylRicciProfile (Q s) y) cylE0 ≠ 0 :=
  (cylACoeff_denom_tendsto_two_of_ricci_close η X hc Q ε hε_tendsto hRicci).eventually_ne
    (by norm_num)

/-- Tying `ChartFunctionals` to the chart family `(F, hF, hinj)` with fixed scaled cutoff profile
`η` on `axialTube c X.m s` (`paper/generic-type-i.tex`, lines 13191--13193, 13290--13308, 15248,
15489):
* the normalization identities `𝓣_b(2 Ric(g(0))) = 1` and `Λ_b(2 Ric(g(0))) = 0`;
* `c_b = 0` identically on non-reflected axes (`¬ kind.isReflected`);
* Lie-derivative vanishing `𝓣_b(𝓛_Y g(0)) = Λ_b(𝓛_Y g(0)) = 0`;
* for every smooth Lichnerowicz-heat solution `W` on `S` with initial value `v`, using the
  single fixed scaled cutoff `η.scaled X c s`, `e^{-s} A_s(K_h) → 𝓣_b(v)`,
  `e^{-λ s} L_kind(v_s(K_h)) → Λ_b(v)`, and when `kind.isReflected`,
  `e^{-λ s} C_s(v_s(K_h)) → c_b(v)` as `s → ∞`. -/
def IsChartResponseFunctionals
    (X : CylinderExponents)
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (kind : CylinderType)
    (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p))
    (c : ℝ)
    (η : ChartCutoffProfile)
    (func : ChartFunctionals ThreeModel M) : Prop :=
  func.time ((2 : ℝ) • ricciSymmTensor (S.base.metric 0)) = 1 ∧
  func.shape ((2 : ℝ) • ricciSymmTensor (S.base.metric 0)) = 0 ∧
  (¬ kind.isReflected → func.reflectedCoeff = 0) ∧
  (∀ Y : Cₛ^∞⟮ThreeModel; ThreeSpace, (TangentSpace ThreeModel : M → Type _)⟯,
    ∀ hY : SymmTensor02Field ThreeModel M,
      (∀ (x : M) (u w : TangentSpace ThreeModel x),
        hY.apply x u w =
          DifferentialGeometry.RicciFlow.Linearized.brendleH
            (I := ThreeModel) (S.base.metric 0) Y x u w) →
      func.time hY = 0 ∧ func.shape hY = 0) ∧
  (∀ (v : SymmTensor02Field ThreeModel M)
    (W : SolvesLichnerowiczHeatOn (M := M) S),
    (∀ x : M, W.h 0 x = v.toTensor0SField x) →
    let Q := fun s : ℝ =>
      chartPullback (I := ThreeModel) (M := M) (fun t => S.base.metric t)
        (F s) (hF s) (hinj s) s
    let Kh := fun s : ℝ => cylPullbackTensor (M := M) W.h (F s) s
    Tendsto (fun s : ℝ => Real.exp (-s) * cylACoeff (Q s) (η.scaled X c s) (Kh s))
      atTop (𝓝 (func.time v)) ∧
    Tendsto (fun s : ℝ => Real.exp (-(cylLambda kind) * s) *
      cylLCoeff kind (cylProjV (Q s) (η.scaled X c s) (Kh s)))
      atTop (𝓝 (func.shape v)) ∧
    (kind.isReflected →
      Tendsto (fun s : ℝ => Real.exp (-(cylLambda kind) * s) *
        cylCCoeff (cylProjV (Q s) (η.scaled X c s) (Kh s)))
        atTop (𝓝 (func.reflectedCoeff v))))

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- Regression: whenever `v` admits a smooth Lichnerowicz-heat solution `W` on `S`,
`IsChartResponseFunctionals` uniquely pins `func.time v`, `func.shape v`, and
`func.reflectedCoeff v` as the chart projection limits (or `0` when `¬ kind.isReflected`). -/
theorem isChartResponseFunctionals_unique_of_solvesLichnerowiczHeat
    {X : CylinderExponents}
    {S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {kind : CylinderType}
    {F : ℝ → Cylinder → M}
    {hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s)}
    {hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p)}
    {c : ℝ} {η : ChartCutoffProfile}
    {func₁ func₂ : ChartFunctionals ThreeModel M}
    (h1 : IsChartResponseFunctionals X S kind F hF hinj c η func₁)
    (h2 : IsChartResponseFunctionals X S kind F hF hinj c η func₂)
    {v : SymmTensor02Field ThreeModel M}
    (W : SolvesLichnerowiczHeatOn (M := M) S)
    (hW0 : ∀ x : M, W.h 0 x = v.toTensor0SField x) :
    func₁.time v = func₂.time v ∧ func₁.shape v = func₂.shape v ∧
      func₁.reflectedCoeff v = func₂.reflectedCoeff v := by
  obtain ⟨ht1, hs1, hc1⟩ := h1.2.2.2.2 v W hW0
  obtain ⟨ht2, hs2, hc2⟩ := h2.2.2.2.2 v W hW0
  refine ⟨tendsto_nhds_unique ht1 ht2, tendsto_nhds_unique hs1 hs2, ?_⟩
  by_cases hk : kind.isReflected
  · exact tendsto_nhds_unique (hc1 hk) (hc2 hk)
  · rw [h1.2.2.1 hk, h2.2.2.1 hk]

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem isChartResponseFunctionals_scale_shape_eq_one
    {X : CylinderExponents}
    {S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {kind : CylinderType}
    {F : ℝ → Cylinder → M}
    {hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s)}
    {hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p)}
    {c : ℝ} {η : ChartCutoffProfile}
    {func : ChartFunctionals ThreeModel M}
    (h1 : IsChartResponseFunctionals X S kind F hF hinj c η func)
    {cScale : ℝ}
    (h2 : IsChartResponseFunctionals X S kind F hF hinj c η
      { time := func.time, shape := cScale • func.shape,
        reflectedCoeff := func.reflectedCoeff })
    {v : SymmTensor02Field ThreeModel M}
    (W : SolvesLichnerowiczHeatOn (M := M) S)
    (hW0 : ∀ x : M, W.h 0 x = v.toTensor0SField x)
    (hv : func.shape v ≠ 0) :
    cScale = 1 := by
  have huniq := (isChartResponseFunctionals_unique_of_solvesLichnerowiczHeat h1 h2 W hW0).2.1
  change func.shape v = cScale * func.shape v at huniq
  have hmul : (cScale - 1) * func.shape v = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · linarith
  · exact absurd h hv

end ChartResponse

/-! ## The Marking Definition (lines 15213--15263) -/

section Marking

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold ThreeModel M]

local instance markingLocalInst7 : MeasurableSpace M := borel M

local instance markingLocalInst8 : BorelSpace M := ⟨rfl⟩

/-- A fixed countable smooth atlas of `M` (`paper/generic-type-i.tex`, lines 15218--15226). -/
structure AmbientAtlas (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] where
  /-- The sequence of smooth coordinate charts covering `M`. -/
  chart : ℕ → OpenPartialHomeomorph M ThreeSpace
  /-- Each chart belongs to the smooth atlas of `M`. -/
  chart_mem : ∀ k : ℕ, chart k ∈ atlas ThreeSpace M
  /-- The chart domains cover `M`. -/
  cover : ∀ x : M, ∃ k : ℕ, x ∈ (chart k).source

/-- Every closed nonempty 3-manifold admits a countable smooth atlas from compactness. -/
theorem exists_ambientAtlas (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [CompactSpace M] [Nonempty M] :
    Nonempty (AmbientAtlas M) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt ThreeSpace x).source)
    (fun x => (chartAt ThreeSpace x).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source ThreeSpace x⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hx₀ := ht (Set.mem_univ x₀)
    simp only [Set.mem_iUnion, exists_prop] at hx₀
    obtain ⟨y, hy, _⟩ := hx₀
    exact ⟨y, hy⟩
  let l : List M := t.toList
  have hl_pos : 0 < l.length := by
    obtain ⟨y, hy⟩ := ht_ne
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (Finset.mem_toList.mpr hy))
  refine ⟨⟨fun k => chartAt ThreeSpace (l[k % l.length]'(Nat.mod_lt k hl_pos)),
    fun k => chart_mem_atlas ThreeSpace _, fun x => ?_⟩⟩
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hy)
  refine ⟨k, ?_⟩
  have hk' : k < l.length := hk
  have hmod : k % l.length = k := Nat.mod_eq_of_lt hk'
  simpa [hmod] using hxy

/-- The closed coordinate box `{v : ThreeSpace | ∀ i, boxLo i ≤ v i ≤ boxHi i}` in Euclidean
chart coordinates. -/
def coordBoxSet (boxLo boxHi : Fin 3 → ℚ) : Set ThreeSpace :=
  {v : ThreeSpace | ∀ i : Fin 3, (boxLo i : ℝ) ≤ v i ∧ v i ≤ (boxHi i : ℝ)}

/-- The signed-axis data of a marking (`paper/generic-type-i.tex`, lines 15220--15228): a
coordinate segment `I` with rational endpoints and a closed coordinate box `N` of rational
width in a fixed ambient atlas chart `chart` of `M`, together with an optional chosen lift of
the box in `OrientationDoubleCover M`. -/
structure SignedAxisData (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] where
  /-- Index of the fixed ambient chart in the marking's countable atlas. -/
  chartIdx : ℕ
  /-- The fixed ambient chart on `M`. -/
  chart : OpenPartialHomeomorph M ThreeSpace
  /-- The chart belongs to the atlas of `M`. -/
  chart_mem : chart ∈ atlas ThreeSpace M
  /-- Which ambient coordinate direction parametrizes the arc `y`. -/
  dir : Fin 3
  /-- The fixed rational transverse coordinates. -/
  base : Fin 3 → ℚ
  /-- Left endpoint of the rational segment `I`. -/
  arcLo : ℚ
  /-- Right endpoint of the rational segment `I`. -/
  arcHi : ℚ
  /-- Lower corners of the closed coordinate box `N`. -/
  boxLo : Fin 3 → ℚ
  /-- Upper corners of the closed coordinate box `N`. -/
  boxHi : Fin 3 → ℚ
  /-- `arcLo ≤ arcHi`. -/
  arc_le : arcLo ≤ arcHi
  /-- The arc interval lies strictly inside the box in direction `dir`. -/
  arc_in_box_dir : boxLo dir < arcLo ∧ arcHi < boxHi dir
  /-- The basepoint lies strictly inside the box in transverse directions. -/
  base_in_box : ∀ j : Fin 3, j ≠ dir → boxLo j < base j ∧ base j < boxHi j
  /-- The closed coordinate box lies inside `chart.target`. -/
  coordBox_subset : coordBoxSet boxLo boxHi ⊆ chart.target
  /-- Optional choice of sheet in `OrientationDoubleCover M` over `chart.source`. -/
  liftChoice : Option Bool

namespace SignedAxisData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

/-- The closed coordinate cube in `ThreeSpace`. -/
def coordBox (s : SignedAxisData M) : Set ThreeSpace :=
  coordBoxSet s.boxLo s.boxHi

/-- The ambient coordinate arc `y ↦ update base dir y` in `ThreeSpace`. -/
def coordArc (s : SignedAxisData M) (y : ℝ) : ThreeSpace :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Function.update (fun i => (s.base i : ℝ)) s.dir y)

/-- The ambient arc `y ↦ s.chart.symm (s.coordArc y)` in `M`. -/
def ambientArc (s : SignedAxisData M) (y : ℝ) : M :=
  s.chart.symm (s.coordArc y)

/-- The closed ambient coordinate box `s.chart.symm '' s.coordBox` in `M`. -/
def ambientBox (s : SignedAxisData M) : Set M :=
  s.chart.symm '' s.coordBox

lemma coordArc_mem_coordBox (s : SignedAxisData M) {y : ℝ}
    (hy_lo : (s.arcLo : ℝ) ≤ y) (hy_hi : y ≤ (s.arcHi : ℝ)) :
    s.coordArc y ∈ s.coordBox := by
  intro i
  change (s.boxLo i : ℝ) ≤ Function.update (fun j => (s.base j : ℝ)) s.dir y i ∧
    Function.update (fun j => (s.base j : ℝ)) s.dir y i ≤ (s.boxHi i : ℝ)
  by_cases hi : i = s.dir
  · subst hi
    rw [Function.update_self]
    have hlo : (s.boxLo s.dir : ℝ) < (s.arcLo : ℝ) := by exact_mod_cast s.arc_in_box_dir.1
    have hhi : (s.arcHi : ℝ) < (s.boxHi s.dir : ℝ) := by exact_mod_cast s.arc_in_box_dir.2
    exact ⟨le_trans hlo.le hy_lo, le_trans hy_hi hhi.le⟩
  · rw [Function.update_of_ne hi]
    have hlo : (s.boxLo i : ℝ) < (s.base i : ℝ) := by exact_mod_cast (s.base_in_box i hi).1
    have hhi : (s.base i : ℝ) < (s.boxHi i : ℝ) := by exact_mod_cast (s.base_in_box i hi).2
    exact ⟨hlo.le, hhi.le⟩

lemma ambientArc_mem_ambientBox (s : SignedAxisData M) {y : ℝ}
    (hy_lo : (s.arcLo : ℝ) ≤ y) (hy_hi : y ≤ (s.arcHi : ℝ)) :
    s.ambientArc y ∈ s.ambientBox :=
  ⟨s.coordArc y, s.coordArc_mem_coordBox hy_lo hy_hi, rfl⟩

lemma ambientBox_subset_source (s : SignedAxisData M) :
    s.ambientBox ⊆ s.chart.source := by
  rintro _ ⟨v, hv, rfl⟩
  exact s.chart.map_target (s.coordBox_subset hv)

section OrientationLifts

attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

/-- Standard orientation of `ThreeSpace`. -/
noncomputable def stdThreeOrient : Orientation ℝ ThreeSpace (Fin 3) :=
  ((Module.finBasis ℝ ThreeSpace).reindex (finCongr threeSpace_finrank)).orientation

/-- Canonical continuous sheet section `s.chart.source → OrientationDoubleCover M` induced by
`s.chart` and `sign : Bool`. -/
noncomputable def liftSection (s : SignedAxisData M) (sign : Bool) (x : M) :
    OrientationDoubleCover M :=
  let Z := tangentBundleCore ThreeModel M
  let T := (DifferentialGeometry.VectorBundle.orientationCore Z threeSpace_finrank).localTriv
    ⟨s.chart, s.chart_mem⟩
  T.toOpenPartialHomeomorph.symm (x, if sign then stdThreeOrient else -stdThreeOrient)

lemma liftSection_proj (s : SignedAxisData M) (sign : Bool) {x : M}
    (hx : x ∈ s.chart.source) :
    orientationDoubleCoverProj M (s.liftSection sign x) = x := by
  let Z := tangentBundleCore ThreeModel M
  let T := (DifferentialGeometry.VectorBundle.orientationCore Z threeSpace_finrank).localTriv
    ⟨s.chart, s.chart_mem⟩
  have hbase : x ∈ T.baseSet := hx
  exact T.proj_symm_apply' hbase

lemma liftSection_continuousOn (s : SignedAxisData M) (sign : Bool) :
    ContinuousOn (s.liftSection sign) s.chart.source := by
  let Z := tangentBundleCore ThreeModel M
  let T := (DifferentialGeometry.VectorBundle.orientationCore Z threeSpace_finrank).localTriv
    ⟨s.chart, s.chart_mem⟩
  have hcont : ContinuousOn (fun x : M =>
      T.toOpenPartialHomeomorph.symm
        (x, if sign then stdThreeOrient else -stdThreeOrient)) T.baseSet :=
    T.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => T.mem_target.mpr hx)
  exact hcont

/-- One of the two canonical lifts of `s.ambientBox` into `OrientationDoubleCover M`. -/
def ambientBoxLift (s : SignedAxisData M) (sign : Bool) : Set (OrientationDoubleCover M) :=
  s.liftSection sign '' s.ambientBox

/-- The specified lift of `s.ambientBox` in `OrientationDoubleCover M`, if chosen. -/
def liftedBox (s : SignedAxisData M) : Option (Set (OrientationDoubleCover M)) :=
  s.liftChoice.map s.ambientBoxLift

lemma ambientBoxLift_proj (s : SignedAxisData M) (sign : Bool) :
    orientationDoubleCoverProj M '' s.ambientBoxLift sign = s.ambientBox := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [s.liftSection_proj sign (s.ambientBox_subset_source hy)]
  · intro hx
    exact ⟨s.liftSection sign x, ⟨x, hx, rfl⟩,
      s.liftSection_proj sign (s.ambientBox_subset_source hx)⟩

lemma liftedBox_proj (s : SignedAxisData M) :
    ∀ b : Set (OrientationDoubleCover M), s.liftedBox = some b →
      orientationDoubleCoverProj M '' b = s.ambientBox := by
  intro b hb
  cases h : s.liftChoice with
  | none => simp [liftedBox, h] at hb
  | some sign =>
    simp only [liftedBox, h, Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    exact s.ambientBoxLift_proj sign

lemma liftedBox_arc (s : SignedAxisData M) :
    ∀ b : Set (OrientationDoubleCover M), s.liftedBox = some b →
      ∀ y ∈ Set.Icc (s.arcLo : ℝ) (s.arcHi : ℝ),
        ∃ pHat ∈ b, orientationDoubleCoverProj M pHat = s.ambientArc y := by
  intro b hb y hy
  have himg := s.liftedBox_proj b hb
  have hy_box : s.ambientArc y ∈ s.ambientBox := s.ambientArc_mem_ambientBox hy.1 hy.2
  rw [← himg] at hy_box
  exact hy_box

lemma ambientBoxLift_disjoint (s : SignedAxisData M) :
    Disjoint (s.ambientBoxLift true) (s.ambientBoxLift false) := by
  let Z := tangentBundleCore ThreeModel M
  let T := (DifferentialGeometry.VectorBundle.orientationCore Z threeSpace_finrank).localTriv
    ⟨s.chart, s.chart_mem⟩
  rw [Set.disjoint_left]
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hxt : (x, stdThreeOrient) ∈ T.toOpenPartialHomeomorph.target :=
    T.mem_target.mpr (s.ambientBox_subset_source hx)
  have hyt : (y, -stdThreeOrient) ∈ T.toOpenPartialHomeomorph.target :=
    T.mem_target.mpr (s.ambientBox_subset_source hy)
  have happ : T.toOpenPartialHomeomorph (s.liftSection false y) =
      T.toOpenPartialHomeomorph (s.liftSection true x) := congrArg T.toOpenPartialHomeomorph hxy
  change T.toOpenPartialHomeomorph (T.toOpenPartialHomeomorph.symm (y, -stdThreeOrient)) =
      T.toOpenPartialHomeomorph (T.toOpenPartialHomeomorph.symm (x, stdThreeOrient)) at happ
  rw [T.toOpenPartialHomeomorph.right_inv hyt, T.toOpenPartialHomeomorph.right_inv hxt] at happ
  have hor := congrArg Prod.snd happ
  exact Module.Ray.ne_neg_self stdThreeOrient hor.symm

end OrientationLifts

end SignedAxisData

/-- The signed-axis `C_reg`-Lipschitz condition of (M5) (`paper/generic-type-i.tex`, lines
15257--15258 and 15457--15460): `(x - φ_J) ∘ F_J⁻¹` is `C_reg`-Lipschitz on the common
ambient box `s.ambientBox` in the fixed ambient atlas chart coordinates `s.chart`. -/
def GraphLipschitzOnBox {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    (F_J : Cylinder → M) (φ_J : CylinderSphere → ℝ) (tube : Set Cylinder)
    (s : SignedAxisData M) (C : ℝ) : Prop :=
  ∀ p ∈ s.ambientBox, ∀ p' ∈ s.ambientBox,
    ∀ q ∈ tube, ∀ q' ∈ tube,
      F_J q = p → F_J q' = p' →
      |(axial q - φ_J q.1) - (axial q' - φ_J q'.1)| ≤
        C * ‖s.chart p - s.chart p'‖

/-- The reflected-axis data of a marking (`paper/generic-type-i.tex`, lines 15228--15230): the
chosen mod-two class `κ ∈ H₂(M̂; F₂)` of the lifted central projective plane in the orientation
double cover `OrientationDoubleCover M`. -/
structure ReflectedAxisData (M : Type u) [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] where
  /-- The class `κ ∈ H₂(M̂; F₂)`. -/
  planeClass : ModTwoClass (OrientationDoubleCover M) 2

/-- A marking `𝔏`, verbatim from the Definition "Marking and marked witness"
(`paper/generic-type-i.tex`, lines 15213--15240): fixed countable atlas, cylinder type,
integers `J`, `C_*`, `C_reg`, `n`, rationals `c_* > 0` and `0 < T_- < T_+`, tensor `v ∈ 𝒱`,
and one of the signed-axis data (ambient segment, box, lift) or the reflected-axis class; plus
the three required inequalities `c_*J^m > 2`, `C_*∫_J^∞ s^{-P}ds ≤ 1/2`, `C_*J^{-P} < 1/8`. -/
structure Marking (X : CylinderExponents) where
  /-- The fixed countable ambient atlas of `M` (lines 15218--15226). -/
  atlas : AmbientAtlas M
  /-- The cylinder type. -/
  kind : CylinderType
  /-- The integer onset `J`. -/
  J : ℕ
  /-- The integer chart constant `C_*`. -/
  Cstar : ℕ
  Cstar_pos : 0 < Cstar
  /-- The integer regular-slice constant `C_reg`. -/
  Creg : ℕ
  Creg_pos : 0 < Creg
  /-- The integer `n` of condition (M3). -/
  n : ℕ
  n_pos : 0 < n
  /-- The rational radius constant `c_* > 0`. -/
  cstar : ℚ
  /-- The rational lower lifespan bound `T_- > 0`. -/
  Tminus : ℚ
  /-- The rational upper lifespan bound `T_+ > T_-`. -/
  Tplus : ℚ
  /-- The fixed background metric of the marking (lines 15214--15220). -/
  background : SmoothRiemannianMetric ThreeModel M
  /-- The fixed countable dense set `𝒱` of smooth symmetric two-tensors (line 15214). -/
  denseSet : Set (SymmTensor02Field ThreeModel M)
  denseSet_dense : Dense denseSet
  denseSet_countable : denseSet.Countable
  /-- The smooth symmetric two-tensor `v ∈ 𝒱` of condition (M3). -/
  tensor : SymmTensor02Field ThreeModel M
  /-- `v` belongs to the fixed countable dense set `𝒱`. -/
  tensor_mem : tensor ∈ denseSet
  /-- The signed-axis data, present precisely on a signed axis (lines 15220--15228). -/
  signed : Option (SignedAxisData M)
  /-- The signed-axis chart comes from the fixed countable atlas at `s.chartIdx`. -/
  signed_atlas : ∀ s : SignedAxisData M, signed = some s → s.chart = atlas.chart s.chartIdx
  /-- The reflected-axis data, present precisely on a reflected axis (lines 15228--15230). -/
  reflected : Option (ReflectedAxisData M)
  /-- Exactly one of the two axis data is recorded, according to the cylinder type. -/
  kind_consistent : (kind.isReflected → signed = none ∧ reflected.isSome) ∧
    (¬ kind.isReflected → signed.isSome)
  /-- `c_* > 0` and `0 < T_- < T_+`. -/
  bounds_pos : 0 < cstar ∧ 0 < Tminus ∧ Tminus < Tplus
  /-- `c_* J^m > 2`. -/
  cond_radius : 2 < (cstar : ℝ) * (J : ℝ) ^ X.m
  /-- `C_* ∫_J^∞ s^{-P} ds ≤ 1/2`. -/
  cond_integral : (Cstar : ℝ) * ∫ s in Set.Ioi (J : ℝ), s ^ (-X.P) ≤ 1 / 2
  /-- `C_* J^{-P} < 1/8`. -/
  cond_small : (Cstar : ℝ) * (J : ℝ) ^ (-X.P) < 1 / 8

/-- A reflected material plane class (`paper/generic-type-i.tex`, lines 14753--14760,
14790--14800, and 15253--15254): the mod-two fundamental class of the chosen lifted central
projective plane `[F̂_J({x = 0})] ∈ H₂(M̂; F₂)` in the orientation double cover `M̂` at the
marking time `J`, together with the continuous lift `F̂_J` of `F_J`, the lifted plane
`F̂_J({x = 0})`, and the central plane image `F_J({x = 0})` in `M`. -/
structure ReflectedPlaneClass (X : CylinderExponents)
    (L : Marking (M := M) X) (F : ℝ → Cylinder → M) where
  /-- The central plane `F_J({x = 0})` in `M`. -/
  planeImage : Set M
  /-- The plane is the image of the central section at the marking time. -/
  planeImage_eq : planeImage = F (L.J : ℝ) '' centralSection
  /-- The chosen lift `F̂_J : Cylinder → M̂` of `F_J` to the orientation double cover. -/
  liftedChart : Cylinder → OrientationDoubleCover M
  /-- Continuity of the lifted chart. -/
  liftedChart_cont : Continuous liftedChart
  /-- `F̂_J` lifts `F_J` along the orientation double cover projection. -/
  liftedChart_proj : ∀ p : Cylinder,
    orientationDoubleCoverProj M (liftedChart p) = F (L.J : ℝ) p
  /-- The lifted chart is invariant under the reflected deck involution on the central section,
  so `F̂_J({x = 0})` is a lifted projective plane in `M̂`. -/
  liftedChart_deck : ∀ p ∈ centralSection,
    liftedChart (CylinderType.reflected.deck p) = liftedChart p
  /-- The lifted central plane `F̂_J({x = 0})` in `M̂`. -/
  liftedPlane : Set (OrientationDoubleCover M)
  /-- The lifted plane is the image of the central section under the lifted chart. -/
  liftedPlane_eq : liftedPlane = liftedChart '' centralSection
  /-- The class `κ ∈ H₂(M̂; F₂)` of the lifted central plane. -/
  planeClass : ModTwoClass (OrientationDoubleCover M) 2
  /-- `planeClass` is the image of a nonzero class (the mod-two fundamental class) in
  `H₂(F̂_J({x = 0}); F₂)` under the inclusion `F̂_J({x = 0}) ↪ M̂`. -/
  fundamentalClass : ∃ cP : ModTwoHomology ↥liftedPlane 2,
    cP ≠ 0 ∧ ModTwoHomologyMap liftedPlane 2 cP = planeClass
  /-- The class is nonzero (`lem:reflected-plane-class`). -/
  nonzero : planeClass ≠ 0


namespace Marking

/-- The marked segment of a signed axis, as a real interval. -/
def arcLo {X : CylinderExponents} (L : Marking (M := M) X) : ℝ :=
  match L.signed with
  | some s => (s.arcLo : ℝ)
  | none => 0

/-- The right endpoint of the marked segment of a signed axis. -/
def arcHi {X : CylinderExponents} (L : Marking (M := M) X) : ℝ :=
  match L.signed with
  | some s => (s.arcHi : ℝ)
  | none => 0

/-- The closed ambient coordinate box `N ⊆ M` of a signed axis
(`paper/generic-type-i.tex`, line 15221: "a closed coordinate box `N` of rational width"). -/
def markingBox {X : CylinderExponents} (L : Marking (M := M) X) : Set M :=
  match L.signed with
  | some s => s.ambientBox
  | none => ∅

/-- The marked plane class of a reflected axis (the zero class on a signed axis). -/
def planeClass {X : CylinderExponents} (L : Marking (M := M) X) :
    ModTwoClass (OrientationDoubleCover M) 2 :=
  match L.reflected with
  | some r => r.planeClass
  | none => 0

end Marking

/-- A marked witness for `𝔏`, i.e. a quadruple `(g, z, F, p)` satisfying (M1)--(M5) of the
Definition "Marking and marked witness" (`paper/generic-type-i.tex`, lines 15236--15260), with
`F` the chart family, `p` the point of `Σ_z ∩ I` on a signed axis and `κ` the lifted central
plane class on a reflected axis. -/
structure MarkedWitness (X : CylinderExponents) (L : Marking (M := M) X) where
  /-- The initial metric `g`. -/
  metric : Met ThreeModel M
  /-- The finite lifespan `T(g)`. -/
  T : ℝ
  T_pos : 0 < T
  /-- `T` is the maximal existence time of `g`. -/
  T_eq : maximalTime metric.toMetric = ENNReal.ofReal T
  /-- The lifespan lies in `[T_-, T_+]`. -/
  T_mem : (L.Tminus : ℝ) ≤ T ∧ T ≤ (L.Tplus : ℝ)
  /-- The normalized flow of `b = g/T(g)`, of lifespan one. -/
  flow : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)
  /-- Its smooth positive heat kernel. -/
  kernel : M → ℝ → M → ℝ → ℝ
  /-- The closed-flow heat-kernel hypotheses. -/
  isClosed : IsClosedRicciFlowHeatKernel flow kernel
  /-- The normalized initial metric is `b = g/T(g)`. -/
  start : flow.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr T_pos) metric.toMetric
  /-- The fast terminal kernel `z` of the normalized flow. -/
  terminal : TerminalKernel flow kernel
  /-- The terminal kernel is a fast endpoint: finite-exponential-order entropy deficit. -/
  entropyFast : HasFastEntropyDecay terminal
  /-- The terminal kernel has a *unique* cylindrical parabolic tangent flow up to
  measure-preserving flow isometry on `(-∞, 0)`, realized by the standard weighted model of
  `L.kind` (`paper/generic-type-i.tex:14566--14568`; `CylindricalTangentsUniqueAt` tied to
  `L.kind.toCylinderKind`, without reintroducing uniqueness among coherent chart families). -/
  tangent : Sec05RestHasUniqueCylindricalTangent (S := flow) (K := kernel) (T := 1) (hT := one_pos)
    terminal L.kind.toCylinderKind
  /-- The chart map `F_s`. -/
  chart : ℝ → Cylinder → M
  chart_smooth : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (chart s)
  /-- Joint spacetime smoothness of `(s, p) ↦ chart s p` on an open neighborhood of the certified
  marking tube `{(s, p) | L.J ≤ s ∧ p ∈ axialTube L.cstar X.m s}`
  (`paper/generic-type-i.tex:9517, 15237`). -/
  chart_joint_smooth : HasJointChartSmoothness (I := ThreeModel) X chart (L.J : ℝ) (L.cstar : ℝ)
  chart_immersion : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (chart s) p)
  /-- The chart velocity `V_s`. -/
  velocity : ℝ → (p : Cylinder) → TangentSpace CylinderModel p
  /-- The velocity error `Z_s`. -/
  velocityError : ℝ → (p : Cylinder) → TangentSpace CylinderModel p
  /-- The velocity error as a one-form. -/
  velocityForm : ℝ → CylinderTensor 1
  /-- `V_s = -x/2 ∂_x + Z_s`. -/
  velocity_eq : ∀ (s : ℝ) (p : Cylinder), velocity s p = dilationVec p + velocityError s p
  /-- The chart is invariant under the deck action of its cylinder type on the product cover. -/
  chart_deck : ∀ (s : ℝ) (p : Cylinder), chart s (L.kind.deck p) = chart s p
  /-- The chart induces a topological quotient embedding on the axial tube `{|x| < c_* s^m}`
  for all `s ≥ J`. -/
  chart_quotient_emb : IsQuotientTubeEmbedding X chart (L.J : ℝ) (L.cstar : ℝ) L.kind
  /-- (M1): the chart estimates with constant `C_*` and power `P`, on `{|x| < c_* s^m}` for
  `s ≥ J`, including the velocity equation and the full duality of `Z_s^♭`. -/
  charts : FastChartBounds X (fun t => flow.base.metric t) chart chart_smooth chart_immersion
    velocityError velocityForm (L.J : ℝ) (L.cstar : ℝ) (L.Cstar : ℝ)
  /-- The material graph `φ_s` and its graph property on the certified late tube `s ≥ J`. -/
  graph : ℝ → SphereTensor 0
  graph_material : IsMaterialGraph X chart (L.J : ℝ) (L.cstar : ℝ) graph (L.Cstar : ℝ)
  /-- The `C^2` bound `‖φ_s‖_{C²} ≤ C_* s^{-P}` of (M1) on `s ≥ J`. -/
  graph_bound : GraphC2Bound X (L.J : ℝ) graph (L.Cstar : ℝ)
  /-- The scalar-equation coefficient bound of (M1) on a signed axis
  (`paper/generic-type-i.tex:14710--14715, 15241--15244`), enlarged to the marking
  onset `L.J` and constant `L.Cstar`. -/
  scalar_coeff_bound : ¬ L.kind.isReflected →
    ScalarCoeffBound X (L.J : ℝ) (L.cstar : ℝ) velocityError graph (L.Cstar : ℝ)
  /-- The forced-axis estimate \eqref{eq:proper-forced-axis} with the chart constant on
  `axialTube c_* X.m v` (`J ≤ u ≤ v ≤ s`), for the full chart velocity `V_s = velocity`. -/
  forced_axis : ForcedAxisBound X (L.J : ℝ) (L.cstar : ℝ) velocity graph (L.Cstar : ℝ)
  /-- (M2): the intrinsic ball, scalar and transverse curvature estimates with `C₀ = C = C_*`. -/
  intrinsic : IntrinsicChartBounds X chart flow kernel terminal (L.J : ℝ) (L.Cstar : ℝ)
    (L.Cstar : ℝ)
  /-- (M3): the functionals of the chart, with `|Λ_b(v)| > 1/n`. -/
  functionals : ChartFunctionals ThreeModel M
  /-- `𝓣_b(g/T) = T` and `Λ_b(g/T) = 0` (`prop:proper-early-seed`, line 13230). -/
  func_time : functionals.time metric.toMetric.toSymmTensor02Field = T
  func_shape : functionals.shape metric.toMetric.toSymmTensor02Field = 0
  /-- The functionals `𝓣_b` and `Λ_b` are the chart response functionals of `chart` on
  `axialTube c_* X.m s` (`s ≥ J`) with the fixed scaled cutoff `standardCutoffProfile`. -/
  func_is_chart_response : IsChartResponseFunctionals X flow L.kind chart chart_smooth
    chart_immersion (L.cstar : ℝ) standardCutoffProfile functionals
  response : 1 / (L.n : ℝ) < |functionals.shape L.tensor|
  /-- (M4) on a signed axis: the ambient box lies in the image of the chart at `J`, `p` is a
  point of `Σ_z ∩ I` on the common ambient arc `s.ambientArc`, and the lifted box lies in
  the image of a continuous lift `Fhat` of `chart J` to `OrientationDoubleCover M`. -/
  mark_point : Option M
  mark_arc : Option ℝ
  signed_mark : ∀ s : SignedAxisData M, L.signed = some s →
    s.ambientBox ⊆ chart (L.J : ℝ) '' axialTube (L.cstar : ℝ) X.m (L.J : ℝ) ∧
    (∃ (p : M) (y : ℝ),
      mark_point = some p ∧ mark_arc = some y ∧
      p = s.ambientArc y ∧
      (s.arcLo : ℝ) ≤ y ∧ y ≤ (s.arcHi : ℝ) ∧
      IsMaterialPoint X chart (L.J : ℝ) (L.cstar : ℝ) p ∧
      (∃ q ∈ axialTube (L.cstar : ℝ) X.m (L.J : ℝ),
        chart (L.J : ℝ) q = p ∧ axial q = tensor0Fun (graph (L.J : ℝ)) q.1)) ∧
    (∀ b : Set (OrientationDoubleCover M), s.liftedBox = some b →
      ∃ Fhat : Cylinder → OrientationDoubleCover M,
        Continuous Fhat ∧
        (∀ q, orientationDoubleCoverProj M (Fhat q) = chart (L.J : ℝ) q) ∧
        b ⊆ Fhat '' axialTube (L.cstar : ℝ) X.m (L.J : ℝ))
  /-- (M4) on a reflected axis: the lifted central plane at `J` has the marked class. -/
  reflected_mark : ∀ r : ReflectedAxisData M, L.reflected = some r →
    ∃ P : ReflectedPlaneClass X L chart, P.planeClass = r.planeClass
  /-- (M5): the operator norms of `𝓣_b` and `Λ_b` in the fixed background `C⁰` norm are at
  most `C_reg`. -/
  regular : FunctionalBoundedBy L.background functionals.time (L.Creg : ℝ) ∧
    FunctionalBoundedBy L.background functionals.shape (L.Creg : ℝ)
  /-- (M5) on a signed axis: `(x - φ_J) ∘ F_J^{-1}` is `C_reg`-Lipschitz on `s.ambientBox`
  in the fixed ambient atlas chart coordinates `s.chart`. -/
  graph_lipschitz : ∀ s : SignedAxisData M, L.signed = some s →
    GraphLipschitzOnBox (chart (L.J : ℝ)) (tensor0Fun (graph (L.J : ℝ)))
      (axialTube (L.cstar : ℝ) X.m (L.J : ℝ)) s (L.Creg : ℝ)

/-- The set `𝒜(𝔏)` of metrics for which there is a marked witness
(`paper/generic-type-i.tex`, line 15261). -/
def markedMetricSet (X : CylinderExponents) (L : Marking (M := M) X) :
    Set (Met ThreeModel M) :=
  {g | ∃ w : MarkedWitness X L, w.metric = g}

/-- The arc position `y` of a witness on a signed axis (`paper/generic-type-i.tex`, line 15262). -/
def arcPosition {X : CylinderExponents} {L : Marking (M := M) X}
    (w : MarkedWitness X L) : Option ℝ := w.mark_arc

end Marking
/-! ## The stopped comparison interval of Section 15 -/

section Comparison

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [I.Boundaryless]

local instance markingLocalInst9 : MeasurableSpace M := borel M

local instance markingLocalInst10 : BorelSpace M := ⟨rfl⟩

/-- The first-exit time of the axial coordinate `ξ` from the level `level` on the interval
`[a, H]`: the infimum of `{t ∈ Icc a H | level ≤ |ξ t|} ∪ {H}`. When the level is never
reached this is `H`; otherwise it is the first time at which it is reached. This is the
first-exit rule of `lem:stopped-chart-overlap` (`paper/generic-type-i.tex`, lines 16665--16680:
"the first time in `[S,H]` at which `|ξ(s)| = L_S`, or `H` if there is no such time"). -/
def firstExit (a H level : ℝ) (ξ : ℝ → ℝ) : ℝ :=
  sInf (Set.Icc a H ∩ {t : ℝ | level ≤ |ξ t|} ∪ {H})

/-- If `ξ` stays strictly below the level on `[a, H]`, the first-exit time is `H`. -/
lemma firstExit_eq_H_of_forall_lt {a H level : ℝ} {ξ : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc a H, |ξ t| < level) : firstExit a H level ξ = H := by
  have hempty : Set.Icc a H ∩ {t : ℝ | level ≤ |ξ t|} = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht, hle⟩
    exact absurd hle (not_le.mpr (h t ht))
  simp [firstExit, hempty]

/-- The first-exit time is at most any time at which the level is reached. -/
lemma firstExit_le_of_mem {a H level : ℝ} {ξ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc a H) (hle : level ≤ |ξ t|) : firstExit a H level ξ ≤ t := by
  have hbdd : BddBelow (Set.Icc a H ∩ {t : ℝ | level ≤ |ξ t|} ∪ {H}) := by
    refine ⟨min a H, ?_⟩
    rintro y (⟨hy, _⟩ | hy)
    · exact le_trans (min_le_left a H) hy.1
    · simp only [Set.mem_singleton_iff] at hy
      rw [hy]
      exact min_le_right a H
  exact csInf_le hbdd (Or.inl ⟨ht, hle⟩)

/-- The first-exit time lies in `[a, H]`. -/
lemma firstExit_mem {a H level : ℝ} {ξ : ℝ → ℝ} (haH : a ≤ H) :
    firstExit a H level ξ ∈ Set.Icc a H := by
  have hbdd : BddBelow (Set.Icc a H ∩ {t : ℝ | level ≤ |ξ t|} ∪ {H}) := by
    refine ⟨min a H, ?_⟩
    rintro y (⟨hy, _⟩ | hy)
    · exact le_trans (min_le_left a H) hy.1
    · simp only [Set.mem_singleton_iff] at hy
      rw [hy]
      exact min_le_right a H
  constructor
  · refine le_csInf ?_ ?_
    · exact ⟨H, Or.inr rfl⟩
    · rintro y (⟨hy, _⟩ | hy)
      · exact hy.1
      · simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact haH
  · exact csInf_le hbdd (Or.inr rfl)

/-- The stopped comparison interval `[a, S_stop]` of Section 15
(`paper/generic-type-i.tex`, lines 16660--16690 and 17299--17310): the comparison starts at
the incoming time `a = S = a₀ log(1/γ)`, and `S_stop` is the first time the axial coordinate
`ξ` of the transported material mark reaches the level `S^ℓ`, or `H` if it never does. -/
structure StoppedComparisonInterval where
  /-- The incoming time `a`. -/
  a : ℝ
  /-- The final time `H`. -/
  H : ℝ
  /-- The stopping level, `a^ℓ` in the signed case. -/
  level : ℝ
  /-- The axial coordinate `ξ` of the transported material mark. -/
  xi : ℝ → ℝ
  /-- The stopping time. -/
  stop : ℝ
  a_pos : 0 < a
  a_le_H : a ≤ H
  level_pos : 0 < level
  /-- The stopping time is the first exit from the level on `[a, H]`. -/
  stop_eq : stop = firstExit a H level xi
  /-- The first-exit time lies in `[a, H]`. -/
  stop_mem : firstExit a H level xi ∈ Set.Icc a H

/-- A stopped comparison interval exists (take `ξ ≡ 0` and `level = 1`: the level is never
reached, so `S_stop = H`). -/
def stoppedComparisonIntervalInhabitant : StoppedComparisonInterval where
  a := 1
  H := 2
  level := 1
  xi := fun _ => 0
  stop := 2
  a_pos := by norm_num
  a_le_H := by norm_num
  level_pos := by norm_num
  stop_eq := (firstExit_eq_H_of_forall_lt (a := 1) (H := 2) (level := 1)
    (ξ := fun _ => 0) (by intro t _; norm_num)).symm
  stop_mem := firstExit_mem (by norm_num : (1 : ℝ) ≤ 2)

/-- The stopping time lies in `[a, H]`. -/
lemma StoppedComparisonInterval.stop_mem' (I : StoppedComparisonInterval) :
    I.stop ∈ Set.Icc I.a I.H := by
  rw [I.stop_eq]
  exact I.stop_mem

/-- On the stopped interval the level is not exceeded before the stopping time. -/
lemma StoppedComparisonInterval.level_lt_of_lt_stop (I : StoppedComparisonInterval)
    {t : ℝ} (ht : t ∈ Set.Ico I.a I.stop) : |I.xi t| < I.level := by
  by_contra hle
  have hle' : I.level ≤ |I.xi t| := le_of_not_gt hle
  have hmem : t ∈ Set.Icc I.a I.H := ⟨ht.1, le_trans (le_of_lt ht.2) I.stop_mem'.2⟩
  have hstop : I.stop ≤ t := by
    rw [I.stop_eq]
    exact firstExit_le_of_mem hmem hle'
  exact absurd hstop (not_le.mpr ht.2)

/-! ## The harmonic comparison map -/

/-- The Dirichlet energy density of a map `ψ : Cylinder → M` with respect to the model metric
`ḡ`: the trace `ḡ^{ij}(ψ^*g)_{ij}` of the pulled-back metric, i.e. the Hilbert--Schmidt norm
squared of `dψ`. -/
def dirichletEnergyDensity (g : SmoothRiemannianMetric I M) (ψ : Cylinder → M)
    (hψ : ContMDiff CylinderModel I ∞ ψ)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel I ψ p)) (x : Cylinder) : ℝ :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := CylinderModel) cylinderMetric
    (metricTensorField (I := CylinderModel) (M := Cylinder)
      (Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞) g ψ hψ hinj
        le_rfl (by rw [ENat.coe_top_add_one])) x)

/-- The Dirichlet energy `E(ψ) = ∫ ḡ^{ij}(ψ^*g)_{ij} dμ̄` of a map `ψ : Cylinder → M`
(`paper/generic-type-i.tex`, line 16330: the harmonic map heat flow is the gradient flow of
this energy). -/
def dirichletEnergy (g : SmoothRiemannianMetric I M) (ψ : Cylinder → M)
    (hψ : ContMDiff CylinderModel I ∞ ψ)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel I ψ p)) : ℝ :=
  ∫ x, dirichletEnergyDensity g ψ hψ hinj x ∂cylinderGaussianMeasure

/-- The tension field `τ_{g_src, g_tgt}(φ)` of a smooth map `φ : Cylinder → M` with respect to a
metric `g_src` on `Cylinder` and a metric `g_tgt` on `M`, characterized via the first variation of
the Dirichlet energy over compactly supported smooth variations `Ψ : ℝ → Cylinder → M`
(`paper/generic-type-i.tex`, lines 16330--16360). -/
def IsTargetTensionField (g_src : SmoothRiemannianMetric CylinderModel Cylinder)
    (g_tgt : SmoothRiemannianMetric I M)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (φ : Cylinder → M) (tau : (p : Cylinder) → TangentSpace I (φ p)) : Prop :=
  (∀ (p : Cylinder) (i j : Fin 3),
    g_src.inner p (frame p i) (frame p j) = if i = j then 1 else 0) ∧
  ∀ (R : ℝ) (_hR : 0 < R) (Ψ : ℝ → Cylinder → M)
      (_hΨ : ∀ eps, ContMDiff CylinderModel I ∞ (Ψ eps)),
    (∀ p : Cylinder, Ψ 0 p = φ p) →
    (∀ eps : ℝ, ∀ p : Cylinder, R < |axial p| → Ψ eps p = φ p) →
    deriv (fun eps : ℝ => ∫ p in {q : Cylinder | |axial q| ≤ R},
        ∑ i : Fin 3, g_tgt.inner (Ψ eps p)
          (mfderiv CylinderModel I (Ψ eps) p (frame p i))
          (mfderiv CylinderModel I (Ψ eps) p (frame p i))
        ∂(riemannianVolumeMeasure (I := CylinderModel) (M := Cylinder) g_src)) 0 =
      -2 * ∫ p in {q : Cylinder | |axial q| ≤ R},
        g_tgt.inner (φ p) (tau p)
          (mfderiv 𝓘(ℝ, ℝ) I (fun eps : ℝ => Ψ eps p) 0 (1 : ℝ))
        ∂(riemannianVolumeMeasure (I := CylinderModel) (M := Cylinder) g_src)

/-- The `i`-th coordinate of a model vector in the chart model basis of the cylinder model. -/
noncomputable def cylinderModelCoord (v : CylE)
    (i : Fin (Module.finrank ℝ (CylE))) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis
    (CylE)).repr v i

/-- The chart expression of the tension field of a map `φ : Cylinder → Cylinder` in the
product model, equation
`Σ_i (∇^{g_tgt}_{dφ(e_i)} dφ(e_i) - dφ(∇^{g_src}_{e_i} e_i))`
(`paper/generic-type-i.tex`, lines 16042 and 16330--16360).  This is the coordinate form of the
unweighted Riemannian tension; it is used for the cylinder specialization
`IsTargetTensionFieldCyl`. -/
noncomputable def cylinderChartTensionGen
    (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder)
    (φ : Cylinder → Cylinder) (y : Cylinder)
    (k : Fin (Module.finrank ℝ (CylE))) : ℝ :=
  let z : CylE := extChartAt CylinderModel y y
  let F : (CylE) → (CylE) :=
    fun w => extChartAt CylinderModel (φ y) (φ ((extChartAt CylinderModel y).symm w))
  ∑ i : Fin (Module.finrank ℝ (CylE)), ∑ j : Fin (Module.finrank ℝ (CylE)),
    DifferentialGeometry.Geometry.Operator.chartInvGramMatrix g_src y y i j *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
          (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := CylE) j
            (fun u => cylinderModelCoord (F u) k) w) z
        - ∑ l : Fin (Module.finrank ℝ (CylE)),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g_src y i j l z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv
                (E := CylE) l
                (fun u => cylinderModelCoord (F u) k) z
        + ∑ a : Fin (Module.finrank ℝ (CylE)), ∑ b : Fin (Module.finrank ℝ (CylE)),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g_tgt (φ y) a b k (F z) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv
                (E := CylE) i
                (fun u => cylinderModelCoord (F u) a) z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv
                (E := CylE) j
                (fun u => cylinderModelCoord (F u) b) z)

/-- The tension vector of a map `φ : Cylinder → Cylinder`, assembled from the chart components
in the centered chart basis at `φ y`. -/
noncomputable def cylinderTensionVecGen
    (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder)
    (φ : Cylinder → Cylinder) (y : Cylinder) : TangentSpace CylinderModel (φ y) :=
  ∑ k : Fin (Module.finrank ℝ (CylE)),
    cylinderChartTensionGen g_src g_tgt φ y k •
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
        (I := CylinderModel) (φ y) k

/-- The cylinder-target tension field `τ_{g_src,g_tgt}(φ)`: the frame is orthonormal for the
source metric and `tau` is the classical chart-tension vector.  This is the coordinate form of
the unweighted Riemannian tension used by the harmonic-comparison PDE; the first-variation
characterization with the source Riemannian volume is `IsTargetTensionField` above. -/
def IsTargetTensionFieldCyl (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (φ : Cylinder → Cylinder) (tau : (p : Cylinder) → TangentSpace CylinderModel (φ p)) : Prop :=
  (∀ (p : Cylinder) (i j : Fin 3),
    g_src.inner p (frame p i) (frame p j) = if i = j then 1 else 0) ∧
  ∀ p : Cylinder, tau p = cylinderTensionVecGen g_src g_tgt φ p

theorem cylinderChartTensionGen_id_apply
    (g : SmoothRiemannianMetric CylinderModel Cylinder) (x : Cylinder)
    (k : Fin (Module.finrank ℝ (CylE))) :
    cylinderChartTensionGen g g id x k = 0 := by
  unfold cylinderChartTensionGen
  simp only [id_eq]
  set z : CylE := extChartAt CylinderModel x x
  set F : CylE → CylE :=
    fun w => extChartAt CylinderModel x ((extChartAt CylinderModel x).symm w)
  have hz : z ∈ (extChartAt CylinderModel x).target :=
    (extChartAt CylinderModel x).map_source (mem_extChartAt_source x)
  have htarget_open : IsOpen (extChartAt CylinderModel x).target := isOpen_extChartAt_target x
  have hFz : F z = z := (extChartAt CylinderModel x).right_inv hz
  have hderiv (i a : Fin (Module.finrank ℝ (CylE))) (w : CylE)
      (hw : w ∈ (extChartAt CylinderModel x).target) :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
        (fun u => cylinderModelCoord (F u) a) w = if i = a then 1 else 0 := by
    rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
    have hcongr : fderiv ℝ (fun u => cylinderModelCoord (F u) a) w =
        fderiv ℝ (fun u => cylinderModelCoord u a) w := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [htarget_open.mem_nhds hw] with v hv
      change cylinderModelCoord
          (extChartAt CylinderModel x ((extChartAt CylinderModel x).symm v)) a =
        cylinderModelCoord v a
      rw [(extChartAt CylinderModel x).right_inv hv]
    rw [hcongr]
    let b : Module.Basis (Fin (Module.finrank ℝ (CylE))) ℝ (CylE) :=
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis (CylE)
    have hlin : (fun u : CylE => cylinderModelCoord u a) = fun u => b.coord a u := rfl
    rw [hlin]
    have hf : fderiv ℝ (fun u : CylE => b.coord a u) w =
        (b.coord a).toContinuousLinearMap := by
      change fderiv ℝ (fun u : CylE => (b.coord a).toContinuousLinearMap u) w = _
      rw [(ContinuousLinearMap.hasFDerivAt (b.coord a).toContinuousLinearMap).fderiv]
    rw [hf]
    change (b.coord a) (b i) = _
    rw [Module.Basis.coord_apply]
    exact Module.Basis.repr_self_apply _ _ _
  have hsecond (i j k : Fin (Module.finrank ℝ (CylE))) :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
        (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) j
          (fun u => cylinderModelCoord (F u) k) w) z = 0 := by
    have hconst : (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
        (E := CylE) j (fun u => cylinderModelCoord (F u) k) w) =ᶠ[𝓝 z]
          (fun _ => if j = k then 1 else 0) := by
      filter_upwards [htarget_open.mem_nhds hz] with w hw
      rw [hderiv j k w hw]
    rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
    have hzero : fderiv ℝ (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
        (E := CylE) j (fun u => cylinderModelCoord (F u) k) w) z = 0 := by
      rw [hconst.fderiv_eq]
      simp
    rw [hzero]
    simp
  have hsum1 (i j k : Fin (Module.finrank ℝ (CylE))) :
      (∑ l : Fin (Module.finrank ℝ (CylE)),
          DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j l z *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) l
              (fun u => cylinderModelCoord (F u) k) z)
        = DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k z := by
    have hkk : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) k
        (fun u => cylinderModelCoord (F u) k) z = 1 := by
      simpa using hderiv k k z hz
    rw [Finset.sum_eq_single k]
    · rw [hkk]
      ring
    · intro b _ hb
      have hbk : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) b
          (fun u => cylinderModelCoord (F u) k) z = 0 := by
        simpa [hb] using hderiv b k z hz
      rw [hbk]
      ring
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hsum2 (i j k : Fin (Module.finrank ℝ (CylE))) :
      (∑ a : Fin (Module.finrank ℝ (CylE)),
          ∑ b : Fin (Module.finrank ℝ (CylE)),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g x a b k z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
                (fun u => cylinderModelCoord (F u) a) z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) j
                (fun u => cylinderModelCoord (F u) b) z)
        = DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k z := by
    have hii : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
        (fun u => cylinderModelCoord (F u) i) z = 1 := by
      simpa using hderiv i i z hz
    rw [Finset.sum_eq_single i]
    · rw [hii]
      simp only [mul_one]
      have hjj : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) j
          (fun u => cylinderModelCoord (F u) j) z = 1 := by
        simpa using hderiv j j z hz
      rw [Finset.sum_eq_single j]
      · rw [hjj]
        ring
      · intro b _ hb
        have hjb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) j
            (fun u => cylinderModelCoord (F u) b) z = 0 := by
          simpa [Ne.symm hb] using hderiv j b z hz
        rw [hjb]
        ring
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro b _
      have hia : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
          (fun u => cylinderModelCoord (F u) a) z = 0 := by
        simpa [Ne.symm ha] using hderiv i a z hz
      rw [hia]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hterm (i j k : Fin (Module.finrank ℝ (CylE))) :
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
          (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) j
            (fun u => cylinderModelCoord (F u) k) w) z
        - ∑ l : Fin (Module.finrank ℝ (CylE)),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j l z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) l
                (fun u => cylinderModelCoord (F u) k) z
        + ∑ a : Fin (Module.finrank ℝ (CylE)),
            ∑ b : Fin (Module.finrank ℝ (CylE)),
              DifferentialGeometry.Geometry.Operator.chartChristoffel g x a b k (F z) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) i
                  (fun u => cylinderModelCoord (F u) a) z *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := CylE) j
                  (fun u => cylinderModelCoord (F u) b) z) = 0 := by
    rw [hsecond i j k, hsum1 i j k, hFz, hsum2 i j k]
    ring
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [hterm i j k, mul_zero]

/-- The chart tension of the identity self-map of the model cylinder is zero. -/
theorem cylinderTensionVecGen_id_eq_zero
    (g : SmoothRiemannianMetric CylinderModel Cylinder) (x : Cylinder) :
    cylinderTensionVecGen g g (id : Cylinder → Cylinder) x = 0 := by
  unfold cylinderTensionVecGen
  apply Finset.sum_eq_zero
  intro k _
  rw [cylinderChartTensionGen_id_apply]
  simp only [zero_smul]

/-- The tension field of the identity map `(Cyl, g) → (Cyl, g)` is zero. -/
theorem targetTensionFieldCyl_identity_zero
    (g : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (hframe : ∀ (p : Cylinder) (i j : Fin 3),
      g.inner p (frame p i) (frame p j) = if i = j then 1 else 0) :
    IsTargetTensionFieldCyl g g frame (id : Cylinder → Cylinder) 0 := by
  refine ⟨hframe, ?_⟩
  intro p
  rw [cylinderTensionVecGen_id_eq_zero]
  rfl

/-- The tension field `τ_{g_src, g_tgt}(ψ)` of a smooth map `ψ : M → M` between two metrics on a
closed manifold `M`, characterized via the first variation of the Dirichlet energy against
`g_src`'s Riemannian volume measure. -/
def IsClosedTensionField (g_src g_tgt : SmoothRiemannianMetric I M)
    (frame : (x : M) → Fin (Module.finrank ℝ E) → TangentSpace I x)
    (ψ : M → M) (tau : (x : M) → TangentSpace I (ψ x)) : Prop :=
  (∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
    g_src.inner x (frame x i) (frame x j) = if i = j then 1 else 0) ∧
  ∀ (Ψ : ℝ → M → M) (_hΨ : ∀ eps, ContMDiff I I ∞ (Ψ eps)),
    (∀ x : M, Ψ 0 x = ψ x) →
    deriv (fun eps : ℝ => ∫ x,
        ∑ i : Fin (Module.finrank ℝ E), g_tgt.inner (Ψ eps x)
          (mfderiv I I (Ψ eps) x (frame x i))
          (mfderiv I I (Ψ eps) x (frame x i))
        ∂riemannianVolumeMeasure (I := I) (M := M) g_src) 0 =
      -2 * ∫ x, g_tgt.inner (ψ x) (tau x)
        (mfderiv 𝓘(ℝ, ℝ) I (fun eps : ℝ => Ψ eps x) 0 (1 : ℝ))
        ∂riemannianVolumeMeasure (I := I) (M := M) g_src

/-- The Dirichlet energy density of a map `ψ : Cylinder → M`, with source metric `g_src` on
the cylinder and target metric `g_tgt` on `M`: the trace `g_src^{ij}(ψ^*g_tgt)_{ij}`, i.e. the
Hilbert--Schmidt norm squared of `dψ`. -/
def dirichletEnergyDensityWithSource (g_src : SmoothRiemannianMetric CylinderModel Cylinder)
    (g_tgt : SmoothRiemannianMetric I M) (ψ : Cylinder → M)
    (hψ : ContMDiff CylinderModel I ∞ ψ)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel I ψ p)) (x : Cylinder) : ℝ :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := CylinderModel) g_src
    (metricTensorField (I := CylinderModel) (M := Cylinder)
      (Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞) g_tgt ψ hψ hinj
        le_rfl (by rw [ENat.coe_top_add_one])) x)

/-- The Dirichlet energy `E(ψ) = ∫ g_src^{ij}(ψ^*g_tgt)_{ij} dVol_{g_src}` of a map
`ψ : Cylinder → M`, varied against the Riemannian volume measure of the source metric. This is
the energy whose gradient is the unweighted tension field `τ_{g_src,g_tgt}` of
`paper/generic-type-i.tex`, lines 16042 and 16330--16360. -/
def dirichletEnergyWithSource (g_src : SmoothRiemannianMetric CylinderModel Cylinder)
    (g_tgt : SmoothRiemannianMetric I M) (ψ : Cylinder → M)
    (hψ : ContMDiff CylinderModel I ∞ ψ)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel I ψ p)) : ℝ :=
  ∫ x, dirichletEnergyDensityWithSource g_src g_tgt ψ hψ hinj x
    ∂(riemannianVolumeMeasure (I := CylinderModel) (M := Cylinder) g_src)

/-- Cylinder-target specialization of `dirichletEnergyDensityWithSource`. -/
def dirichletEnergyDensityWithSourceCyl
    (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder) (ψ : Cylinder → Cylinder)
    (hψ : ContMDiff CylinderModel CylinderModel ∞ ψ)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel ψ p))
    (x : Cylinder) : ℝ :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := CylinderModel) g_src
    (metricTensorField (I := CylinderModel) (M := Cylinder)
      (Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞) g_tgt ψ hψ hinj
        le_rfl (by rw [ENat.coe_top_add_one])) x)

/-- Cylinder-target specialization of `dirichletEnergyWithSource`: the Dirichlet energy of a
map `ψ : Cylinder → Cylinder` against the Riemannian volume measure of `g_src`. -/
def dirichletEnergyWithSourceCyl
    (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder) (ψ : Cylinder → Cylinder)
    (hψ : ContMDiff CylinderModel CylinderModel ∞ ψ)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel ψ p)) : ℝ :=
  ∫ x, dirichletEnergyDensityWithSourceCyl g_src g_tgt ψ hψ hinj x
    ∂(riemannianVolumeMeasure (I := CylinderModel) (M := Cylinder) g_src)

/-- The harmonic comparison map of `lem:signed-long-harmonic` and
`lem:stopped-chart-overlap` (`paper/generic-type-i.tex`, lines 16042, 16308--16360 and
17299--17313).

The manuscript's forward equation is solved *from target-chart coordinates into
reference-chart coordinates*:
`∂_s u(s) = τ_{Q₁,Q₀}(u(s)) + du(s)(V₁) - V₀ ∘ u(s)`, where
`Q_i = e^s F_{i,s}^* g_i(t_s)` are the two chart metrics.  The map `u` is therefore
target-to-reference, with tension `τ_{Q₁,Q₀}`.  The map used by the stopped-chart pullback is
its inverse `φ_s`, reference-to-target, which is recorded in `toFun` via
`toFun s p = F_{1,s}(u(s)^{-1}(p))`; `chart0`, `chart1` are the reference and target charts
`F_{0,s}`, `F_{1,s}`.

The structure also:
- joins at time `S ∈ (0, H)` to an actual earlier physical Bamler--Kleiner comparison map
  `earlierPhys : ℝ → M → M` with `earlierPhys 0 = id` whose inverse solves the physical
  inverse harmonic map heat flow `∂_t (Ψ_t⁻¹) = τ_{g1(t), g0(t)}(Ψ_t⁻¹)` on `[0, t_{S+1}]`;
- satisfies `earlier s p = earlierPhys (rescaledTime s) (chart0 s p)`;
- agrees with `earlier` at the joining slice `S` on `{|x| ≤ joinRadius}`;
- has energy monotonicity for the target-to-reference map `u` against the source volume
  `dVol_{Q₁}`. -/
structure HarmonicComparisonMap (g0 g1 : ℝ → SmoothRiemannianMetric I M) where
  /-- The joining time `S = a₀ log(1/γ)`. -/
  S : ℝ
  S_pos : 0 < S
  /-- The final comparison time `H = D log(1/γ)`. -/
  H : ℝ
  H_pos : 0 < H
  S_lt_H : S < H
  /-- The reference chart family `F_{0,s}` of the source flow `g0`. -/
  chart0 : ℝ → Cylinder → M
  chart0_smooth : ∀ s : ℝ, ContMDiff CylinderModel I ∞ (chart0 s)
  chart0_immersion : ∀ s p, Function.Injective (mfderiv CylinderModel I (chart0 s) p)
  /-- The material velocity `V_0(s)` of the reference chart family `chart0`. -/
  V0 : ℝ → (p : Cylinder) → TangentSpace CylinderModel p
  chart0_vel : ∀ (s : ℝ) (p : Cylinder),
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s' : ℝ => chart0 s' p) s
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (mfderiv CylinderModel I (chart0 s) p (V0 s p)))
  /-- The target chart family `F_{1,s}` of the target flow `g1`. -/
  chart1 : ℝ → Cylinder → M
  chart1_smooth : ∀ s : ℝ, ContMDiff CylinderModel I ∞ (chart1 s)
  chart1_immersion : ∀ s p, Function.Injective (mfderiv CylinderModel I (chart1 s) p)
  /-- The material velocity `V_1(s)` of the target chart family `chart1`. -/
  V1 : ℝ → (p : Cylinder) → TangentSpace CylinderModel p
  chart1_vel : ∀ (s : ℝ) (p : Cylinder),
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s' : ℝ => chart1 s' p) s
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (mfderiv CylinderModel I (chart1 s) p (V1 s p)))
  /-- The target-to-reference map `u_s` solving the forward equation. -/
  u : ℝ → Cylinder → Cylinder
  u_smooth : ∀ s : ℝ, ContMDiff CylinderModel CylinderModel ∞ (u s)
  u_immersion : ∀ s p, Function.Injective (mfderiv CylinderModel CylinderModel (u s) p)
  /-- The inverse `u_s^{-1}` of the target-to-reference map. -/
  u_inv : ℝ → Cylinder → Cylinder
  u_inv_smooth : ∀ s : ℝ, ContMDiff CylinderModel CylinderModel ∞ (u_inv s)
  u_left_inv : ∀ s p, u_inv s (u s p) = p
  u_right_inv : ∀ s p, u s (u_inv s p) = p
  /-- The map `φ_s = F_{1,s} ∘ u_s^{-1}` used by the stopped-chart pullback. -/
  toFun : ℝ → Cylinder → M
  smooth : ∀ s : ℝ, ContMDiff CylinderModel I ∞ (toFun s)
  immersion : ∀ s p, Function.Injective (mfderiv CylinderModel I (toFun s) p)
  /-- The binding of the inverse map to the target chart: `φ_s(p) = F_{1,s}(u_s^{-1}(p))`. -/
  toFun_eq : ∀ (s : ℝ) (p : Cylinder), toFun s p = chart1 s (u_inv s p)
  /-- The normalized time `t_s = 1 - e^{-s}` at which the map is taken. -/
  time : ℝ → ℝ
  time_eq : ∀ s : ℝ, time s = rescaledTime s
  /-- The actual earlier physical Bamler--Kleiner comparison map `Ψ_{BK}(t)` on `M` with initial
  identity `Ψ_{BK}(0) = id` whose inverse solves harmonic map heat flow on `[0, t_{S+1}]`. -/
  earlierPhys : ℝ → M → M
  earlierPhys_inv : ℝ → M → M
  earlierPhys_smooth : ∀ t ∈ Set.Icc (0 : ℝ) (rescaledTime (S + 1)),
    ContMDiff I I ∞ (earlierPhys t) ∧ ContMDiff I I ∞ (earlierPhys_inv t)
  earlierPhys_init : ∀ x : M, earlierPhys 0 x = x
  earlierPhys_bijective : ∀ t ∈ Set.Icc (0 : ℝ) (rescaledTime (S + 1)),
    Function.LeftInverse (earlierPhys_inv t) (earlierPhys t) ∧
    Function.RightInverse (earlierPhys_inv t) (earlierPhys t)
  /-- Inverse harmonic map heat flow for the earlier Bamler--Kleiner comparison (`paper:13374`). -/
  earlierPhys_hmhf : ∀ t ∈ Set.Icc (0 : ℝ) (rescaledTime (S + 1)),
    ∃ (frame : (x : M) → Fin (Module.finrank ℝ E) → TangentSpace I x)
      (tau : (x : M) → TangentSpace I (earlierPhys_inv t x)),
      IsClosedTensionField (g1 t) (g0 t) frame (earlierPhys_inv t) tau ∧
      ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t' : ℝ => earlierPhys_inv t' x) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (tau x))
  /-- The earlier comparison pulled back to the reference cylinder: `Ψ_{BK}(t_s) ∘ F_{0,s}`. -/
  earlier : ℝ → Cylinder → M
  earlier_eq : ∀ (s : ℝ) (p : Cylinder),
    earlier s p = earlierPhys (rescaledTime s) (chart0 s p)
  /-- The axial radius of the tube on which `toFun` and `earlier` coincide at the joining slice
  `S` (`paper:16332--16343`). -/
  joinRadius : ℝ
  joinRadius_pos : 0 < joinRadius
  /-- Exact agreement with the earlier Bamler--Kleiner comparison at the joining slice `S` on the
  joining tube `{|x| ≤ joinRadius}`. -/
  agrees_at_join : ∀ p : Cylinder, |axial p| ≤ joinRadius → toFun S p = earlier S p
  /-- The pulled-back target metric `φ_s^* g_1(t_s)` at each time. -/
  pulledBack : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  pulledBack_eq : ∀ s : ℝ, pulledBack s =
    Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞)
      (g1 (rescaledTime s)) (toFun s) (smooth s) (immersion s) le_rfl
      (by rw [ENat.coe_top_add_one])
  /-- The rescaled target-to-reference harmonic map heat flow equation on `[S, H]`
  (`paper:16042, 16308--16360`):
  `∂_s u(s)(p) = τ_{Q₁,Q₀}(u(s))(p) + du(s)(V₁(s)(p)) - V₀(s)(u(s)(p))`, where
  `Q_i = e^s F_{i,s}^* g_i(t_s)`.  The source metric of the tension is the target chart metric
  `Q₁`, and the target metric is the reference chart metric `Q₀`. -/
  hmhf : ∀ s ∈ Set.Icc S H,
    let Q0s : SmoothRiemannianMetric CylinderModel Cylinder :=
      chartPullback g0 (chart0 s) (chart0_smooth s) (chart0_immersion s) s
    let Q1s : SmoothRiemannianMetric CylinderModel Cylinder :=
      chartPullback g1 (chart1 s) (chart1_smooth s) (chart1_immersion s) s
    ∃ (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
      (tau : (p : Cylinder) → TangentSpace CylinderModel (u s p)),
      IsTargetTensionFieldCyl Q1s Q0s frame (u s) tau ∧
      ∀ p : Cylinder, HasMFDerivAt 𝓘(ℝ, ℝ) CylinderModel (fun s' : ℝ => u s' p) s
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (tau p + mfderiv CylinderModel CylinderModel (u s) p (V1 s p)
            - V0 s (u s p)))
  /-- Energy monotonicity of the target-to-reference harmonic map heat flow on `[S, H]`,
  against the source metric `Q₁`. -/
  energy_monotone : ∀ s₁ s₂ : ℝ, S ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ H →
    let Q0₁ : SmoothRiemannianMetric CylinderModel Cylinder :=
      chartPullback g0 (chart0 s₁) (chart0_smooth s₁) (chart0_immersion s₁) s₁
    let Q1₁ : SmoothRiemannianMetric CylinderModel Cylinder :=
      chartPullback g1 (chart1 s₁) (chart1_smooth s₁) (chart1_immersion s₁) s₁
    let Q0₂ : SmoothRiemannianMetric CylinderModel Cylinder :=
      chartPullback g0 (chart0 s₂) (chart0_smooth s₂) (chart0_immersion s₂) s₂
    let Q1₂ : SmoothRiemannianMetric CylinderModel Cylinder :=
      chartPullback g1 (chart1 s₂) (chart1_smooth s₂) (chart1_immersion s₂) s₂
    dirichletEnergyWithSourceCyl Q1₂ Q0₂ (u s₂) (u_smooth s₂) (u_immersion s₂) ≤
      dirichletEnergyWithSourceCyl Q1₁ Q0₁ (u s₁) (u_smooth s₁) (u_immersion s₁)

namespace HarmonicComparisonMap

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [IsManifold I 1 M]
  [CompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- Inverse-map relation used by the stopped-chart pullback: the reference-to-target map
`toFun` evaluated at `u_s(z)` is the target chart at `z`. -/
lemma toFun_u {g0 g1 : ℝ → SmoothRiemannianMetric I M} (c : HarmonicComparisonMap g0 g1)
    (s : ℝ) (z : Cylinder) : c.toFun s (c.u s z) = c.chart1 s z := by
  rw [c.toFun_eq, c.u_left_inv]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [IsManifold I 1 M]
  [CompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The same inverse-map relation in the other direction: `u_s` evaluated at `u_s^{-1}(p)` is
`p`. -/
lemma u_uInv {g0 g1 : ℝ → SmoothRiemannianMetric I M} (c : HarmonicComparisonMap g0 g1)
    (s : ℝ) (p : Cylinder) : c.u s (c.u_inv s p) = p := c.u_right_inv s p

end HarmonicComparisonMap

/-- The two fixed axial tests `ρ, ψ` of `prop:test` (`paper/generic-type-i.tex`, lines
16980--17010). `ρ` is a smooth nonnegative weight supported in the central subslab with
`∫ρ dμ̄ = 1`; `P` is the axial profile `x` in the absence of axial reflection and `x² - 2` on
the reflected quotient; `ψ = ρ (P - m)` with `m = ∫ρ P dμ̄`. -/
structure ScalarTestPair where
  /-- The weight `ρ`. -/
  rho : Cylinder → ℝ
  /-- The axial profile `P`. -/
  profile : Cylinder → ℝ
  rho_smooth : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ rho
  rho_nonneg : ∀ p : Cylinder, 0 ≤ rho p
  /-- The normalization `∫ ρ dμ̄ = 1`. -/
  rho_mass : ∫ p, rho p ∂cylinderGaussianMeasure = 1
  /-- The support is contained in the open central subslab `{|x| < 1}`. -/
  support : ∀ p : Cylinder, rho p ≠ 0 → |axial p| < 1
  /-- `P = x` or `P = x² - 2` according to the quotient. -/
  profile_eq : (∀ p : Cylinder, profile p = axial p) ∨
    (∀ p : Cylinder, profile p = axial p ^ 2 - 2)

namespace ScalarTestPair

/-- The mean `m = ∫ρ P dμ̄` of `prop:test` (line 17005). -/
def mean (T : ScalarTestPair) : ℝ := ∫ p, T.rho p * T.profile p ∂cylinderGaussianMeasure

/-- The test `ψ = ρ (P - m)` of `prop:test` (line 17005), defined from `ρ` and `P`. -/
def psi (T : ScalarTestPair) (p : Cylinder) : ℝ := T.rho p * (T.profile p - T.mean)

/-- The variance `σ² = ∫ρ(P - m)² dμ̄` of `prop:test` (line 17006), which is positive. -/
def variance (T : ScalarTestPair) : ℝ :=
  ∫ p, T.rho p * (T.profile p - T.mean) ^ 2 ∂cylinderGaussianMeasure

/-- The manuscript's normalized early shape test
`ψ_i = -ρ (P - m) / ∫ ρ (P - m)² dμ = -T.psi / T.variance`
(`paper/generic-type-i.tex:14152`), normalized so that its shape response coefficient is `+1`
rather than `-T.variance`. -/
def psiNormalized (T : ScalarTestPair) (p : Cylinder) : ℝ :=
  -(T.psi p) / T.variance

end ScalarTestPair

/-- The finite-difference scalar test functional `M_η(Q, G) = ∫ η (R(G) - R(Q)) dμ̄` of
`prop:test` (`paper/generic-type-i.tex`, line 16985). -/
def scalarTestFunctional (η : Cylinder → ℝ)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  ∫ p, η p * (metricScalarAt (I := CylinderModel) (M := Cylinder) G p
    - metricScalarAt (I := CylinderModel) (M := Cylinder) Q p) ∂cylinderGaussianMeasure

/-- The maximum `M_s = max_η |∫η(R(G_s) - R(Q_s)) dμ̄|` over the two tests of `prop:test`
(`paper/generic-type-i.tex`, line 17070). -/
def twoTestMaximum (T : ScalarTestPair)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  max |scalarTestFunctional T.rho Q G| |scalarTestFunctional T.psi Q G|

/-- The fast secant `h = (b' - b)/γ` of `lem:uniform-fast-secants`
(`paper/generic-type-i.tex`, lines 17546--17550 and 17846--17850), as a symmetric two-tensor
on the underlying manifold. -/
def fastSecant {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (b b' : SymmTensor02Field I M) (γ : ℝ) : SymmTensor02Field I M :=
  (γ⁻¹) • (b' - b)

end Comparison

end GenericTypeI
