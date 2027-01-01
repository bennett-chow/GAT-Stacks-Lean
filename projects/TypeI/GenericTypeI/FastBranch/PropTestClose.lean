/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.FastBranch.PropTest
public import DGExt.Geometry.Curvature.WarpedProduct.CylinderScalar

/-!
# Closing the model computations in Section 15 `prop:test`

This file builds on `GenericTypeI.FastBranch.PropTest` and on
`DGExt.Geometry.Curvature.WarpedProduct.CylinderScalar`.  It defines the
linearized scalar-curvature operator
`DR_ḡ(h) = -Δ(tr h) + div(div h) - ⟨h, Ric_ḡ⟩`, and records the exact
scalar-curvature derivatives along the literal axial model paths used in
`prop:test` (`paper/generic-type-i.tex`, lines 16990--17036):

* the axial path derivative with `D_ḡ(dx²) = 0`;
* the constant-coefficient case, whose value is `-1`;
* the profile path values for `P = x` and `P = x² - 2`.

These are path/germ derivatives.  The file does **not** prove that
`linearizedScalarCurvature` itself evaluates to those values, nor the
Fischer--Marsden adjoint identity.

The general axial formula is obtained by transferring the literal axial path of
`CylinderScalar` from the warped-product model to the `Cylinder` type used in the
statements.  The profiles are localized by a smooth cutoff which equals one on the
central slab `{|x| < 1}`; the cutoff is only a device for applying the global
boundedness hypothesis of `literalAxialPath`, since the scalar-curvature formula at a
point depends only on the local values of the warp coefficient and its first two
derivatives.

The nonlinear Taylor remainder, the Fischer--Marsden adjoint identity, the uniform
column inverse, and the two headline theorems are not claimed here.  `the project notes`
records the exact remaining analytic inputs.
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
open scoped ENNReal Topology BigOperators Manifold ContDiff RealInnerProductSpace
  EuclideanSpace

namespace GenericTypeI

/-- The axial linearized scalar-curvature expression
`-u - 2 u''` of `paper/generic-type-i.tex`, line 17010, for an axial warp
coefficient `u`.  This is the value of `DR_ḡ(u g_S)` at axial coordinate `x`. -/
def axialLinearizedScalar (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -u x - 2 * deriv (deriv u) x

/-- The metric trace `tr_ḡ A = ḡ^{ij} A_{ij}` of a symmetric two-tensor on the cylinder. -/
noncomputable def cylinderTensorTrace (A : CylinderTensor 2) (p : Cylinder) : ℝ :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := CylinderModel)
    cylinderMetric (A p)

/-- The trace of the metric tensor itself is the dimension, `3`. -/
lemma cylinderTensorTrace_metric (p : Cylinder) :
    cylinderTensorTrace
      (metricTensorField (I := CylinderModel) cylinderMetric) p = 3 := by
  unfold cylinderTensorTrace
  rw [DifferentialGeometry.Tensor.RSTensor.metricTensorField_eq_metricTensor0S]
  rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_metric]
  norm_num [CylinderModel, Module.finrank_prod]

/-- The trace is linear under multiplication of a tensor field by a scalar function. -/
lemma cylinderTensorTrace_smulByFun (φ : Cylinder → ℝ)
    (hφ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ φ) (A : CylinderTensor 2) (p : Cylinder) :
    cylinderTensorTrace (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) φ hφ A) p =
      φ p * cylinderTensorTrace A p := by
  unfold cylinderTensorTrace
  rw [tensor0SField_smulByFun_apply]
  rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_smul]

/-- The frozen first-two trace is additive in the remaining one-vector tail. -/
lemma freezeFirstTwo0S_add_tail {p : Cylinder}
    (T : Tensor0SSpace (𝕜 := ℝ) (I := CylinderModel) (M := Cylinder) 3 p)
    (v w : TangentSpace CylinderModel p) :
    DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
        (fun _ : Fin 1 => v + w) =
      DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
          (fun _ : Fin 1 => v) +
        DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
          (fun _ : Fin 1 => w) := by
  ext u
  have hu : u = DifferentialGeometry.Geometry.Curvature.vec2 (u 0) (u 1) := by
    funext i
    fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [hu]
  simp only [DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S_apply]
  have hinput (X Y : TangentSpace CylinderModel p) (z : TangentSpace CylinderModel p) :
      DifferentialGeometry.Geometry.Operator.metricTraceInput (I := CylinderModel)
          X Y (fun _ : Fin 1 => z) =
        DifferentialGeometry.Geometry.Curvature.vec3 X Y z := by
    funext i
    fin_cases i
    · rfl
    · change Fin.cases X (fun i => Fin.cases Y (fun x => z) i) (Fin.succ 0) = Y
      rw [Fin.cases_succ, Fin.cases_zero]
    · change Fin.cases X (fun i => Fin.cases Y (fun x => z) i)
          (Fin.succ (Fin.succ 0)) = z
      rw [Fin.cases_succ, Fin.cases_succ]
  rw [hinput]
  change T (DifferentialGeometry.Geometry.Curvature.vec3 (u 0) (u 1) (v + w)) =
    (DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
        (fun _ : Fin 1 => v))
      (DifferentialGeometry.Geometry.Curvature.vec2 (u 0) (u 1)) +
    (DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
        (fun _ : Fin 1 => w))
      (DifferentialGeometry.Geometry.Curvature.vec2 (u 0) (u 1))
  rw [DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S_apply,
    DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S_apply]
  rw [hinput, hinput]
  rw [← DifferentialGeometry.Geometry.Curvature.vec3_update_two (I := CylinderModel)
    (u 0) (u 1) v (v + w)]
  have h := T.map_update_add
    (DifferentialGeometry.Geometry.Curvature.vec3 (I := CylinderModel)
      (u 0) (u 1) v) 2 v w
  simpa [Function.update_eq_self,
    DifferentialGeometry.Geometry.Curvature.vec3_update_two] using h



/-- The frozen first-two trace is homogeneous in the remaining one-vector tail. -/
lemma freezeFirstTwo0S_smul_tail {p : Cylinder}
    (T : Tensor0SSpace (𝕜 := ℝ) (I := CylinderModel) (M := Cylinder) 3 p)
    (c : ℝ) (v : TangentSpace CylinderModel p) :
    DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
        (fun _ : Fin 1 => c • v) =
      c • DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S (I := CylinderModel) T
          (fun _ : Fin 1 => v) := by
  ext u
  have hu : u = DifferentialGeometry.Geometry.Curvature.vec2 (u 0) (u 1) := by
    funext i
    fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [hu]
  simp only [DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S_apply]
  have hinput (X Y : TangentSpace CylinderModel p) (z : TangentSpace CylinderModel p) :
      DifferentialGeometry.Geometry.Operator.metricTraceInput (I := CylinderModel)
          X Y (fun _ : Fin 1 => z) =
        DifferentialGeometry.Geometry.Curvature.vec3 X Y z := by
    funext i
    fin_cases i
    · rfl
    · change Fin.cases X (fun i => Fin.cases Y (fun x => z) i) (Fin.succ 0) = Y
      rw [Fin.cases_succ, Fin.cases_zero]
    · change Fin.cases X (fun i => Fin.cases Y (fun x => z) i)
          (Fin.succ (Fin.succ 0)) = z
      rw [Fin.cases_succ, Fin.cases_succ]
  rw [smul_apply]
  rw [DifferentialGeometry.Geometry.Operator.freezeFirstTwo0S_apply]
  rw [hinput, hinput]
  change T (DifferentialGeometry.Geometry.Curvature.vec3 (u 0) (u 1) (c • v)) =
    c • T (DifferentialGeometry.Geometry.Curvature.vec3 (u 0) (u 1) v)
  rw [← DifferentialGeometry.Geometry.Curvature.vec3_update_two (I := CylinderModel)
    (u 0) (u 1) v (c • v)]
  have h := T.map_update_smul
    (DifferentialGeometry.Geometry.Curvature.vec3 (I := CylinderModel)
      (u 0) (u 1) v) 2 c v
  simpa [Function.update_eq_self,
    DifferentialGeometry.Geometry.Curvature.vec3_update_two] using h

/-- The first-two metric trace is additive in its one-vector tail. -/
lemma metricTraceFirstTwo0SAt_add_tail {p : Cylinder}
    (T : Tensor0SSpace (𝕜 := ℝ) (I := CylinderModel) (M := Cylinder) 3 p)
    (v w : TangentSpace CylinderModel p) :
    DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
        (I := CylinderModel) cylinderMetric T (fun _ : Fin 1 => v + w) =
      DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
          (I := CylinderModel) cylinderMetric T (fun _ : Fin 1 => v) +
        DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
          (I := CylinderModel) cylinderMetric T (fun _ : Fin 1 => w) := by
  unfold DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
  rw [freezeFirstTwo0S_add_tail]
  exact DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_add
    (I := CylinderModel) cylinderMetric _ _

/-- The first-two metric trace is homogeneous in its one-vector tail. -/
lemma metricTraceFirstTwo0SAt_smul_tail {p : Cylinder}
    (T : Tensor0SSpace (𝕜 := ℝ) (I := CylinderModel) (M := Cylinder) 3 p)
    (c : ℝ) (v : TangentSpace CylinderModel p) :
    DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
        (I := CylinderModel) cylinderMetric T (fun _ : Fin 1 => c • v) =
      c * DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
        (I := CylinderModel) cylinderMetric T (fun _ : Fin 1 => v) := by
  unfold DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
  rw [freezeFirstTwo0S_smul_tail]
  exact DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_smul
    (I := CylinderModel) cylinderMetric c _

/-- The one-form `v ↦ ∑_i (∇_{e_i}h)(e_i,v)` representing `div h` before sharpening. -/
noncomputable def tensorDivergenceForm (h : CylinderTensor 2) (p : Cylinder) :
    TangentSpace CylinderModel p →ₗ[ℝ] ℝ where
  toFun v := DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
    (I := CylinderModel) cylinderMetric
    (DifferentialGeometry.CheegerGromovCompactness.iterCov (I := CylinderModel)
      cylinderMetric 2 h 1 p) (fun _ => v)
  map_add' v w := metricTraceFirstTwo0SAt_add_tail _ v w
  map_smul' c v := metricTraceFirstTwo0SAt_smul_tail _ c v

/-- The metric divergence of a symmetric two-tensor, obtained by sharpening
`tensorDivergenceForm` with `metricSharp`. -/
noncomputable def tensorDivergence (h : CylinderTensor 2) (p : Cylinder) :
    TangentSpace CylinderModel p :=
  DifferentialGeometry.Geometry.Operator.metricSharp (I := CylinderModel)
    cylinderMetric p (tensorDivergenceForm h p)

/-- The scalar `div(div h)` of a symmetric two-tensor. -/
noncomputable def tensorDivergenceDivergence (h : CylinderTensor 2) (p : Cylinder) : ℝ :=
  DifferentialGeometry.Geometry.Operator.divergence (I := CylinderModel)
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := CylinderModel)
      cylinderMetric) (tensorDivergence h) p

/-- The Ricci contraction `<h, Ric_ḡ>` at a point. -/
noncomputable def cylinderRicciContraction (h : CylinderTensor 2) (p : Cylinder) : ℝ :=
  DifferentialGeometry.Tensor0SBundle.inner0S (I := CylinderModel) cylinderMetric p 2
    (h p)
    (DifferentialGeometry.Geometry.Curvature.metricRicciAt
      (I := CylinderModel) cylinderMetric p)

/-- The genuine linearized scalar-curvature operator
`DR_ḡ(h) = -Δ(tr h) + div(div h) - ⟨h, Ric_ḡ⟩` on `CylinderTensor 2`
(`paper/generic-type-i.tex`, lines 16990--17036). -/
noncomputable def linearizedScalarCurvature (h : CylinderTensor 2) (p : Cylinder) : ℝ :=
  - DifferentialGeometry.Geometry.Operator.laplacian (I := CylinderModel)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := CylinderModel)
        cylinderMetric) cylinderMetric (fun q => cylinderTensorTrace h q) p
    + tensorDivergenceDivergence h p - cylinderRicciContraction h p

/-- The product-profile `P(x) = x` of the non-reflected case. -/
def axialProductProfile (x : ℝ) : ℝ := x

/-- The reflected-profile `P(x) = x² - 2` of the quotient case. -/
def axialReflectedProfile (x : ℝ) : ℝ := x ^ 2 - 2

/-- A fixed point of the round sphere, used to turn an axial function on
`Cylinder = S² × ℝ` into a function of the axial coordinate. -/
def baseCylinderSpherePoint : CylinderSphere :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The axial profile of a test pair, read as a function of the axial coordinate. -/
def axialProfileOnReal (T : ScalarTestPair) (x : ℝ) : ℝ :=
  T.profile (baseCylinderSpherePoint, x)

/-- A smooth cutoff which is identically one on `{|x| < 1}` and vanishes for
`|x| > 2`.  It localizes an unbounded profile to a bounded coefficient for the
literal axial path. -/
def axialProfileCutoff (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  P x * Real.smoothTransition ((4 - x ^ 2) / 2)

lemma axialProductProfile_contDiff : ContDiff ℝ ∞ axialProductProfile := by
  unfold axialProductProfile
  exact contDiff_id

lemma axialReflectedProfile_contDiff : ContDiff ℝ ∞ axialReflectedProfile := by
  unfold axialReflectedProfile
  exact (contDiff_id.pow 2).sub contDiff_const

lemma deriv_deriv_axialReflectedProfile (x : ℝ) :
    deriv (deriv axialReflectedProfile) x = 2 := by
  unfold axialReflectedProfile
  rw [show deriv (fun y : ℝ => y ^ 2 - 2) = fun y => 2 * y by
    funext y
    change deriv ((fun z : ℝ => z ^ 2) - (fun _ : ℝ => 2)) y = 2 * y
    rw [deriv_sub (differentiableAt_id.pow 2) (differentiableAt_const 2),
      deriv_pow_field, deriv_const]
    norm_num]
  simp

lemma axialProfileCutoff_contDiff (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (axialProfileCutoff P) := by
  unfold axialProfileCutoff
  exact hP.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const 2))

lemma axialProfileCutoff_eq_of_abs_lt_one (P : ℝ → ℝ) {x : ℝ} (hx : |x| < 1) :
    axialProfileCutoff P x = P x := by
  unfold axialProfileCutoff
  have harg : 1 ≤ (4 - x ^ 2) / 2 := by
    have hx2 : x ^ 2 < 1 := by
      nlinarith [abs_nonneg x, abs_lt.1 hx]
    nlinarith
  rw [Real.smoothTransition.one_of_one_le harg, mul_one]

lemma axialProfileCutoff_eventuallyEq_of_abs_lt_one (P : ℝ → ℝ) {x : ℝ}
    (hx : |x| < 1) :
    axialProfileCutoff P =ᶠ[𝓝 x] P := by
  have hmem : {y : ℝ | |y| < 1} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  filter_upwards [hmem] with y hy
  exact axialProfileCutoff_eq_of_abs_lt_one P hy

lemma abs_axialProductProfile_le_two {x : ℝ} (hx : |x| ≤ 2) :
    |axialProductProfile x| ≤ 2 := by
  simpa [axialProductProfile] using hx

lemma abs_axialReflectedProfile_le_two {x : ℝ} (hx : |x| ≤ 2) :
    |axialReflectedProfile x| ≤ 2 := by
  unfold axialReflectedProfile
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, abs_le.1 hx]

lemma abs_axialProfileCutoff_le_two (P : ℝ → ℝ)
    (hP : ∀ x : ℝ, |x| ≤ 2 → |P x| ≤ 2) (x : ℝ) :
    |axialProfileCutoff P x| ≤ 2 := by
  unfold axialProfileCutoff
  rw [abs_mul]
  have hφ0 : 0 ≤ Real.smoothTransition ((4 - x ^ 2) / 2) :=
    Real.smoothTransition.nonneg _
  have hφ1 : Real.smoothTransition ((4 - x ^ 2) / 2) ≤ 1 :=
    Real.smoothTransition.le_one _
  by_cases hx : |x| ≤ 2
  · have hPx := hP x hx
    have hφabs : |Real.smoothTransition ((4 - x ^ 2) / 2)| =
        Real.smoothTransition ((4 - x ^ 2) / 2) := abs_of_nonneg hφ0
    rw [hφabs]
    nlinarith [abs_nonneg (P x), hφ0, hφ1]
  · have hx2 : 4 - x ^ 2 < 0 := by
      have hx' : 2 < |x| := lt_of_not_ge hx
      nlinarith [abs_nonneg x, sq_abs x]
    have hzero : Real.smoothTransition ((4 - x ^ 2) / 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (le_of_lt (by linarith : (4 - x ^ 2) / 2 < 0))
    rw [hzero]
    simp

lemma axialProfileOnReal_eq_product (T : ScalarTestPair)
    (h : ∀ p : Cylinder, T.profile p = axial p) :
    axialProfileOnReal T = axialProductProfile := by
  funext x
  simp [axialProfileOnReal, axialProductProfile, h, axial]

lemma axialProfileOnReal_eq_reflected (T : ScalarTestPair)
    (h : ∀ p : Cylinder, T.profile p = axial p ^ 2 - 2) :
    axialProfileOnReal T = axialReflectedProfile := by
  funext x
  simp [axialProfileOnReal, axialReflectedProfile, h, axial]

lemma axialProfileOnReal_contDiff (T : ScalarTestPair) :
    ContDiff ℝ ∞ (axialProfileOnReal T) := by
  rcases T.profile_eq with h | h
  · rw [axialProfileOnReal_eq_product T h]
    exact axialProductProfile_contDiff
  · rw [axialProfileOnReal_eq_reflected T h]
    exact axialReflectedProfile_contDiff

lemma abs_axialProfileOnReal_le_two (T : ScalarTestPair) :
    ∀ x : ℝ, |x| ≤ 2 → |axialProfileOnReal T x| ≤ 2 := by
  intro x hx
  rcases T.profile_eq with h | h
  · rw [axialProfileOnReal_eq_product T h]
    exact abs_axialProductProfile_le_two hx
  · rw [axialProfileOnReal_eq_reflected T h]
    exact abs_axialReflectedProfile_le_two hx

/-- Transfer of the literal axial-path derivative from the warped-product model to
the `Cylinder` type.  For a smooth bounded axial coefficient `u`, the derivative at
`t = 0` of the scalar curvature along `dx² + (1 + t u) g_S` is `-u - 2u''`. -/
lemma hasDerivAt_metricScalarAt_cylinderLiteralAxialPath
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (C : ℝ) (hC : 0 < C)
    (hu_bdd : ∀ x : ℝ, |u x| ≤ C) (p : Cylinder) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath u hu C hC
        hu_bdd t) p) (axialLinearizedScalar u p.2) 0 := by
  simpa [axialLinearizedScalar] using
    (DifferentialGeometry.Geometry.Curvature.hasDerivAt_metricScalarAt_literalAxialPath
      u hu C hC hu_bdd p.1 p.2)

@[simp] lemma axialLinearizedScalar_one (x : ℝ) :
    axialLinearizedScalar (fun _ : ℝ => 1) x = -1 := by
  simp [axialLinearizedScalar]

@[simp] lemma axialLinearizedScalar_product (x : ℝ) :
    axialLinearizedScalar axialProductProfile x = -x := by
  have hd : deriv (deriv axialProductProfile) x = 0 := by
    unfold axialProductProfile
    rw [show deriv (fun y : ℝ => y) = fun _ => 1 by
      funext y
      simp]
    simp
  rw [axialLinearizedScalar, hd]
  unfold axialProductProfile
  ring

@[simp] lemma axialLinearizedScalar_reflected (x : ℝ) :
    axialLinearizedScalar axialReflectedProfile x = -x ^ 2 - 2 := by
  unfold axialLinearizedScalar axialReflectedProfile
  rw [show deriv (fun y : ℝ => y ^ 2 - 2) = fun y => 2 * y by
    funext y
    change deriv ((fun z : ℝ => z ^ 2) - (fun _ : ℝ => 2)) y = 2 * y
    rw [deriv_sub (differentiableAt_id.pow 2) (differentiableAt_const 2),
      deriv_pow_field, deriv_const]
    norm_num]
  simp
  ring

/-- The exact model value `DR_ḡ(g_S) = -1`. -/
lemma hasDerivAt_metricScalarAt_cylinderSphereCoefficient (p : Cylinder) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath
        (fun _ : ℝ => 1) contDiff_const 1 (by norm_num)
        (fun _ => by simp) t) p) (-1) 0 := by
  have h := hasDerivAt_metricScalarAt_cylinderLiteralAxialPath
    (fun _ : ℝ => 1) contDiff_const 1 (by norm_num) (fun _ => by simp) p
  simpa [axialLinearizedScalar] using h

/-- The germ at a point of the central slab of the model value
`DR_ḡ(P g_S) = -P - 2P''` for an axial profile `P` bounded by `2` on `|x| ≤ 2`.
The literal path uses the cutoff `axialProfileCutoff P`, so its initial velocity is
`axialProfileCutoff P p.2 • g_S`; the cutoff is germ-equal to `P` at `p`, hence this
is the germ of the `P g_S` direction.  The displayed derivative is the corresponding
germ value, not a claim that the path is globally `P g_S`. -/
lemma hasDerivAt_metricScalarAt_axialProfile
    (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P)
    (hPb : ∀ x : ℝ, |x| ≤ 2 → |P x| ≤ 2) (p : Cylinder) (hp : |p.2| < 1) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath
        (axialProfileCutoff P) (axialProfileCutoff_contDiff P hP) 2 (by norm_num)
        (abs_axialProfileCutoff_le_two P hPb) t) p)
      (-P p.2 - 2 * deriv (deriv P) p.2) 0 := by
  have h := hasDerivAt_metricScalarAt_cylinderLiteralAxialPath
    (axialProfileCutoff P) (axialProfileCutoff_contDiff P hP) 2 (by norm_num)
    (abs_axialProfileCutoff_le_two P hPb) p
  have heq := axialProfileCutoff_eventuallyEq_of_abs_lt_one P hp
  have hval : axialProfileCutoff P p.2 = P p.2 := heq.eq_of_nhds
  have hd2 : deriv (deriv (axialProfileCutoff P)) p.2 = deriv (deriv P) p.2 :=
    heq.deriv.deriv_eq
  rw [axialLinearizedScalar, hval, hd2] at h
  exact h

/-- The germ of the model value `DR_ḡ(x g_S) = -x` at a point of the central
slab.  The literal path has initial velocity `axialProfileCutoff axialProductProfile
p.2 • g_S`, which is the germ of `x g_S` at `p`. -/
lemma hasDerivAt_metricScalarAt_axialProductProfile (p : Cylinder)
    (hp : |p.2| < 1) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath
        (axialProfileCutoff axialProductProfile)
        (axialProfileCutoff_contDiff axialProductProfile axialProductProfile_contDiff)
        2 (by norm_num)
        (abs_axialProfileCutoff_le_two axialProductProfile
          (fun x hx => abs_axialProductProfile_le_two hx)) t) p) (-p.2) 0 := by
  have h := hasDerivAt_metricScalarAt_axialProfile axialProductProfile
    axialProductProfile_contDiff (fun x hx => abs_axialProductProfile_le_two hx) p hp
  have hd : deriv (deriv axialProductProfile) p.2 = 0 := by
    unfold axialProductProfile
    simp
  rw [hd] at h
  unfold axialProductProfile at h ⊢
  convert h using 1
  ring

/-- The germ of the model value `DR_ḡ((x² - 2) g_S) = -x² - 2` at a point of the
central slab.  The literal path has initial velocity `axialProfileCutoff
axialReflectedProfile p.2 • g_S`, which is the germ of `(x² - 2) g_S` at `p`. -/
lemma hasDerivAt_metricScalarAt_axialReflectedProfile (p : Cylinder)
    (hp : |p.2| < 1) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath
        (axialProfileCutoff axialReflectedProfile)
        (axialProfileCutoff_contDiff axialReflectedProfile axialReflectedProfile_contDiff)
        2 (by norm_num)
        (abs_axialProfileCutoff_le_two axialReflectedProfile
          (fun x hx => abs_axialReflectedProfile_le_two hx)) t) p) (-p.2 ^ 2 - 2) 0 := by
  have h := hasDerivAt_metricScalarAt_axialProfile axialReflectedProfile
    axialReflectedProfile_contDiff (fun x hx => abs_axialReflectedProfile_le_two hx) p hp
  rw [deriv_deriv_axialReflectedProfile] at h
  unfold axialReflectedProfile at h ⊢
  convert h using 1
  ring

/-- The germ of the model value on the actual profile of a test pair in the
non-reflected case: the literal path has initial velocity
`axialProfileCutoff (axialProfileOnReal T) p.2 • g_S`, which is the germ of
`P g_S` at `p`, and the derivative is `-P`. -/
lemma hasDerivAt_metricScalarAt_scalarTestProfile_product
    (T : ScalarTestPair) (h : ∀ p : Cylinder, T.profile p = axial p)
    (p : Cylinder) (hp : |p.2| < 1) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath
        (axialProfileCutoff (axialProfileOnReal T))
        (axialProfileCutoff_contDiff (axialProfileOnReal T) (axialProfileOnReal_contDiff T))
        2 (by norm_num)
        (abs_axialProfileCutoff_le_two (axialProfileOnReal T)
          (abs_axialProfileOnReal_le_two T)) t) p) (-T.profile p) 0 := by
  have hfun : axialProfileOnReal T = axialProductProfile :=
    axialProfileOnReal_eq_product T h
  have hd := hasDerivAt_metricScalarAt_axialProductProfile p hp
  have htarget : (-T.profile p) = -p.2 := by
    rw [h p]
    simp [axial]
  rw [htarget]
  simpa [hfun] using hd

/-- The germ of the model value on the actual profile of a test pair in the
reflected case: the literal path has initial velocity
`axialProfileCutoff (axialProfileOnReal T) p.2 • g_S`, which is the germ of
`(x² - 2) g_S` at `p`, and the derivative is `-x² - 2`. -/
lemma hasDerivAt_metricScalarAt_scalarTestProfile_reflected
    (T : ScalarTestPair) (h : ∀ p : Cylinder, T.profile p = axial p ^ 2 - 2)
    (p : Cylinder) (hp : |p.2| < 1) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (DifferentialGeometry.Geometry.Curvature.literalAxialPath
        (axialProfileCutoff (axialProfileOnReal T))
        (axialProfileCutoff_contDiff (axialProfileOnReal T) (axialProfileOnReal_contDiff T))
        2 (by norm_num)
        (abs_axialProfileCutoff_le_two (axialProfileOnReal T)
          (abs_axialProfileOnReal_le_two T)) t) p)
      (-T.profile p - 2 * deriv (deriv (axialProfileOnReal T)) p.2) 0 := by
  have hfun : axialProfileOnReal T = axialReflectedProfile :=
    axialProfileOnReal_eq_reflected T h
  have hsecond : deriv (deriv (axialProfileOnReal T)) p.2 = 2 := by
    rw [hfun]
    exact deriv_deriv_axialReflectedProfile p.2
  have hd := hasDerivAt_metricScalarAt_axialReflectedProfile p hp
  have htarget : (-T.profile p - 2 * deriv (deriv (axialProfileOnReal T)) p.2) =
      -p.2 ^ 2 - 2 := by
    rw [hsecond, h p]
    simp [axial]
    ring
  rw [htarget]
  simpa [hfun] using hd

/-- The determinant of the limiting two-column matrix is positive, hence nonzero.
This is the algebraic invertibility input of the proof of `prop:test`. -/
lemma propTestLimitMatrix_det_pos (T : ScalarTestPair) (P'' : ℝ) :
    0 < (propTestLimitMatrix T P'').det := by
  rw [propTestLimitMatrix_det]
  exact scalarTestPair_variance_pos T

/-- The limiting two-column matrix is invertible over `ℝ`. -/
lemma propTestLimitMatrix_det_ne_zero (T : ScalarTestPair) (P'' : ℝ) :
    (propTestLimitMatrix T P'').det ≠ 0 :=
  ne_of_gt (propTestLimitMatrix_det_pos T P'')

/-- The single isolated scalar-curvature Taylor-remainder inequality of the
packet fallback.  The constant is allowed to depend on the test `η`, exactly
as in the packet's quantitative estimate: for every compactly supported
smooth axial test `η` there is `C_η > 0` such that, uniformly over metrics
`Q,G` within the `C²` unit neighborhood,
`|∫ η (R(G)-R(Q)) dμ̄ - ∫ η DR_ḡ(G-Q) dμ̄|`
is at most
`C_η (‖Q-ḡ‖_{C²} + ‖G-ḡ‖_{C²}) ‖G-Q‖_{L²}`.
It is a `Prop`, not an axiom; no theorem in this file currently consumes it. -/
def ScalarCurvatureTaylorRemainder : Prop :=
  ∀ (η : Cylinder → ℝ),
    ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ η →
    (∀ p : Cylinder, η p ≠ 0 → |axial p| < 1) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q G : SmoothRiemannianMetric CylinderModel Cylinder),
        cylinderC2Distance Q + cylinderC2Distance G ≤ 1 →
        |scalarTestFunctional η Q G -
            ∫ p, η p * linearizedScalarCurvature
              (metricTensorField (I := CylinderModel) G -
                metricTensorField (I := CylinderModel) Q) p
              ∂cylinderGaussianMeasure| ≤
          C * (cylinderC2Distance Q + cylinderC2Distance G) *
            l2NormTensor (metricTensorField (I := CylinderModel) G -
              metricTensorField (I := CylinderModel) Q)

/-- The model value `DR_ḡ(dx²) = 0`, transferred from `PropTest`. -/
lemma hasDerivAt_metricScalarAt_cylinderDx2 (p : Cylinder) :
    HasDerivAt (fun t : ℝ =>
      metricScalarAt (cylinderDx2Path t) p) 0 0 :=
  hasDerivAt_metricScalarAt_cylinderDx2Path p

end GenericTypeI
