module

public import GenericTypeI.Statements.Section07
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.PointwiseBound

/-!
# Colding--Minicozzi statement previews

This file records the statement shapes (`def ...Statement : Prop`, with no black-box
declarations) of the Colding--Minicozzi results used by the manuscript:

* Proposition 5.8 and (5.19) (Publ. Math. IHES 142 (2025), p. 113;
  arXiv:2109.06240v4 Proposition 4.25 and (4.26)), the polynomial inverse of
  `P = div_f div_f^*`;
* Lemma 6.1 (p. 115; v4 Lemma 5.7), the spectral hypothesis `(star)` for the
  round sphere and its quotients;
* Theorem 9.1 (p. 132; v4 Theorem 8.3), quantitative quadratic rigidity of
  cylindrical shrinkers;
* Corollary 9.2 (p. 132; v4 Corollary 8.4), the rigidity corollary;
* (9.13) (p. 134; v4 (8.20)), the first variation of the shrinker defect `phi`.

The Lean statements are specialised to the only geometric model used by the
manuscript: the round cylinder `S^2(sqrt 2) x R` and its quotients, formalised
by `GenericTypeI.Sec07CylModel`, `cylMetric`, `cylPotential` and `cylMeasure` in
`GenericTypeI.Statements.Section07`.  The source states the results for a
general product `N^l x R^{n-l}`; the general-`N` form is quoted in `the project notes`
and the specialisation is flagged there as a source-to-Lean delta.

The analytic vocabulary is the project's:
* `defectTensor` is `phi = g/2 - Ric(g) - Hess_g f`;
* `covTensorJetNorm` and `scalarCovJetNorm` are the covariant `C^k` jets;
* `cylMeasure` is the Gaussian probability
  `(4 pi)^{-1/2} e^{-x^2/4} dx dV_{S^2}/(8 pi)`.

The curvature operator `R(h)` is evaluated through an orthonormal basis of the
metric, with the convention `R(h)_{ij} = R_{l i k j} h^{lk}` of the source;
`cmRmEval` and `cmLEval` below pin down this convention.  The model cylinder is
a gradient shrinking soliton with potential `f = log 2 + x^2/4`, matching
`cylPotential (Real.log 2)`.

## Fidelity note

Theorem 2.6 (the commutator of `L` with `div_f` and `div_f^*`) is quoted
verbatim in `the project notes` but is not turned into a `Prop` here: the source
identity is a component formula involving covariant derivatives of an arbitrary
vector field and of the defect `phi`, and the project has no chart-level
component API for those derivatives.  This omission is flagged in `the project notes`;
it is not replaced by a weaker or vacuous statement.

The second estimate of Theorem 9.1 uses `cmL2Fun` (the weighted `L^2` norm of a
plain tensor function) rather than a separately packaged `W^{1,2}` field for
every term; this is the same norm for smooth fields and is flagged as a
formalisation choice, not a weakening of the displayed inequality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open GenericTypeI
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal

namespace GenericTypeI.CMPreview

/-! ## The cylinder model -/

/-- The product cover `S^2(sqrt 2) x R`. -/
abbrev CMM := Sec07CylModel

/-- The model with corners of the cylinder. -/
abbrev CMI := CylModelI

/-- The round cylindrical metric `2 g_{S^2} + dz^2`. -/
noncomputable def CMg : SmoothRiemannianMetric CMI CMM := cylMetric

/-- The shrinker potential `f = log 2 + z^2/4`. -/
noncomputable def CMf : CMM → ℝ := cylPotential (Real.log 2)

/-- A smooth tensor field of rank `s` on the cylinder. -/
abbrev CMTensor (s : ℕ) := Tensor0SField (𝕜 := ℝ)
  (E := EuclideanSpace ℝ (Fin 2) × ℝ) (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
  (I := CMI) (M := CMM) (n := (∞ : WithTop ℕ∞)) s

/-- A plain (not necessarily bundled) tensor function of rank `s`. -/
abbrev CMTensorFun (s : ℕ) := (x : CMM) → Tensor0SSpace (𝕜 := ℝ)
  (E := EuclideanSpace ℝ (Fin 2) × ℝ) (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
  (I := CMI) (M := CMM) s x

/-! ## Weighted norms and the operator `L` -/

/-- The weighted `L^2` norm of a bundled tensor field, as an extended
nonnegative real (so a non-integrable field has norm `infinity`, not `0`). -/
noncomputable def cmL2 {s : ℕ} (T : CMTensor s) : ℝ≥0∞ :=
  ENNReal.rpow (∫⁻ x : CMM, ENNReal.ofReal
    (normSq0S (I := CMI) (M := CMM) CMg x s (T x)) ∂cylMeasure) (1 / 2 : ℝ)

/-- The weighted `L^2` norm of a plain tensor function. -/
noncomputable def cmL2Fun {s : ℕ} (T : CMTensorFun s) : ℝ≥0∞ :=
  ENNReal.rpow (∫⁻ x : CMM, ENNReal.ofReal
    (normSq0S (I := CMI) (M := CMM) CMg x s (T x)) ∂cylMeasure) (1 / 2 : ℝ)

/-- The weighted `L^2` norm of a scalar function. -/
noncomputable def cmL2Scalar (u : CMM → ℝ) : ℝ≥0∞ :=
  ENNReal.rpow (∫⁻ x : CMM, ENNReal.ofReal ((u x) ^ 2) ∂cylMeasure) (1 / 2 : ℝ)

/-- The weighted `W^{k,2}` norm of a bundled tensor field. -/
noncomputable def cmW {s : ℕ} (T : CMTensor s) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.rpow (∑ j ∈ Finset.range (k + 1), ∫⁻ x : CMM, ENNReal.ofReal
    ((covTensorJetNorm (I := CMI) (N := CMM) CMg T j x) ^ 2) ∂cylMeasure)
    (1 / 2 : ℝ)

/-- The weighted `W^{k,2}` norm of a plain tensor function, using the chartwise
covariant jets `tensorSectionJetNormAt`. -/
noncomputable def cmWFun {s : ℕ} (T : CMTensorFun s) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.rpow (∑ j ∈ Finset.range (k + 1), ∫⁻ x : CMM, ENNReal.ofReal
    ((tensorSectionJetNormAt (I := CMI) (N := CMM) s T j x) ^ 2) ∂cylMeasure)
    (1 / 2 : ℝ)

/-- The weighted `L^1` norm of a scalar function. -/
noncomputable def cmL1 (u : CMM → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : CMM, ENNReal.ofReal |u x| ∂cylMeasure

/-- The covariant `C^k` norm of a bundled tensor field as an `ℝ≥0∞`-valued
supremum. -/
noncomputable def cmCNorm {s : ℕ} (T : CMTensor s) (k : ℕ) : ℝ≥0∞ :=
  ⨆ x : CMM, ENNReal.ofReal (tensorSectionJetNormAt (I := CMI) (N := CMM) s T k x)

/-- The covariant `C^k` norm of a scalar function. -/
noncomputable def cmCNormScalar (u : CMM → ℝ)
    (_hu : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ u) (k : ℕ) : ℝ≥0∞ :=
  ⨆ x : CMM, ENNReal.ofReal
    (∑ m ∈ Finset.range (k + 1),
      ‖iteratedFDerivWithin ℝ m
        (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => u ((extChartAt CMI x).symm v))
        (interior (extChartAt CMI x).target) (extChartAt CMI x x)‖)

private theorem tensorSectionJetNormAt_zero {s : ℕ} (k : ℕ) (x : CMM) :
    tensorSectionJetNormAt (I := CMI) (N := CMM) s (0 : CMTensor s) k x = 0 := by
  simp [tensorSectionJetNormAt, Tensor0SSpace.toModel_zero]

private theorem tensorSectionJetNormAt_zero_fun {s : ℕ} (k : ℕ) (x : CMM) :
    tensorSectionJetNormAt (I := CMI) (N := CMM) s
      (fun y => (0 : Tensor0SSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CMI) (M := CMM) s y))
      k x = 0 := by
  simp only [tensorSectionJetNormAt]
  have hzero : (fun v : EuclideanSpace ℝ (Fin 2) × ℝ =>
      Tensor0SSpace.toModel (0 : Tensor0SSpace (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
        (I := CMI) (M := CMM) s ((extChartAt CMI x).symm v))) = 0 := by
    funext v
    rw [Tensor0SSpace.toModel_zero]
    rfl
  rw [hzero]
  simp

@[simp] theorem cmCNorm_zero {s : ℕ} (k : ℕ) :
    cmCNorm (0 : CMTensor s) k = 0 := by
  rw [cmCNorm, ENNReal.iSup_eq_zero]
  intro x
  rw [tensorSectionJetNormAt_zero]
  simp

@[simp] theorem cmCNormScalar_zero (k : ℕ) :
    cmCNormScalar (0 : CMM → ℝ) contMDiff_const k = 0 := by
  simp [cmCNormScalar]

private theorem inner0S_zero_right {s : ℕ} (x : CMM)
    (A : Tensor0SSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CMI) (M := CMM) s x) :
    inner0S (I := CMI) (M := CMM) CMg x s A 0 = 0 := by
  have h := inner0S_add_right (I := CMI) (M := CMM) CMg x s A 0 0
  rw [add_zero] at h
  linarith

private theorem metricTracePair0SAt_zero (x : CMM) :
    metricTracePair0SAt (I := CMI) (M := CMM) CMg
      (0 : Tensor0SSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CMI) (M := CMM) 2 x) = 0 := by
  rw [metricTracePair0SAt, inner0S_zero_right]

/-- The trace `tr_g h` of a symmetric two-tensor. -/
noncomputable def cmTrace (h : CMTensor 2) (x : CMM) : ℝ :=
  metricTracePair0SAt (I := CMI) (M := CMM) CMg (h x)

/-- The curvature operator evaluation `R(h)(v,w)` with the source's convention
`R(h)_{ij} = R_{l i k j} h^{lk}`.  The contraction is over an orthonormal basis
of the metric at `x`; the result is independent of the basis. -/
noncomputable def cmRmEval (h : CMTensor 2) (x : CMM)
    (v w : TangentSpace CMI x) : ℝ := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace CMI x) :=
    CMg.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace CMI x => cd.inner z z) 0 :=
    CMg.toRiemannianMetric.continuousAt x
  have hb : Bornology.IsVonNBounded ℝ {z : TangentSpace CMI x |
      RCLike.re (cd.inner z z) < 1} :=
    CMg.toRiemannianMetric.isVonNBounded x
  letI : NormedAddCommGroup (TangentSpace CMI x) :=
    cd.toNormedAddCommGroupOfTopology hc hb
  letI : InnerProductSpace ℝ (TangentSpace CMI x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hb
  let b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace CMI x))) ℝ
      (TangentSpace CMI x) := stdOrthonormalBasis ℝ _
  exact ∑ k : Fin (Module.finrank ℝ (TangentSpace CMI x)),
    ∑ l : Fin (Module.finrank ℝ (TangentSpace CMI x)),
      metricRm04StandardAt (I := CMI) (M := CMM) CMg x (b l) v (b k) w *
        h x (DifferentialGeometry.Geometry.Curvature.vec2 (b l) (b k))

/-- The component `(L h)(v,w) = (Delta h + 2 R(h))(v,w)` of the source's
Lichnerowicz--Jacobi operator on symmetric two-tensors. -/
noncomputable def cmLEval (h : CMTensor 2) (x : CMM)
    (v w : TangentSpace CMI x) : ℝ :=
  roughLap0SField (I := CMI) (M := CMM) CMg h x
      (DifferentialGeometry.Geometry.Curvature.vec2 v w) +
    2 * cmRmEval h x v w

/-- The squared Hilbert--Schmidt norm of `L h` in the weighted measure, as an
extended nonnegative real. -/
noncomputable def cmLOpNormSq (h : CMTensor 2) : ℝ≥0∞ := by
  classical
  exact ∫⁻ x : CMM,
    (let cd : InnerProductSpace.Core ℝ (TangentSpace CMI x) :=
        CMg.toRiemannianMetric.toCore x
     have hc : ContinuousAt (fun z : TangentSpace CMI x => cd.inner z z) 0 :=
       CMg.toRiemannianMetric.continuousAt x
     have hb : Bornology.IsVonNBounded ℝ {z : TangentSpace CMI x |
         RCLike.re (cd.inner z z) < 1} :=
       CMg.toRiemannianMetric.isVonNBounded x
     letI : NormedAddCommGroup (TangentSpace CMI x) :=
       cd.toNormedAddCommGroupOfTopology hc hb
     letI : InnerProductSpace ℝ (TangentSpace CMI x) :=
       InnerProductSpace.ofCoreOfTopology cd hc hb
     let b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace CMI x))) ℝ
         (TangentSpace CMI x) := stdOrthonormalBasis ℝ _
     ENNReal.ofReal
       (∑ k : Fin (Module.finrank ℝ (TangentSpace CMI x)),
         ∑ l : Fin (Module.finrank ℝ (TangentSpace CMI x)),
           (cmLEval h x (b k) (b l)) ^ 2)) ∂cylMeasure

/-- The Hilbert--Schmidt norm `||L h||_{L^2}` of `(star)`. -/
noncomputable def cmLOpL2 (h : CMTensor 2) : ℝ≥0∞ :=
  ENNReal.rpow (cmLOpNormSq h) (1 / 2 : ℝ)
/-- The weighted divergence `div_f h = div h - h(grad f, .)`, as a plain
one-tensor function. -/
noncomputable def cmDivF (h : CMTensor 2) : CMTensorFun 1 :=
  fun x =>
    covDiv0SField (I := CMI) (M := CMM) CMg h x -
      (tensor0SCurry (𝕜 := ℝ) (I := CMI) (M := CMM) 1 x (h x))
        (gradientFun (I := CMI) (M := CMM) CMg CMf x)

/-- The Hessian evaluation `Hess_f(v,w)`. -/
noncomputable def cmHessEval (f : CMM → ℝ) (x : CMM)
    (v w : TangentSpace CMI x) : ℝ :=
  hessianTensorAt (I := CMI) (M := CMM) CMg f x
    (DifferentialGeometry.Geometry.Curvature.vec2 v w)

/-- The defect `phi = g/2 - Ric(g) - Hess_g f` evaluated at `(v,w)`. -/
noncomputable def cmPhiEval (f : CMM → ℝ) (x : CMM)
    (v w : TangentSpace CMI x) : ℝ :=
  (1 / 2 : ℝ) * CMg.inner x v w - ricciTensor (I := CMI) (M := CMM) CMg x v w -
    cmHessEval f x v w

/-- The vertical trace `tr_{S^2} h` of a two-tensor, using the standard
orthonormal basis of the spherical factor. -/
noncomputable def cmVerticalTrace (h : CMTensor 2) (x : CMM) : ℝ :=
  ∑ i : Fin 2,
    h x (DifferentialGeometry.Geometry.Curvature.vec2
      ((EuclideanSpace.single i (1 : ℝ)), (0 : ℝ))
      ((EuclideanSpace.single i (1 : ℝ)), (0 : ℝ)))

/-! ## The spectral hypothesis `(star)` -/

/-- The source's spectral hypothesis `(star)` with an explicit constant `C`:
every trace-free vertical two-tensor `h0` on the round two-sphere satisfies
`||h0||_{W^{1,2}}^2 <= C ||L h0||_{L^2}^2`.  The tensor is represented on the
product cylinder and required to be invariant in the axial direction. -/
def CMSpectralHypothesisWith (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ h0 : CMTensor 2,
    (∀ x : CMM, cmTrace h0 x = 0) →
    (∀ x y : CMM, x.2 = y.2 → h0 x = h0 y) →
    (cmW h0 1) ^ 2 ≤ ENNReal.ofReal C * (cmLOpL2 h0) ^ 2

/-- **Colding--Minicozzi Lemma 6.1, `l = 2` case** (Publ. Math. IHES 142 (2025),
p. 115 = arXiv v4 Lemma 5.7).  For the round two-sphere `S^2(sqrt 2)` the
spectral hypothesis `(star)` holds with the explicit constant `C = (l-1)^2 = 1`.
The full source statement for general `l` and quotients is quoted in
`the project notes` but is not formalised here. -/
def CMLemma6_1Sphere2Statement : Prop := CMSpectralHypothesisWith 1

/-! ## Theorem 9.1 and Corollary 9.2: quadratic rigidity -/

/-- Smoothness of the model potential `f = log 2 + z^2/4`. -/
theorem CMf_contMDiff : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ CMf := by
  unfold CMf cylPotential
  exact contMDiff_const.add ((contMDiff_snd.pow 2).div_const 4)

/-- The axis part of the weighted Laplacian: `Delta_f v` for a function `v` on
the cylinder, restricted to the axial direction. -/
noncomputable def cmAxisL (v : CMM → ℝ)
    (hv : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ v) (x : CMM) : ℝ :=
  ΔG (I := CMI) (M := CMM) CMg ⟨v, hv⟩ x -
    CMg.inner x (gradientFun (I := CMI) (M := CMM) CMg v x)
      (gradientFun (I := CMI) (M := CMM) CMg CMf x)

/-- The source's Jacobi-field space `K` on the axis: smooth functions of the
axis satisfying `L v + v = 0`. -/
def CMKFunction (v : CMM → ℝ) (hv : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ v) : Prop :=
  (∀ x y : CMM, x.2 = y.2 → v x = v y) ∧
    ∀ x : CMM, cmAxisL v hv x + v x = 0

/-- The data of the quadratic-rigidity theorem: a perturbation `(h,k)` of the
cylinder, the decomposition `h = u g_{S^2} + h0`, `k = u + psi`, and the
perturbed metric/potential `(G,F)`. -/
structure CMQuadraticData where
  h : CMTensor 2
  k : CMM → ℝ
  u : CMM → ℝ
  h0 : CMTensor 2
  psi : CMM → ℝ
  G : SmoothRiemannianMetric CMI CMM
  F : CMM → ℝ
  hk : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ k
  hu : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ u
  hpsi : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ psi
  hG : ∀ (x : CMM) (v w : TangentSpace CMI x),
    G.inner x v w = CMg.inner x v w + h x
      (DifferentialGeometry.Geometry.Curvature.vec2 v w)
  hF : ∀ x : CMM, F x = CMf x + k x
  decomp_h : ∀ (x : CMM) (v w : TangentSpace CMI x),
    h x (DifferentialGeometry.Geometry.Curvature.vec2 v w) =
      u x * (2 * inner ℝ v.1 w.1) + h0 x
        (DifferentialGeometry.Geometry.Curvature.vec2 v w)
  decomp_k : ∀ x : CMM, k x = u x + psi x
  h0_tracefree : ∀ x : CMM, cmTrace h0 x = 0
  u_proj : ∀ (v : CMM → ℝ) (hv : ContMDiff CMI 𝓘(ℝ, ℝ) ∞ v),
    CMKFunction v hv →
      ∫ x : CMM, (u x - cmVerticalTrace h x / 2) * v x ∂cylMeasure = 0

/-- The centre functional `B(h,k) = (1/2) integral z (tr h / 2 - k) dmu`. -/
noncomputable def cmCenterB (h : CMTensor 2) (k : CMM → ℝ) : ℝ :=
  ∫ x : CMM, x.2 * (k x - cmTrace h x / 2) ∂cylMeasure

/-- **Colding--Minicozzi Theorem 9.1** (Publ. Math. IHES 142 (2025), p. 132 =
arXiv v4 Theorem 8.3).  There exist `C, delta > 0` such that if
`||h||_{C^2} + ||grad k||_{C^1} <= delta`, then for every `epsilon > 0`
the two quadratic-rigidity inequalities of the source hold. -/
def CMThm9_1Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ D : CMQuadraticData,
      cmCNorm D.h 2 + cmCNormScalar D.k D.hk 1 ≤ ENNReal.ofReal δ →
      ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧
        (cmW D.h0 2) ^ 2 + (cmW (dfField (I := CMI) (N := CMM) CMg D.psi D.hpsi) 1) ^ 2 ≤
          ENNReal.ofReal C *
            ((cmL2Fun (fun x => defectTensor (I := CMI) (M := CMM) D.G D.F x)) ^ 2 +
              (cmWFun (cmDivF D.h) 1) ^ 2 +
              (ENNReal.ofReal |cmCenterB D.h D.k|) ^ 2 +
              (cmL2Scalar D.u) ^ 4) ∧
        (cmL2Scalar D.u) ^ 2 ≤
          ENNReal.ofReal C * ((cmL2Scalar D.u) ^ 3 +
            cmL1 (fun x => Real.sqrt (normSq0S (I := CMI) (M := CMM) D.G x 2
              (defectTensor (I := CMI) (M := CMM) D.G D.F x)) *
              (1 + x.2 ^ 2))) +
          ENNReal.ofReal Cε *
            (ENNReal.rpow (cmL2Fun (fun x =>
                defectTensor (I := CMI) (M := CMM) D.G D.F x)) (2 - ε) +
              ENNReal.rpow (ENNReal.ofReal |cmCenterB D.h D.k|) (2 - ε) +
              ENNReal.rpow (cmWFun (cmDivF D.h) 1) (2 - ε))

/-- **Colding--Minicozzi Corollary 9.2** (Publ. Math. IHES 142 (2025), p. 132 =
arXiv v4 Corollary 8.4).  If `phi = 0`, `div_f h = 0`, `B(h,k) = 0` and
`||h||_{C^2} + ||grad k||_{C^1} <= delta`, then `h = 0` and `k = 0`. -/
def CMCor9_2Statement : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ D : CMQuadraticData,
    (∀ (x : CMM) (v w : TangentSpace CMI x),
      defectTensor (I := CMI) (M := CMM) D.G D.F x
        (DifferentialGeometry.Geometry.Curvature.vec2 v w) = 0) →
    (∀ x : CMM, cmDivF D.h x = 0) →
    cmCenterB D.h D.k = 0 →
    cmCNorm D.h 2 + cmCNorm (dfField (I := CMI) (N := CMM) CMg D.k D.hk) 1 ≤
        ENNReal.ofReal δ →
    (∀ x : CMM, D.h x = 0) ∧ (∀ x : CMM, D.k x = 0)

/-! ## (9.13): the first variation of the defect -/

/-- The weighted-divergence adjoint relation that characterizes
`div_f^* omega`: a two-tensor `gauge` is the adjoint of the one-form `omega`
when `(gauge, W) = (omega, div_f W)` for every test two-tensor `W`. -/
def CMIsAdjointOfDivergence (gauge : CMTensorFun 2) (omega : CMTensorFun 1) : Prop :=
  ∀ W : CMTensor 2,
    Integrable (fun x : CMM =>
      inner0S (I := CMI) (M := CMM) CMg x 2 (gauge x) (W x)) cylMeasure →
    Integrable (fun x : CMM =>
      inner0S (I := CMI) (M := CMM) CMg x 1 (omega x) (cmDivF W x)) cylMeasure →
    (∫ x : CMM, inner0S (I := CMI) (M := CMM) CMg x 2 (gauge x) (W x)
        ∂cylMeasure) =
      ∫ x : CMM, inner0S (I := CMI) (M := CMM) CMg x 1 (omega x) (cmDivF W x)
        ∂cylMeasure

/-- **Colding--Minicozzi (9.13)** (Publ. Math. IHES 142 (2025), p. 134 =
arXiv v4 (8.20)).  For a smooth family `(G_s, F_s)` of metrics and potentials with
`G_0 = g`, `F_0 = f`, first derivatives `(h,k)`, the derivative of the defect
`phi = G/2 - Ric(G) - Hess_G F` at `s = 0` is
`(1/2) L h + Hess_{(1/2) tr h - k} + div_f^* div_f h`.
The gauge term is represented by a two-tensor `gauge` satisfying the adjoint
relation `CMIsAdjointOfDivergence gauge (cmDivF h)`. -/
def CMFirstVariationStatement : Prop :=
  ∀ (G : ℝ → SmoothRiemannianMetric CMI CMM) (F : ℝ → CMM → ℝ)
    (h : CMTensor 2) (k : CMM → ℝ),
    G 0 = CMg → F 0 = CMf →
    (∀ (x : CMM) (v w : TangentSpace CMI x),
      HasDerivAt (fun s : ℝ => (G s).inner x v w)
        (h x (DifferentialGeometry.Geometry.Curvature.vec2 v w)) 0) →
    (∀ x : CMM, HasDerivAt (fun s : ℝ => F s x) (k x) 0) →
    ∃ gauge : CMTensorFun 2,
      CMIsAdjointOfDivergence gauge (cmDivF h) ∧
      ∀ (x : CMM) (v w : TangentSpace CMI x),
        HasDerivAt
          (fun s : ℝ => defectTensor (I := CMI) (M := CMM) (G s) (F s) x
            (DifferentialGeometry.Geometry.Curvature.vec2 v w))
          ((1 / 2 : ℝ) * cmLEval h x v w +
            cmHessEval (fun y => (1 / 2 : ℝ) * cmTrace h y - k y) x v w +
            gauge x (DifferentialGeometry.Geometry.Curvature.vec2 v w)) 0

/-! ## Non-vacuity witnesses -/

/-- The zero perturbation satisfies the smallness hypothesis of Theorem 9.1:
both `C^2` norms vanish. -/
theorem cmThm9_1_zero_small :
    cmCNorm (0 : CMTensor 2) 2 + cmCNormScalar (0 : CMM → ℝ)
      contMDiff_const 1 = 0 := by
  simp

/-- The zero data satisfy the decomposition and projection hypotheses of
Theorem 9.1. -/
theorem cmThm9_1_zero_data :
    ∃ D : CMQuadraticData,
      cmCNorm D.h 2 + cmCNormScalar D.k D.hk 1 = 0 := by
  refine ⟨{
    h := 0
    k := fun _ => 0
    u := fun _ => 0
    h0 := 0
    psi := fun _ => 0
    G := CMg
    F := CMf
    hk := contMDiff_const
    hu := contMDiff_const
    hpsi := contMDiff_const
    hG := ?_
    hF := ?_
    decomp_h := ?_
    decomp_k := ?_
    h0_tracefree := ?_
    u_proj := ?_ }, ?_⟩
  · intro x v w
    simp
  · intro x
    simp
  · intro x v w
    simp
  · intro x
    simp
  · intro x
    simp [cmTrace, metricTracePair0SAt_zero]
  · intro v hv hvK
    simp [cmVerticalTrace]
  · exact cmThm9_1_zero_small

end GenericTypeI.CMPreview
