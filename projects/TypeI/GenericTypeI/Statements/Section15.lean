/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.Marking
public import GenericTypeI.Defs.EarlySeedVSpace
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Commutator

/-!
# Statements of Section 15 (lines 15408--18232)

This file states, as `def ...Statement : Prop` (not as axioms and not proved), the nine
results of Section 15 of `paper/generic-type-i.tex`:

* `Sec15ProductHeatSpatialHolderStatement` (unnumbered, line 15916), scalar case;
* `Sec15ProductHeatTensorHolderStatement` (unnumbered, line 15916), `TS²` case;
* `LemSignedLongHarmonicStatement` (`lem:signed-long-harmonic`, line 16020);
* `Sec15ComparisonInteriorEstimateStatement` (unnumbered, line 16571);
* `PropTestStatement` (`prop:test`, line 16980);
* `LemScalarStoppedTimesStatement` (`lem:scalar-stopped-times`, line 17062);
* `LemStoppedChartOverlapStatement` (`lem:stopped-chart-overlap`, line 17299);
* `LemUniformFastSecantsStatement` (`lem:uniform-fast-secants`, line 17545);
* `Sec15FixedSourceCategoryStatement` (unnumbered, line 17842);
* `PropFixedSourceExclusionStatement` (`prop:fixed-source-exclusion`, line 18022).

Every statement carries the manuscript's hypotheses explicitly (convergent sequences, elliptic
coefficient bounds, compact families, signed/reflected axis data, the four comparison
remainders, the stopping time), and no hypothesis is replaced by a weaker one.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open scoped ENNReal Topology BigOperators Manifold ContDiff RealInnerProductSpace

namespace GenericTypeI

universe u uE uH

section Section15Vars

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance section15One : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance section15Meas : MeasurableSpace M := borel M

local instance section15Borel : BorelSpace M := ⟨rfl⟩

/-! ## Norms and elementary operators used by the Section 15 estimates -/

/-- Evaluation of a smooth scalar function on the cylinder. -/
noncomputable def tensor0FunCyl (f : CylinderTensor 0) : Cylinder → ℝ :=
  fun x => (f x) (fun i => Fin.elim0 i)

/-- Evaluation of a smooth symmetric two-tensor on the cylinder on a pair of vectors. -/
noncomputable def tensor2Eval (A : CylinderTensor 2) (x : Cylinder)
    (v w : TangentSpace CylinderModel x) : ℝ :=
  (A x) ![v, w]

/-- The `L²(dμ̄)` norm of a scalar function on the cylinder. -/
def l2Norm (f : Cylinder → ℝ) : ℝ := Real.sqrt (∫ x, f x ^ 2 ∂cylinderGaussianMeasure)

/-- The `L²(dμ̄)` norm of a smooth symmetric two-tensor on a spatial subset `K ⊆ Cylinder`
(used on compact cylindrical slabs `cylinderSlab R`, where every smooth tensor is integrable,
`paper/generic-type-i.tex`, line 16981). -/
def l2NormTensorOn (K : Set Cylinder) (A : CylinderTensor 2) : ℝ :=
  Real.sqrt (∫ x in K, normSq0S (I := CylinderModel) cylinderMetric x 2 (A x)
    ∂cylinderGaussianMeasure)

/-- The `L²(dμ̄)` norm of a smooth symmetric two-tensor on the whole cylinder. -/
def l2NormTensor (A : CylinderTensor 2) : ℝ :=
  l2NormTensorOn Set.univ A

/-- Finite-energy `L²(dμ̄)` integrability of a smooth symmetric two-tensor on the whole cylinder,
ruling out nonintegrable tensors whose Bochner integral would default to `0`. -/
def IsL2Tensor (A : CylinderTensor 2) : Prop :=
  Integrable (fun x : Cylinder => normSq0S (I := CylinderModel) cylinderMetric x 2 (A x))
    cylinderGaussianMeasure

/-- The `L²(dμ̄)` inner product `(A, B) = ∫ ⟨A, B⟩_ḡ dμ̄` of two smooth symmetric two-tensors on
the cylinder (`paper/generic-type-i.tex`, line 16420). -/
def l2InnerTensor (A B : CylinderTensor 2) : ℝ :=
  ∫ x, inner0S (I := CylinderModel) cylinderMetric x 2 (A x) (B x) ∂cylinderGaussianMeasure

/-- A test density is purely axial if it depends only on the axial coordinate `x`
(`paper/generic-type-i.tex`, line 16980). -/
def IsAxialTest (T : ScalarTestPair) : Prop :=
  ∀ p q : Cylinder, axial p = axial q → T.rho p = T.rho q

/-- The signed-axis condition: the axial profile is `P = x` (`paper/generic-type-i.tex`,
line 16980). -/
def IsSignedTest (T : ScalarTestPair) : Prop :=
  ∀ p : Cylinder, T.profile p = axial p

/-- The reflected-case condition: the density `ρ` is even under the deck involution
`(ω, x) ↦ (-ω, -x)` AND the axial profile is `P = x² - 2`, ensuring both `ρ` and
`ψ = ρ (P - m)` descend to the reflected quotient (`paper/generic-type-i.tex`, line 16980). -/
def IsReflectedTest (T : ScalarTestPair) : Prop :=
  (∀ p : Cylinder, T.rho (reflectedMap p) = T.rho p) ∧
  (∀ p : Cylinder, T.profile p = axial p ^ 2 - 2)

/-- Ties the scalar test pair `T` to the cylinder axis kind: `P = x` on a non-reflected axis,
and even `ρ` with `P = x² - 2` on a reflected axis (`paper/generic-type-i.tex`, line 16980). -/
def MatchesAxisKind (k : CylinderType) (T : ScalarTestPair) : Prop :=
  if k.isReflected then IsReflectedTest T else IsSignedTest T

/-- A clock perturbation `κ_b` as used in the definition of the adjustment `θ`
(`paper/generic-type-i.tex`, line 14416).  The denominator `∫ ρ κ_b dμ` is required to be
nonzero, so `thetaFromClock` is a genuine quotient, not a division by zero. -/
structure ClockPerturbation (T : ScalarTestPair) where
  /-- The clock perturbation `κ_b`. -/
  kappa : Cylinder → ℝ
  kappa_smooth : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ kappa
  /-- The `ρ`-moment of the clock perturbation is nonzero. -/
  rho_moment_ne_zero : (∫ p, T.rho p * kappa p ∂cylinderGaussianMeasure) ≠ 0

/-- The manuscript's adjustment
`θ = (∫ ψ_i κ_b dμ) / (∫ ρ κ_b dμ)` (`paper/generic-type-i.tex`, lines 14416--14419),
using the normalized early shape test `T.psiNormalized`. -/
def thetaFromClock (T : ScalarTestPair) (κ : ClockPerturbation T) : ℝ :=
  (∫ p, T.psiNormalized p * κ.kappa p ∂cylinderGaussianMeasure) /
    (∫ p, T.rho p * κ.kappa p ∂cylinderGaussianMeasure)

/-- Both scalar tests `ρ` and `ψ = ρ (P - m)` of a reflected test pair are invariant under the
reflected deck involution `(ω, x) ↦ (-ω, -x)`. -/
lemma IsReflectedTest.psi_invariant {T : ScalarTestPair} (hT : IsReflectedTest T)
    (p : Cylinder) : T.psi (reflectedMap p) = T.psi p := by
  unfold ScalarTestPair.psi
  rw [hT.1 p, hT.2 (reflectedMap p), hT.2 p]
  simp only [reflectedMap, axial, neg_sq]

/-- The normalized early shape test `T.psiNormalized` of a reflected test pair is invariant under
the reflected deck involution `(ω, x) ↦ (-ω, -x)`. -/
lemma IsReflectedTest.psiNormalized_invariant {T : ScalarTestPair} (hT : IsReflectedTest T)
    (p : Cylinder) : T.psiNormalized (reflectedMap p) = T.psiNormalized p := by
  unfold ScalarTestPair.psiNormalized
  rw [hT.psi_invariant p]

/-- The one-form `dx = d(axial)` on the cylinder, as a smooth section of the cotangent bundle. -/
def axialOneForm : CylinderTensor 1 :=
  DifferentialGeometry.Geometry.Operator.duSec (I := CylinderModel) (M := Cylinder)
    (fun p : Cylinder => p.2)
    (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))

/-- The pure axial tensor `dx² = d(axial) ⊗ d(axial)` on `S²_{√2} × ℝ`
(`paper/generic-type-i.tex`, lines 16990 and 17020). -/
def cylinderDx2Tensor : CylinderTensor 2 :=
  tensor0SFieldProduct (n := (∞ : WithTop ℕ∞)) axialOneForm axialOneForm

/-- The unit vertical (axial) tangent vector `∂_x` at `p`. -/
def axialUnitVec (p : Cylinder) : TangentSpace CylinderModel p :=
  ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))

/-- The horizontal tangent vector at `p` associated with `v ∈ T_{p.1} S²`. -/
def horizontalVec (p : Cylinder) (v : TangentSpace (𝓡 2) p.1) :
    TangentSpace CylinderModel p :=
  (v, 0)

/-- The tangential sphere tensor `g_S = 2 g_{S²} = ḡ - dx²` on `S²_{√2} × ℝ`
(`paper/generic-type-i.tex`, lines 15780 and 16418: `e₀ = g_S`). -/
def cylinderSphereTensor : CylinderTensor 2 :=
  metricTensorField (I := CylinderModel) cylinderMetric - cylinderDx2Tensor

/-- The signed-axis mode tensor `e₁ = x g_S` on `S²_{√2} × ℝ`
(`paper/generic-type-i.tex`, lines 13198 and 17097). -/
def cylinderE1Tensor : CylinderTensor 2 :=
  tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (fun p : Cylinder => p.2)
    (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)) cylinderSphereTensor

/-- The reflected-axis mode tensor `e₂ = (x² - 2) g_S` on `S²_{√2} × ℝ`
(`paper/generic-type-i.tex`, lines 13198 and 17097). -/
def cylinderE2Tensor : CylinderTensor 2 :=
  tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (fun p : Cylinder => p.2 ^ 2 - 2)
    (((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).pow 2).sub contMDiff_const)
    cylinderSphereTensor

/-- The axial/reflected shape limit tensor `𝒱_b(h) = c_b dx² + Λ_b(h) P g_S`
(`paper/generic-type-i.tex`, lines 15531 and 17097), with `c_b = 0` on a signed axis,
`P = x` on a signed axis, and `P = x² - 2` on a reflected axis. -/
def shapeLimitTensor (k : CylinderType) (Lval cval : ℝ) : CylinderTensor 2 :=
  (if k.isReflected then cval else 0) • cylinderDx2Tensor
    + Lval • (if k.isReflected then cylinderE2Tensor else cylinderE1Tensor)

lemma ScalarTestPair.profile_smooth (T : ScalarTestPair) :
    ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ T.profile := by
  rcases T.profile_eq with h | h
  · rw [funext h]
    change ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ (fun p : Cylinder => p.2)
    exact contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)
  · rw [funext h]
    exact ((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).pow 2).sub contMDiff_const

lemma ScalarTestPair.psi_smooth (T : ScalarTestPair) :
    ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ T.psi := by
  unfold ScalarTestPair.psi
  exact T.rho_smooth.mul (T.profile_smooth.sub contMDiff_const)

lemma ScalarTestPair.psiNormalized_smooth (T : ScalarTestPair) :
    ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ T.psiNormalized := by
  unfold ScalarTestPair.psiNormalized
  exact T.psi_smooth.neg.div_const T.variance

/-- The `C²` distance `‖Q - ḡ‖_{C²}` on the slab `{|x| < 1}` (`paper/generic-type-i.tex`,
line 17040). -/
def cylinderC2Distance (Q : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  ∑ k ∈ Finset.range 3,
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 1) k Q cylinderMetric cylinderMetric

/-- The limit tensor `b dx² + ℓ P g_S` of the lower-bound part of `prop:test`
(`paper/generic-type-i.tex`, line 16994). -/
def propTestLimitTensor (T : ScalarTestPair) (b ℓ : ℝ) : CylinderTensor 2 :=
  b • cylinderDx2Tensor +
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (fun p => ℓ * T.profile p)
      (contMDiff_const.mul T.profile_smooth) cylinderSphereTensor

/-- The supremum `sup_{|x| < 1} |R(G) - R(Q)|` over the open central subslab
(`paper/generic-type-i.tex`, line 17000). -/
def centralScalarDifferenceSup
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  sSup {r : ℝ | ∃ x : Cylinder, |axial x| < 1 ∧
    r = |metricScalarAt (I := CylinderModel) (M := Cylinder) G x
      - metricScalarAt (I := CylinderModel) (M := Cylinder) Q x|}

/-- The model cylinder metric of Section 10 (`cylinderModelMetric`) coincides with
`cylinderMetric`. -/
lemma cylinderModelMetric_eq_cylinderMetric_sec15 :
    cylinderModelMetric = cylinderMetric := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ u w
  let u1 : TangentSpace (𝓡 2) y := u.1
  let w1 : TangentSpace (𝓡 2) y := w.1
  let u2 : ℝ := u.2
  let w2 : ℝ := w.2
  have hL : cylinderModelMetric.inner (y, s) u w =
      2 * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y u1 w1 + u2 * w2 := by
    have heuc : (euclideanMetric (E := ℝ)).inner (y, s).2 u.2 w.2 = u2 * w2 := by
      change (euclideanMetric (E := ℝ)).inner s
        (show TangentSpace 𝓘(ℝ, ℝ) s from u2)
        (show TangentSpace 𝓘(ℝ, ℝ) s from w2) = u2 * w2
      rw [DifferentialGeometry.euclideanMetric_inner]
      change w2 * u2 = u2 * w2
      exact mul_comm w2 u2
    rw [cylinderModelMetric, DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric,
      SmoothRiemannianMetric.prod_inner,
      DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric,
      DifferentialGeometry.Geometry.roundSphereShrinkerMetric,
      scaleMetric_inner (v := u1) (w := w1),
      DifferentialGeometry.Geometry.roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2), heuc]
    norm_num
  have hR : cylinderMetric.inner (y, s) u w =
      2 * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y u1 w1 + u2 * w2 := by
    rw [cylinderMetric, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
    change 2 * inner ℝ (DifferentialGeometry.Geometry.dIncl y u1)
        (DifferentialGeometry.Geometry.dIncl y w1) + u2 * w2 = _
    rw [← DifferentialGeometry.Geometry.roundMetric_inner y u1 w1]
  exact hL.trans hR.symm

/-- Linear map version of exact Levi-Civita parallel transport
`P_{x → y} : T_x Cylinder →ₗ[ℝ] T_y Cylinder` along the unique minimizing geodesic of
`(Cylinder, cylinderMetric) = (S²_{√2} × ℝ, 2 g_{S²} ⊕ dx²)` for non-antipodal points
(`1 + ⟪x.1, y.1⟫ ≠ 0`, automatic whenever `d_{ḡ}(x, y) ≤ 1`).
On the spherical factor `S² ⊂ ℝ³`, great-circle parallel transport of `w_x = dIncl x.1 v.1`
is `w_y = w_x - (⟪w_x, y.1⟫ / (1 + ⟪x.1, y.1⟫)) • (x.1 + y.1)`; on the flat axial factor `ℝ`,
parallel transport preserves `v.2`.  See `paper/generic-type-i.tex:15991`. -/
def cylParallelTransportLM (x y : Cylinder) :
    TangentSpace CylinderModel x →ₗ[ℝ] TangentSpace CylinderModel y :=
  let px : EuclideanSpace ℝ (Fin 3) := (x.1 : EuclideanSpace ℝ (Fin 3))
  let py : EuclideanSpace ℝ (Fin 3) := (y.1 : EuclideanSpace ℝ (Fin 3))
  let dInc : TangentSpace CylinderModel x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (DifferentialGeometry.Geometry.dIncl (n := 2) x.1).toLinearMap.comp
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let rot : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.id -
      (((1 + ⟪px, py⟫)⁻¹ • (innerSL ℝ py).toLinearMap).smulRight (px + py))
  let lift : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] TangentSpace CylinderModel y :=
    ∑ i : Fin 3,
      (Real.sqrt 2 • (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap).smulRight
        (earlySeedFrame ⟨i.1, by omega⟩ y)
  let ax : TangentSpace CylinderModel x →ₗ[ℝ] TangentSpace CylinderModel y :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight (earlySeedFrame 3 y)
  lift.comp (rot.comp dInc) + ax

/-- Exact Levi-Civita parallel transport `P_{x → y} : T_x Cylinder → T_y Cylinder` along the
unique minimizing geodesic of `(Cylinder, cylinderMetric)`. -/
def cylParallelTransportVec (x y : Cylinder) (v : TangentSpace CylinderModel x) :
    TangentSpace CylinderModel y :=
  cylParallelTransportLM x y v

/-- Continuous linear map version of `cylParallelTransportVec x y`. -/
def cylParallelTransportCLM (x y : Cylinder) :
    TangentSpace CylinderModel x →L[ℝ] TangentSpace CylinderModel y :=
  (cylParallelTransportLM x y).toContinuousLinearMap

private lemma cylParallelTransportVec_unfold (x y : Cylinder)
    (v : TangentSpace CylinderModel x) :
    cylParallelTransportVec x y v =
      (∑ i : Fin 3,
        (Real.sqrt 2 *
          (DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1 -
            (⟪DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1,
                (y.1 : EuclideanSpace ℝ (Fin 3))⟫ /
              (1 + ⟪(x.1 : EuclideanSpace ℝ (Fin 3)), (y.1 : EuclideanSpace ℝ (Fin 3))⟫)) •
              ((x.1 : EuclideanSpace ℝ (Fin 3)) + (y.1 : EuclideanSpace ℝ (Fin 3)))) i) •
          earlySeedFrame ⟨i.1, by omega⟩ y) +
        v.2 • earlySeedFrame 3 y := by
  unfold cylParallelTransportVec cylParallelTransportLM
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomm :
      ⟪(y.1 : EuclideanSpace ℝ (Fin 3)),
        DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1⟫ =
      ⟪DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1,
        (y.1 : EuclideanSpace ℝ (Fin 3))⟫ := real_inner_comm _ _
  change (Real.sqrt 2 *
      (DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1 -
        ((1 + ⟪(x.1 : EuclideanSpace ℝ (Fin 3)), (y.1 : EuclideanSpace ℝ (Fin 3))⟫)⁻¹ *
          ⟪(y.1 : EuclideanSpace ℝ (Fin 3)),
            DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1⟫) •
          ((x.1 : EuclideanSpace ℝ (Fin 3)) + (y.1 : EuclideanSpace ℝ (Fin 3)))) i) •
      earlySeedFrame ⟨i.1, by omega⟩ y = _
  rw [hcomm, ← div_eq_inv_mul]

/-- Inner product of `cylParallelTransportVec x y v` with any `w ∈ T_y Cylinder`. -/
lemma cylParallelTransportVec_inner_right (x y : Cylinder)
    (v : TangentSpace CylinderModel x) (w : TangentSpace CylinderModel y) :
    cylinderMetric.inner y (cylParallelTransportVec x y v) w =
      2 * ⟪DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1 -
            (⟪DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1,
                (y.1 : EuclideanSpace ℝ (Fin 3))⟫ /
              (1 + ⟪(x.1 : EuclideanSpace ℝ (Fin 3)), (y.1 : EuclideanSpace ℝ (Fin 3))⟫)) •
              ((x.1 : EuclideanSpace ℝ (Fin 3)) + (y.1 : EuclideanSpace ℝ (Fin 3))),
          DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w.1⟫ +
        v.2 * w.2 := by
  rw [← cylinderModelMetric_eq_cylinderMetric_sec15, cylParallelTransportVec_unfold]
  set wy : EuclideanSpace ℝ (Fin 3) :=
    DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1 -
      (⟪DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1,
          (y.1 : EuclideanSpace ℝ (Fin 3))⟫ /
        (1 + ⟪(x.1 : EuclideanSpace ℝ (Fin 3)), (y.1 : EuclideanSpace ℝ (Fin 3))⟫)) •
        ((x.1 : EuclideanSpace ℝ (Fin 3)) + (y.1 : EuclideanSpace ℝ (Fin 3)))
  rw [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, smul_eq_mul, earlySeedFrame_inner_three y w]
  have hsum :
      ∑ i : Fin 3,
        (cylinderModelMetric.inner y ((Real.sqrt 2 * wy i) • earlySeedFrame ⟨i.1, by omega⟩ y)) w =
      2 * ⟪wy, DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w.1⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial, map_smul, smul_apply, smul_eq_mul]
    have hlt : ∀ i : Fin 3,
        cylinderModelMetric.inner y (earlySeedFrame ⟨i.1, by omega⟩ y) w =
          Real.sqrt 2 * (DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w.1) i :=
      fun i => earlySeedFrame_inner_lt_three ⟨i.1, by omega⟩ i.2 y w
    rw [hlt 0, hlt 1, hlt 2]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul : ∀ a b : ℝ, Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := by
      intro a b
      calc Real.sqrt 2 * a * (Real.sqrt 2 * b) = (Real.sqrt 2 * Real.sqrt 2) * (a * b) := by ring
        _ = 2 * (a * b) := by rw [hsq]
    rw [hmul, hmul, hmul]
    ring
  rw [hsum]

/-- Along any vertical segment `(p, x₁) → (p, x₂)` with the same sphere basepoint `p`,
parallel transport on `(S²_{√2} × ℝ, ḡ)` is the identity map. -/
lemma cylParallelTransportVec_same_sphere (p : CylinderSphere) (x₁ x₂ : ℝ)
    (v : TangentSpace CylinderModel (p, x₁)) :
    cylParallelTransportVec (p, x₁) (p, x₂) v = v := by
  let v₂ : TangentSpace CylinderModel (p, x₂) := v
  have hinner : ∀ w : TangentSpace CylinderModel (p, x₂),
      cylinderMetric.inner (p, x₂) (cylParallelTransportVec (p, x₁) (p, x₂) v - v₂) w = 0 := by
    intro w
    rw [map_sub, sub_apply, cylParallelTransportVec_inner_right]
    have horth : ⟪DifferentialGeometry.Geometry.dIncl (n := 2) p v.1,
        (p : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
      simpa [real_inner_comm] using
        DifferentialGeometry.Geometry.dIncl_orth (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p v.1
    rw [horth, zero_div, zero_smul, sub_zero]
    rw [← cylinderModelMetric_eq_cylinderMetric_sec15, cylinderModelMetric_inner_eq]
    change 2 * ⟪DifferentialGeometry.Geometry.dIncl (n := 2) p v.1,
        DifferentialGeometry.Geometry.dIncl (n := 2) p w.1⟫ + v.2 * w.2 -
      (2 * ⟪DifferentialGeometry.Geometry.dIncl (n := 2) p v.1,
        DifferentialGeometry.Geometry.dIncl (n := 2) p w.1⟫ + v.2 * w.2) = 0
    ring
  have h0 := hinner (cylParallelTransportVec (p, x₁) (p, x₂) v - v₂)
  by_contra hne
  have hpos := cylinderMetric.pos (p, x₂) _ (sub_ne_zero.mpr hne)
  linarith

/-- `cylParallelTransportVec x y` is an exact linear isometry of `cylinderMetric` for all
non-antipodal points (`1 + ⟪x.1, y.1⟫ ≠ 0`). -/
lemma cylParallelTransportVec_inner (x y : Cylinder)
    (hnonant : 1 + ⟪(x.1 : EuclideanSpace ℝ (Fin 3)), (y.1 : EuclideanSpace ℝ (Fin 3))⟫ ≠ 0)
    (u v : TangentSpace CylinderModel x) :
    cylinderMetric.inner y (cylParallelTransportVec x y u) (cylParallelTransportVec x y v) =
      cylinderMetric.inner x u v := by
  set px : EuclideanSpace ℝ (Fin 3) := (x.1 : EuclideanSpace ℝ (Fin 3))
  set py : EuclideanSpace ℝ (Fin 3) := (y.1 : EuclideanSpace ℝ (Fin 3))
  set wx_u : EuclideanSpace ℝ (Fin 3) := DifferentialGeometry.Geometry.dIncl (n := 2) x.1 u.1
  set wx_v : EuclideanSpace ℝ (Fin 3) := DifferentialGeometry.Geometry.dIncl (n := 2) x.1 v.1
  set wy_u : EuclideanSpace ℝ (Fin 3) := wx_u - (⟪wx_u, py⟫ / (1 + ⟪px, py⟫)) • (px + py)
  set wy_v : EuclideanSpace ℝ (Fin 3) := wx_v - (⟪wx_v, py⟫ / (1 + ⟪px, py⟫)) • (px + py)
  have hpx1 : ⟪px, px⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.1.2, one_pow]
  have hpy1 : ⟪py, py⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y.1.2, one_pow]
  have hu_orth : ⟪wx_u, px⟫ = 0 := by
    simpa [real_inner_comm] using
      DifferentialGeometry.Geometry.dIncl_orth (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x.1 u.1
  have hv_orth : ⟪wx_v, px⟫ = 0 := by
    simpa [real_inner_comm] using
      DifferentialGeometry.Geometry.dIncl_orth (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x.1 v.1
  have hwy_v_orth : ⟪wy_v, py⟫ = 0 := by
    dsimp only [wy_v]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_add_left, hpy1]
    field_simp [hnonant]
    ring
  have hdIncl_eq :
      DifferentialGeometry.Geometry.dIncl (n := 2) y.1
        (cylParallelTransportVec x y v).1 = wy_v := by
    have hdiff_orth :
        ⟪DifferentialGeometry.Geometry.dIncl (n := 2) y.1 (cylParallelTransportVec x y v).1 - wy_v,
          py⟫ = 0 := by
      rw [inner_sub_left, hwy_v_orth, sub_zero]
      simpa [real_inner_comm] using
        DifferentialGeometry.Geometry.dIncl_orth (E := EuclideanSpace ℝ (Fin 3)) (n := 2) y.1
          (cylParallelTransportVec x y v).1
    have htan : ∀ w : TangentSpace (𝓡 2) y.1,
        ⟪DifferentialGeometry.Geometry.dIncl (n := 2) y.1 (cylParallelTransportVec x y v).1 - wy_v,
          DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w⟫ = 0 := by
      intro w
      let w0 : TangentSpace CylinderModel y := (w, (0 : ℝ))
      have h1 := cylParallelTransportVec_inner_right x y v w0
      have h2 : cylinderMetric.inner y (cylParallelTransportVec x y v) w0 =
          2 * ⟪DifferentialGeometry.Geometry.dIncl (n := 2) y.1 (cylParallelTransportVec x y v).1,
            DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w⟫ := by
        rw [← cylinderModelMetric_eq_cylinderMetric_sec15, cylinderModelMetric_inner_eq]
        change 2 * ⟪DifferentialGeometry.Geometry.dIncl (n := 2) y.1
            (cylParallelTransportVec x y v).1,
          DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w⟫ +
          (cylParallelTransportVec x y v).2 * 0 = _
        ring
      rw [h2] at h1
      change 2 * ⟪DifferentialGeometry.Geometry.dIncl (n := 2) y.1
            (cylParallelTransportVec x y v).1,
          DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w⟫ =
        2 * ⟪wy_v, DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w⟫ + v.2 * 0 at h1
      rw [inner_sub_left]
      linarith
    -- Every `z ∈ ℝ³` orthogonal to `py` lies in `range (dIncl y.1)` by dimension count
    -- (`finrank (range (dIncl y.1)) = 2 = finrank (ker ⟪·, py⟫)`), so `htan` gives `⟪z, z⟫ = 0`.
    set z : EuclideanSpace ℝ (Fin 3) :=
      DifferentialGeometry.Geometry.dIncl (n := 2) y.1 (cylParallelTransportVec x y v).1 - wy_v
    have hz0 : ⟪z, z⟫ = 0 := by
      let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (innerSL ℝ py).toLinearMap
      let D : TangentSpace (𝓡 2) y.1 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (DifferentialGeometry.Geometry.dIncl (n := 2) y.1).toLinearMap
      have hD_inj : Function.Injective D := by
        intro a b hab
        have hsub : D (a - b) = 0 := by rw [map_sub, hab, sub_self]
        let ab0 : TangentSpace CylinderModel y := (a - b, (0 : ℝ))
        have h0 : cylinderModelMetric.inner y ab0 ab0 = 0 := by
          rw [cylinderModelMetric_inner_eq]
          change 2 * ⟪D (a - b), D (a - b)⟫ + 0 * 0 = 0
          rw [hsub, inner_zero_left]
          norm_num
        by_contra hne
        have hne' : ab0 ≠ 0 := by
          intro hzero
          exact hne (sub_eq_zero.mp (congrArg Prod.fst hzero))
        have hpos := cylinderModelMetric.pos y ab0 hne'
        linarith
      have hle : LinearMap.range D ≤ LinearMap.ker L := by
        rintro _ ⟨w, rfl⟩
        change ⟪py, DifferentialGeometry.Geometry.dIncl (n := 2) y.1 w⟫ = 0
        exact DifferentialGeometry.Geometry.dIncl_orth
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2) y.1 w
      have hL_surj : LinearMap.range L = ⊤ := by
        rw [eq_top_iff]
        intro r _
        refine ⟨r • py, ?_⟩
        change ⟪py, r • py⟫ = r
        rw [inner_smul_right, hpy1, mul_one]
      have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 2 := by
        have hrt := LinearMap.finrank_range_add_finrank_ker L
        rw [hL_surj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrt
        omega
      have hrange_dim : Module.finrank ℝ (LinearMap.range D) = 2 := by
        rw [LinearMap.finrank_range_of_inj hD_inj]
        exact finrank_euclideanSpace_fin
      have hEq : LinearMap.range D = LinearMap.ker L :=
        Submodule.eq_of_le_of_finrank_eq hle (by rw [hrange_dim, hker_dim])
      have hz_mem : z ∈ LinearMap.range D := by
        rw [hEq]
        change ⟪py, z⟫ = 0
        rw [real_inner_comm]
        exact hdiff_orth
      obtain ⟨w, hw⟩ := hz_mem
      have htw := htan w
      change ⟪z, D w⟫ = 0 at htw
      rwa [hw] at htw
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz0)
  rw [cylParallelTransportVec_inner_right, hdIncl_eq]
  have hsnd : (cylParallelTransportVec x y v).2 = v.2 := by
    rw [cylParallelTransportVec_unfold]
    change (∑ i : Fin 3,
        (Real.sqrt 2 * wy_v i) • (earlySeedFrame ⟨i.1, by omega⟩ y).2) +
      v.2 * (earlySeedFrame 3 y).2 = v.2
    rw [Fin.sum_univ_three]
    simp [earlySeedFrame_snd]
  rw [hsnd, ← cylinderModelMetric_eq_cylinderMetric_sec15, cylinderModelMetric_inner_eq]
  have hdot : ⟪wy_u, wy_v⟫ = ⟪wx_u, wx_v⟫ := by
    dsimp only [wy_u, wy_v]
    have hpx_v : ⟪px, wx_v⟫ = 0 := by rw [real_inner_comm]; exact hv_orth
    have hpy_v : ⟪py, wx_v⟫ = ⟪wx_v, py⟫ := real_inner_comm _ _
    have hpy_x : ⟪py, px⟫ = ⟪px, py⟫ := real_inner_comm _ _
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, inner_add_left, hpx1, hpy1, hu_orth, hpx_v, hpy_v, hpy_x]
    field_simp [hnonant]
    ring
  rw [hdot]

/-- Parallel transport of a `(0, s)`-tensor from `x` to `y` along the minimizing geodesic of
`(Cylinder, cylinderMetric)`: `(P_{x → y} T)(w₁, …, w_s) = T(P_{y → x} w₁, …, P_{y → x} w_s)`. -/
def cylParallelTransportTensor (x y : Cylinder) (s : ℕ)
    (T : Tensor0SSpace s CylinderModel x) :
    Tensor0SSpace s CylinderModel y :=
  ContinuousMultilinearMap.compContinuousLinearMap T
    (fun _ => cylParallelTransportCLM y x)

/-- Along any vertical segment `(p, x₁) → (p, x₂)` with the same sphere basepoint `p`,
parallel transport of `(0, s)`-tensors is the identity. -/
lemma cylParallelTransportTensor_same_sphere (p : CylinderSphere) (x₁ x₂ : ℝ) (s : ℕ)
    (T : Tensor0SSpace s CylinderModel (p, x₁)) :
    cylParallelTransportTensor (p, x₁) (p, x₂) s T = T := by
  ext v
  change T (fun i => cylParallelTransportVec (p, x₂) (p, x₁) (v i)) = T v
  exact congrArg T (funext fun i => cylParallelTransportVec_same_sphere p x₂ x₁ (v i))

/-- The Hölder seminorm `[f]_α = sup_{0 < d(x,y) ≤ 1} |f x - f y| / d(x,y)^α` of a scalar
function on the cylinder, with the Riemannian distance of `ḡ`. -/
def holderSeminorm (α : ℝ) (f : Cylinder → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : Cylinder, x ≠ y ∧
    (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
    r = |f x - f y| / (riemannianEDistOf cylinderMetric x y).toReal ^ α}

/-- The pointwise `C^j` norm of a `(0,r)`-tensor field, as the norm of its `j`-th covariant
derivative. -/
def tensorCNormAt (r j : ℕ) (A : CylinderTensor r) (x : Cylinder) : ℝ :=
  Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric x (r + j)
    (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric r A j x))

/-- The `C^j` sup norm of a `(0,r)`-tensor field on a spatial subset. -/
def tensorCNormSupOn (K : Set Cylinder) (r j : ℕ) (A : CylinderTensor r) : ℝ :=
  sSup {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ q = tensorCNormAt r j A x}

/-- The parallel-transport Hölder seminorm of the `j`-th `gRef`-covariant derivative of a
`(0,r)`-tensor field on `K ⊆ Cylinder` (`paper/generic-type-i.tex:15988--15991`):
`sup_{x,y ∈ K, 0 < d(x,y) ≤ 1} ‖P_{x→y}(∇^j_{gRef} A(x)) - ∇^j_{gRef} A(y)‖_{gRef(y)} / d(x,y)^α`.
Unlike scalar-norm subtraction, this compares tensor values after parallel transport and detects
constant-length rotating tensor fields. -/
def tensorHolderSeminormWith (gRef : SmoothRiemannianMetric CylinderModel Cylinder)
    (K : Set Cylinder) (r j : ℕ) (α : ℝ) (A : CylinderTensor r) : ℝ :=
  sSup {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ ∃ y : Cylinder, y ∈ K ∧ x ≠ y ∧
    (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
    q = Real.sqrt (normSq0S (I := CylinderModel) gRef y (r + j)
      (cylParallelTransportTensor x y (r + j)
          (CheegerGromovCompactness.iterCov (I := CylinderModel) gRef r A j x) -
        CheegerGromovCompactness.iterCov (I := CylinderModel) gRef r A j y)) /
      (riemannianEDistOf cylinderMetric x y).toReal ^ α}

/-- The parallel-transport Hölder seminorm of the `j`-th `ḡ`-covariant derivative of a
`(0,r)`-tensor field on a spatial subset `K` (`paper/generic-type-i.tex:15991, 16020`). -/
def tensorHolderSeminormOn (K : Set Cylinder) (r j : ℕ) (α : ℝ)
    (A : CylinderTensor r) : ℝ :=
  tensorHolderSeminormWith cylinderMetric K r j α A

/-- The `C^{j,α}` norm of a smooth scalar function on the cylinder, combining the `C^j` sup norm
with the parallel-transport Hölder seminorm of the `j`-th covariant derivative. -/
def cHolderNorm (j : ℕ) (α : ℝ) (f : CylinderTensor 0) : ℝ :=
  scalarCNormSupOn Set.univ j f + tensorHolderSeminormOn Set.univ 0 j α f

/-- The `C^{j,α}` norm of a `(0,r)`-tensor field on the whole cylinder: the sum of the sup norms
of the covariant derivatives through order `j` and the parallel-transport Hölder seminorm of the
top derivative. -/
def tensorCHolderNorm (r j : ℕ) (α : ℝ) (A : CylinderTensor r) : ℝ :=
  tensorCNormSupOn Set.univ r j A + tensorHolderSeminormOn Set.univ r j α A

/-- The parallel-transport Hölder seminorm of the `p`-th `gRef`-covariant derivative of a metric
perturbation `Q - gRef` on a spatial subset `K ⊆ Cylinder`
(`paper/generic-type-i.tex:15991, 16025`). -/
def metricHolderSeminormWith (gRef : SmoothRiemannianMetric CylinderModel Cylinder)
    (K : Set Cylinder) (p : ℕ) (α : ℝ)
    (Q : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  sSup {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ ∃ y : Cylinder, y ∈ K ∧ x ≠ y ∧
    (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
    q = Real.sqrt (normSq0S (I := CylinderModel) gRef y (p + 2)
      (cylParallelTransportTensor x y (p + 2)
          (CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) p Q gRef gRef x) -
        CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) p Q gRef gRef y)) /
      (riemannianEDistOf cylinderMetric x y).toReal ^ α}

/-- The `C^{p,α}` norm of a metric perturbation `Q` relative to a fixed background metric
`gRef`: the sup norms of `metricDerivNorm a Q gRef gRef` for `a ≤ p`, plus the parallel-transport
Hölder seminorm `metricHolderSeminormWith gRef Set.univ p α Q`. -/
def metricCHolderNormWith (gRef : SmoothRiemannianMetric CylinderModel Cylinder)
    (p : ℕ) (α : ℝ) (Q : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  (∑ a ∈ Finset.range (p + 1),
      sSup {q : ℝ | ∃ x : Cylinder,
        q = CheegerGromovCompactness.metricDerivNorm (I := CylinderModel) a
          Q gRef gRef x}) +
    metricHolderSeminormWith gRef Set.univ p α Q

/-- The `C^{p,α}` norm of a metric perturbation relative to `ḡ`. -/
def metricCHolderNorm (p : ℕ) (α : ℝ) (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    ℝ :=
  metricCHolderNormWith cylinderMetric p α Q

/-- The `C^{p,α}` norm of a one-form on a spatial subset. -/
def oneFormCHolderNormOn (K : Set Cylinder) (p : ℕ) (α : ℝ) (A : CylinderTensor 1) : ℝ :=
  oneFormCNormSupOn K p A + tensorHolderSeminormOn K 1 p α A

/-- The `C^{p,α}` norm of a one-form on the whole cylinder. -/
def oneFormCHolderNorm (p : ℕ) (α : ℝ) (A : CylinderTensor 1) : ℝ :=
  oneFormCHolderNormOn Set.univ p α A

/-- Compact support of a tensor field on the noncompact cylinder. -/
def TensorHasCompactSupport {r : ℕ} (A : CylinderTensor r) : Prop :=
  ∃ K : Set Cylinder, IsCompact K ∧ ∀ x : Cylinder, x ∉ K → A x = 0

/-- The space `X^{j,α}_0` of `(0,r)`-tensor fields: the closure of compactly supported smooth
tensor fields in the uniform `C^{j,α}` norm (`paper/generic-type-i.tex`, line 15929). -/
def IsX0Tensor (r j : ℕ) (α : ℝ) (A : CylinderTensor r) : Prop :=
  ∃ As : ℕ → CylinderTensor r,
    (∀ n : ℕ, TensorHasCompactSupport (As n)) ∧
    Tendsto (fun n : ℕ => tensorCHolderNorm r j α (As n - A)) atTop (𝓝 0)

/-- The scalar case of `X^{j,α}_0`. -/
def IsX0Scalar (j : ℕ) (α : ℝ) (f : CylinderTensor 0) : Prop :=
  ∃ fs : ℕ → CylinderTensor 0,
    (∀ n : ℕ, HasCompactSupport (tensor0FunCyl (fs n))) ∧
    Tendsto (fun n : ℕ => cHolderNorm j α (fs n - f)) atTop (𝓝 0)

/-- A metric perturbation `Q - ḡ` is supported in the axial interval `{|x| ≤ R}`. -/
def MetricSupportedIn (R : ℝ) (Q : SmoothRiemannianMetric CylinderModel Cylinder) : Prop :=
  ∀ p : Cylinder, R < |axial p| →
    metricTensorField (I := CylinderModel) (M := Cylinder) Q p =
      metricTensorField (I := CylinderModel) (M := Cylinder) cylinderMetric p

/-- A velocity error `Z = V - (-x/2 ∂_x)` is supported in the axial interval `{|x| ≤ R}`. -/
def VelocityErrorSupportedIn (R : ℝ)
    (V : (p : Cylinder) → TangentSpace CylinderModel p) : Prop :=
  ∀ p : Cylinder, R < |axial p| → V p = dilationVec p

/-- Invariance of a metric under the deck action of a cylinder type. -/
def DeckInvariantMetric (kind : CylinderType)
    (Q : SmoothRiemannianMetric CylinderModel Cylinder) : Prop :=
  ∀ (p : Cylinder) (v w : TangentSpace CylinderModel p),
    Q.inner (kind.deck p)
        (mfderiv CylinderModel CylinderModel kind.deck p v)
        (mfderiv CylinderModel CylinderModel kind.deck p w) = Q.inner p v w

/-- Equivariance of a vector field under the deck action of a cylinder type. -/
def DeckEquivariantVectorField (kind : CylinderType)
    (V : (p : Cylinder) → TangentSpace CylinderModel p) : Prop :=
  ∀ p : Cylinder, mfderiv CylinderModel CylinderModel kind.deck p (V p) = V (kind.deck p)

/-- Equivariance of a map `u : Cylinder → Cylinder` under the deck action. -/
def DeckEquivariantMap (kind : CylinderType) (u : Cylinder → Cylinder) : Prop :=
  ∀ p : Cylinder, u (kind.deck p) = kind.deck (u p)

/-- The pullback metric `u^*Q` of a metric `Q` on the target cylinder. -/
def cylinderPullbackMetric (Q : SmoothRiemannianMetric CylinderModel Cylinder)
    (u : Cylinder → Cylinder) (hu : ContMDiff CylinderModel CylinderModel ∞ u)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel u p)) :
    SmoothRiemannianMetric CylinderModel Cylinder :=
  Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞) Q u hu hinj le_rfl
    (by rw [ENat.coe_top_add_one])

/-- The `C^{k-1,α}` distortion bound of `lem:signed-long-harmonic`
(`paper/generic-type-i.tex`, lines 16030--16034): the pullback `u_s^*Q₁` differs from `Q₀` by at
most `C S δ` in `C^{k-1,α}` on `[S, KS]`. -/
def DistortionCHolderBound (k : ℕ) (α : ℝ)
    (Q0 Q1 : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (u : ℝ → Cylinder → Cylinder) (S K C : ℝ) : Prop :=
  ∀ s ∈ Set.Icc S (K * S),
    ∀ (hu : ContMDiff CylinderModel CylinderModel ∞ (u s))
      (hinj : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel (u s) p)),
      metricCHolderNormWith (Q0 s) (k - 1) α (cylinderPullbackMetric (Q1 s) (u s) hu hinj) ≤ C

/-- A pointwise orthonormal frame of the round sphere, chosen from the existence of an
orthonormal basis. -/
noncomputable def sphereONFrameAt (q : CylinderSphere) : Fin 2 → TangentSpace (𝓡 2) q :=
  let b := Classical.choose (exists_orthonormal_basis (I := 𝓡 2) sphereMetric q)
  let e : Fin 2 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := finCongr (by simp)
  fun i => b (e i)

/-- A one-form on the cylinder is horizontal (lies in the pullback of the cotangent bundle of
`S²`) when it annihilates the axial vector `∂_x`.  This is the rank-two subbundle corresponding
to the pullback of `TS²` (after the metric duality). -/
def IsHorizontalOneForm (A : CylinderTensor 1) : Prop :=
  ∀ p : Cylinder, A p ![axialUnitVec p] = 0

/-- The sphere rough Laplacian `Δ_S` on a horizontal one-form, in the product-adapted frame
`(∂_x, e_1, e_2)` with `e_i` horizontal orthonormal:
`∑_{i=1}^2 (∇² A)(e_i, e_i, slot)`.  This is the round rough Laplacian on the `S²` factor,
not the full three-dimensional rough Laplacian of the cylinder. -/
def sphereRoughLaplacianComponent (A : CylinderTensor 1) (x : Cylinder)
    (slot : Fin 1 → TangentSpace CylinderModel x) : ℝ :=
  ∑ i : Fin 2,
    (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1 A 2 x)
      (Fin.cons (horizontalVec x (sphereONFrameAt x.1 i))
        (Fin.cons (horizontalVec x (sphereONFrameAt x.1 i)) slot))

/-- The axial drift `-(x/2) ∂_x A` on a horizontal one-form, written with the covariant
derivative along `∂_x` in the product connection. -/
def axialDriftComponent (A : CylinderTensor 1) (x : Cylinder)
    (slot : Fin 1 → TangentSpace CylinderModel x) : ℝ :=
  -(axial x / 2) *
    (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1 A 1 x)
      (Fin.cons (axialUnitVec x) slot)

/-- The componentwise right-hand side of the product heat equation on horizontal one-forms
(the pullback of `TS²`):
`∂_t v = Δ_S v - (x/2) ∂_x v + B v + F`, with `Δ_S` the round rough Laplacian on `S²`
(`paper/generic-type-i.tex`, line 15918). -/
def productHeatTensorComponent (P : ProductHeatKernel)
    (F v : ℝ → CylinderTensor 1) (t : ℝ) (x : Cylinder)
    (slot : Fin 1 → TangentSpace CylinderModel x) : ℝ :=
  sphereRoughLaplacianComponent (v t) x slot + axialDriftComponent (v t) x slot +
    P.B * (v t x) slot + (F t x) slot

/-- A solution of the `TS²` product heat equation with zero initial value.  The state is a
horizontal one-form (the metric dual of a section of the pullback of `TS²`), and the operator is
the correct product operator `Δ_S - (x/2)∂_x + B`, not the full three-dimensional rough
Laplacian. -/
def IsTensorProductHeatEvolution (P : ProductHeatKernel) (h : ℝ)
    (F v : ℝ → CylinderTensor 1) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ h →
    ∀ (x : Cylinder) (slot : Fin 1 → TangentSpace CylinderModel x),
      HasDerivAt (fun s : ℝ => (v s x) slot)
        (productHeatTensorComponent P F v t x slot) t) ∧
  (∀ (x : Cylinder) (slot : Fin 1 → TangentSpace CylinderModel x), (v 0 x) slot = 0)

/-- The `H^n(dμ̄)` norm of a smooth scalar function on the cylinder. -/
def sobolevNorm (n : ℕ) (f : CylinderTensor 0) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), Real.sqrt
    (∫ x, normSq0S (I := CylinderModel) cylinderMetric x (0 + a)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 0 f a x)
      ∂cylinderGaussianMeasure)

/-- The axial slab `{|x| ≤ R}` of the model cylinder. -/
def cylinderSlab (R : ℝ) : Set Cylinder := {x : Cylinder | |axial x| ≤ R}

/-- The `H^n` norm of a `(0, r)`-tensor field on a spatial cylinder `K`. -/
def sobolevNormOn (K : Set Cylinder) (r n : ℕ) (f : CylinderTensor r) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), Real.sqrt
    (∫ x in K, normSq0S (I := CylinderModel) cylinderMetric x (r + a)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric r f a x)
      ∂cylinderGaussianMeasure)

/-- Finite-energy `H¹(dμ̄)` (`V = H¹(dμ̄)`) membership of a smooth symmetric two-tensor on the
whole cylinder: both `|A|²` and `|∇A|²` are `cylinderGaussianMeasure`-integrable, so the Bochner
integrals in `h1NormTensor` cannot degenerate to `0` on nonintegrable tensors. -/
def IsH1Tensor (A : CylinderTensor 2) : Prop :=
  IsL2Tensor A ∧
  Integrable (fun x : Cylinder =>
    normSq0S (I := CylinderModel) cylinderMetric x (2 + 1)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 2 A 1 x))
    cylinderGaussianMeasure

/-- Genuine `V*`-pairing integrability: `⟨F, φ⟩` is `cylinderGaussianMeasure`-integrable for every
finite-energy test tensor `φ ∈ V = H¹(dμ̄)`. -/
def IsVDualIntegrable (F : CylinderTensor 2) : Prop :=
  ∀ φ : CylinderTensor 2, IsH1Tensor φ →
    Integrable (fun x : Cylinder =>
      inner0S (I := CylinderModel) cylinderMetric x 2 (F x) (φ x)) cylinderGaussianMeasure

/-- The `H¹(dμ̄)` norm `‖A‖_V` (`V = H¹(dμ̄)`) of a smooth symmetric two-tensor on the cylinder
(`paper/generic-type-i.tex`, line 16412). -/
def h1NormTensor (A : CylinderTensor 2) : ℝ :=
  sobolevNormOn Set.univ 2 1 A

/-- The dual `V*` norm `‖F‖_{V*} = sup_{φ ∈ V, ‖φ‖_V ≤ 1} |(F, φ)_{L²(dμ̄)}|` over genuine
finite-energy `H¹(dμ̄)` test tensors (`paper/generic-type-i.tex`, line 16418). -/
def vDualNormTensor (F : CylinderTensor 2) : ℝ :=
  sSup {r : ℝ | ∃ φ : CylinderTensor 2, IsH1Tensor φ ∧ h1NormTensor φ ≤ 1 ∧
    r = |l2InnerTensor F φ|}

/-- The `L²([S₁, S₂]; V*)` norm of a time-dependent family of symmetric two-tensors
(`paper/generic-type-i.tex`, line 16418). -/
def l2VDualNormOn (S₁ S₂ : ℝ) (F : ℝ → CylinderTensor 2) : ℝ :=
  Real.sqrt (∫ s in Set.Icc S₁ S₂, (vDualNormTensor (F s)) ^ 2)

/-- A fixed smooth even one-dimensional cutoff profile `η : ℝ → ℝ` with `0 ≤ η ≤ 1`, `η = 1` on
`[-1, 1]`, and `η = 0` outside `(-2, 2)`. Fixing `(ctrim, η)` before choosing the small-increment
threshold `gstar` prevents shrinking the cutoff support at fixed `S` (`paper/generic-type-i.tex`,
line 16414). -/
def IsEvenCutoffProfile (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧
    (∀ x : ℝ, η (-x) = η x) ∧
    (∀ x : ℝ, 0 ≤ η x ∧ η x ≤ 1) ∧
    (∀ x : ℝ, |x| ≤ 1 → η x = 1) ∧
    (∀ x : ℝ, 2 ≤ |x| → η x = 0)

/-- The scaled even axial cutoff `χ(p) = η(x / (c' S^m))` determined by a fixed cutoff profile `η`
and trim constant `c'` (`paper/generic-type-i.tex`, line 16414). -/
def scaledAxialCutoff (η : ℝ → ℝ) (c' S : ℝ) (m : ℕ) (p : Cylinder) : ℝ :=
  η (axial p / (c' * S ^ m))

lemma scaledAxialCutoff_smooth {η : ℝ → ℝ} (hη : IsEvenCutoffProfile η)
    (c' S : ℝ) (m : ℕ) :
    ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ (scaledAxialCutoff η c' S m) := by
  have h : scaledAxialCutoff η c' S m =
      (fun x : ℝ => η (x / (c' * S ^ m))) ∘ (Prod.snd : Cylinder → ℝ) := rfl
  rw [h]
  exact (hη.1.comp (contDiff_id.div_const (c' * S ^ m))).comp_contMDiff
    (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))

/-- An even axial smooth cutoff `χ` on the cylinder supported on `{|x| ≤ 2 c' S^m}` and equal to
`1` on `{|x| ≤ c' S^m}` (`paper/generic-type-i.tex`, line 16414). -/
def IsEvenAxialCutoff (χ : Cylinder → ℝ) (c' S : ℝ) (m : ℕ) : Prop :=
  ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ ∧
    (∀ p q : Cylinder, axial p = axial q → χ p = χ q) ∧
    (∀ p : Cylinder, χ (reflectedMap p) = χ p) ∧
    (∀ p : Cylinder, 0 ≤ χ p ∧ χ p ≤ 1) ∧
    (∀ p : Cylinder, |axial p| ≤ c' * S ^ m → χ p = 1) ∧
    (∀ p : Cylinder, 2 * c' * S ^ m ≤ |axial p| → χ p = 0)

lemma isEvenAxialCutoff_scaledAxialCutoff {η : ℝ → ℝ} (hη : IsEvenCutoffProfile η)
    {c' S : ℝ} {m : ℕ} (hc' : 0 < c') (hS : 0 < S) :
    IsEvenAxialCutoff (scaledAxialCutoff η c' S m) c' S m := by
  have hrad : 0 < c' * S ^ m := mul_pos hc' (pow_pos hS m)
  refine ⟨scaledAxialCutoff_smooth hη c' S m, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    simp only [scaledAxialCutoff, hpq]
  · intro p
    simp only [scaledAxialCutoff, reflectedMap, axial, neg_div]
    exact hη.2.1 _
  · intro p
    exact hη.2.2.1 _
  · intro p hp
    apply hη.2.2.2.1
    rw [abs_div, abs_of_pos hrad]
    exact (div_le_one hrad).mpr hp
  · intro p hp
    apply hη.2.2.2.2
    rw [abs_div, abs_of_pos hrad]
    exact (le_div_iff₀ hrad).mpr (by linarith)

/-- The cut-off metric difference tensor `w = χ (G - Q)` (`paper/generic-type-i.tex`,
line 16414). -/
def cutoffDiffTensor (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : CylinderTensor 2 :=
  tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ
    (metricTensorField (I := CylinderModel) G - metricTensorField (I := CylinderModel) Q)

/-- The cut-off reference Ricci tensor `p = χ · 2 Ric(Q)` (`paper/generic-type-i.tex`,
line 16414). -/
def cutoffRicciTensor (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q : SmoothRiemannianMetric CylinderModel Cylinder) : CylinderTensor 2 :=
  tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ
    ((2 : ℝ) • metricRicci (I := CylinderModel) Q)

/-- The manuscript's time-translation coefficient `a = (w, e₀) / (p, e₀)` with
`w = χ (G - Q)`, `p = χ · 2 Ric(Q)`, and `e₀ = g_S = cylinderSphereTensor`
(`paper/generic-type-i.tex`, line 16420). Used identically in both the stopped and seeded
estimates. -/
def timeTranslationCoeff (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  l2InnerTensor (cutoffDiffTensor χ hχ Q G) cylinderSphereTensor /
    l2InnerTensor (cutoffRicciTensor χ hχ Q) cylinderSphereTensor

/-- The cutoff shape tensor `v(s) = w(s) - a(s) p(s)` (`paper/generic-type-i.tex`,
line 16420), where `w = χ (G - Q)`, `p = χ · 2 Ric(Q)`, and `a = (w, e₀) / (p, e₀)`. -/
def cutoffShapeTensor (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : CylinderTensor 2 :=
  cutoffDiffTensor χ hχ Q G - timeTranslationCoeff χ hχ Q G • cutoffRicciTensor χ hχ Q

/-- The seeded coefficient data of `a(S) = (w,e₀)/(p,e₀)` (`paper/generic-type-i.tex`, line
16420): the cutoff difference `w = χ(G_S - Q_S)` and the cutoff Ricci tensor
`p = χ · 2 Ric(Q_S)` are genuine `L²` tensors, and the denominator `(p,e₀)` is bounded below by
`1/2`.  This rules out the Lean junk values `0` from a nonintegrable Bochner integral or a zero
denominator. -/
def SeededCoefficientData (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : Prop :=
  IsL2Tensor (cutoffDiffTensor χ hχ Q G) ∧
    IsL2Tensor (cutoffRicciTensor χ hχ Q) ∧
    1 / 2 ≤ l2InnerTensor (cutoffRicciTensor χ hχ Q) cylinderSphereTensor

/-- The cylinder linearized operator `L h = (Δ_{f̄} + 2 Rm_{ḡ}) h` on symmetric `(0, 2)`-tensors
(`paper/generic-type-i.tex`, line 16411): in every `ḡ`-orthonormal frame `e`,
`(L h)_{ij} = ∑_k (∇²_{e_k, e_k} h)_{ij} - (x/2)(∇_{∂_x} h)_{ij} + 2 ∑_{k,l} R_{kijl} h_{kl}`. -/
def IsModelLTensor (h Lh : CylinderTensor 2) : Prop :=
  ∀ (p : Cylinder) (e : Fin 3 → TangentSpace CylinderModel p),
    (∀ i : Fin 3, cylinderMetric.inner p (e i) (e i) = 1) →
    (∀ i j : Fin 3, i ≠ j → cylinderMetric.inner p (e i) (e j) = 0) →
    ∀ i j : Fin 3,
      tensor2Eval Lh p (e i) (e j) =
        (∑ k : Fin 3, CheegerGromovCompactness.tensor02CovDeriv
          (I := CylinderModel) (M := Cylinder) h cylinderMetric 2 p ![e k, e k, e i, e j]) -
        (axial p / 2) * CheegerGromovCompactness.tensor02CovDeriv
          (I := CylinderModel) (M := Cylinder) h cylinderMetric 1 p ![axialUnitVec p, e i, e j] +
        2 * ∑ k : Fin 3, ∑ l : Fin 3,
          metricRm04At (I := CylinderModel) (M := Cylinder) cylinderMetric p
            ![e k, e i, e j, e l] * tensor2Eval h p (e k) (e l)

/-- A time-dependent linear perturbation operator `B : ℝ → CylinderTensor 2 → CylinderTensor 2`
with `V → V*` operator norm bounded by `bound` on `[S, F]` over genuine finite-energy `H¹(dμ̄)`
tensors (`paper/generic-type-i.tex`, line 16412: `B^full, B^lin = a ∇̄² + b₁ ∇̄ + c₀` have
`V → V*` norm `O(S δ)`). -/
def HasVDualOperatorBound (B : ℝ → CylinderTensor 2 → CylinderTensor 2)
    (S F bound : ℝ) : Prop :=
  (∀ s ∈ Set.Icc S F, ∀ h₁ h₂ : CylinderTensor 2, B s (h₁ + h₂) = B s h₁ + B s h₂) ∧
  (∀ s ∈ Set.Icc S F, ∀ (c : ℝ) (h : CylinderTensor 2), B s (c • h) = c • B s h) ∧
  (∀ s ∈ Set.Icc S F, ∀ h φ : CylinderTensor 2, IsH1Tensor h → IsH1Tensor φ →
    Integrable (fun x : Cylinder =>
      inner0S (I := CylinderModel) cylinderMetric x 2 ((B s h) x) (φ x))
      cylinderGaussianMeasure ∧
    |l2InnerTensor (B s h) φ| ≤ bound * h1NormTensor h * h1NormTensor φ)

/-- The space-time `L²` norm of a `(0, r)`-tensor field on `[0,T] × K`. -/
def spacetimeL2NormOn (K : Set Cylinder) (r : ℕ) (Tm : ℝ) (u : ℝ → CylinderTensor r) : ℝ :=
  Real.sqrt (∫ t in Set.Ioc (0 : ℝ) Tm,
    ∫ x in K, normSq0S (I := CylinderModel) cylinderMetric x r (u t x)
      ∂cylinderGaussianMeasure)

/-- The space-time `L²` norm on `[0,1] × Cylinder`. -/
def spacetimeL2Norm (u : ℝ → CylinderTensor 0) : ℝ :=
  Real.sqrt (∫ t in Set.Ioc (0 : ℝ) 1,
    ∫ x, tensor0FunCyl (u t) x ^ 2 ∂cylinderGaussianMeasure)

/-- The `C^k` sup norm of a symmetric two-tensor field in a fixed background metric. -/
def tensorCNormSup {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (gRef : SmoothRiemannianMetric I M) (k : ℕ) (A : SymmTensor02Field I M) : ℝ :=
  sSup {r : ℝ | ∃ x : M,
    r = CheegerGromovCompactness.tensor02CovDerivNormWith (I := I) k A.toTensor0SField
      gRef gRef x}

/-- The one-sided distortion bound `|u^*Q₁ - Q₀| ≤ C` of `lem:signed-long-harmonic`
(`paper/generic-type-i.tex`, lines 16024--16032). -/
def DistortionBound (Q0 Q1 : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (u : ℝ → Cylinder → Cylinder) (C : ℝ) : Prop :=
  (∀ (s : ℝ) (p : Cylinder) (v : TangentSpace CylinderModel p), v ≠ 0 →
    (Q1 s).inner (u s p)
        (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p v)
        (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p v)
      ≤ (1 + C) * ((Q0 s).inner p v v) ∧
    (Q0 s).inner p v v ≤ (1 + C) * ((Q1 s).inner (u s p)
        (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p v)
        (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p v))) ∧
  (∀ (s : ℝ) (p : Cylinder) (v w : TangentSpace CylinderModel p),
    |(Q1 s).inner (u s p)
        (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p v)
        (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p w)
      - (Q0 s).inner p v w|
      ≤ C * ((Q0 s).inner p v v + (Q0 s).inner p w w))

/-- The decomposition `G - Q = a C♯ + b dx² + q P g_S + r` of `prop:test`
(`paper/generic-type-i.tex`, line 16987), held pointwise on a compact slab `K ⊆ Cylinder`. -/
def DecomposesOn (K : Set Cylinder) (P : Cylinder → ℝ)
    (G Q : SmoothRiemannianMetric CylinderModel Cylinder)
    (Csharp dx2 gS : CylinderTensor 2) (a b q : ℝ) (r : CylinderTensor 2) : Prop :=
  ∀ y ∈ K, ∀ (v w : TangentSpace CylinderModel y),
    G.inner y v w - Q.inner y v w =
      a * tensor2Eval Csharp y v w + b * tensor2Eval dx2 y v w
        + q * (P y * tensor2Eval gS y v w) + tensor2Eval r y v w

/-- Global cylinder specialization of `DecomposesOn`. -/
def Decomposes (P : Cylinder → ℝ) (G Q : SmoothRiemannianMetric CylinderModel Cylinder)
    (Csharp dx2 gS : CylinderTensor 2) (a b q : ℝ) (r : CylinderTensor 2) : Prop :=
  DecomposesOn Set.univ P G Q Csharp dx2 gS a b q r

/-! ## The divergence-form operator of the interior estimate (line 16571) -/

/-- The time-dependent coefficients of a linear tensor divergence-form operator
`∂_t u = ∇_i(A^{ij}(t) ∇_j u) + B^i(t) ∇_i u + C(t) u` acting on `(0, r)`-tensor fields on a
spatial slab `K ⊆ Cylinder` over a time interval `I_t ⊆ ℝ` (`paper/generic-type-i.tex`, lines
16571--16592), parameterized by the fixed numerical ellipticity and uniform spatial derivative
bounds `(a0, A1, B1, C1)`. -/
structure DivergenceFormOperator (r n : ℕ) (I_t : Set ℝ) (K : Set Cylinder)
    (a0 A1 B1 C1 : ℝ) where
  /-- The time-dependent diffusion coefficient `A^{ij}(t)`. -/
  A : ℝ → CylinderTensor 2
  /-- The time-dependent first-order tensor coefficient `B^i(t)`. -/
  B : ℝ → CylinderTensor (r + r + 1)
  /-- The time-dependent zero-order tensor coefficient `C(t)`. -/
  C : ℝ → CylinderTensor (r + r)
  /-- Uniform ellipticity `a₀ |v|² ≤ A(t)(v,v)` on `I_t × K`. -/
  ell : ∀ t ∈ I_t, ∀ x ∈ K, ∀ (v : TangentSpace CylinderModel x),
    a0 * cylinderMetric.inner x v v ≤ tensor2Eval (A t) x v v
  /-- Uniform spatial bound `A1` on `A(t)` and its covariant derivatives through order `n`. -/
  A_bound : ∀ t ∈ I_t, ∀ k : ℕ, k ≤ n → ∀ x ∈ K,
    Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric x (2 + k)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 2 (A t) k x)) ≤ A1
  /-- Uniform spatial bound `B1` on `B(t)` and its covariant derivatives through order `n - 1`. -/
  B_bound : ∀ t ∈ I_t, ∀ k : ℕ, k ≤ n - 1 → ∀ x ∈ K,
    Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric x (r + r + 1 + k)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric
        (r + r + 1) (B t) k x)) ≤ B1
  /-- Uniform spatial bound `C1` on `C(t)` and its covariant derivatives through order `n - 1`. -/
  C_bound : ∀ t ∈ I_t, ∀ k : ℕ, k ≤ n - 1 → ∀ x ∈ K,
    Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric x (r + r + k)
      (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric
        (r + r) (C t) k x)) ≤ C1

/-- The full time-dependent divergence-form linear tensor operator
`(∇_i(A^{ij}(t) ∇_j u) + B^i(t) ∇_i u + C(t) u)(v)
  = A^{ij}(t) (∇_i ∇_j u)(v) + (∇_i A^{ij}(t)) (∇_j u)(v) + (B^i(t) ∇_i u)(v) + (C(t) u)(v)`
on `(0, r)`-tensor fields over the model cylinder (`paper/generic-type-i.tex`, line 16573),
evaluated at time `t` in an orthonormal frame `frame` of `cylinderMetric` on a tuple `v` of `r`
tangent vectors. -/
def divergenceFormOperator {r n : ℕ} {I_t : Set ℝ} {K : Set Cylinder} {a0 A1 B1 C1 : ℝ}
    (op : DivergenceFormOperator r n I_t K a0 A1 B1 C1)
    (frame : (x : Cylinder) → Fin 3 → TangentSpace CylinderModel x)
    (t : ℝ) (u : CylinderTensor r) (x : Cylinder)
    (v : Fin r → TangentSpace CylinderModel x) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3,
      tensor2Eval (op.A t) x (frame x i) (frame x j) *
        (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric r u 2 x)
          (Fin.cons (frame x i) (Fin.cons (frame x j) v)))
    + (∑ i : Fin 3, ∑ j : Fin 3,
        (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 2 (op.A t) 1 x)
          ![frame x i, frame x i, frame x j] *
          (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric r u 1 x)
            (Fin.cons (frame x j) v))
    + (∑ i : Fin 3, ∑ α : Fin r → Fin 3,
        (op.B t x) (Fin.cons (frame x i) (Fin.append v (fun k => frame x (α k)))) *
          (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric r u 1 x)
            (Fin.cons (frame x i) (fun k => frame x (α k))))
    + (∑ α : Fin r → Fin 3,
        (op.C t x) (Fin.append v (fun k => frame x (α k))) *
          (u x) (fun k => frame x (α k)))

/-! ## The harmonic-map heat flow of `lem:signed-long-harmonic` -/

/-- The variation field of a one-parameter family `Ψ` at `ε = 0`, in the target chart. -/
noncomputable def variationField (Ψ : ℝ → Cylinder → Cylinder) (p : Cylinder) :
    TangentSpace CylinderModel (Ψ 0 p) :=
  mfderiv (I := 𝓘(ℝ, ℝ)) (I' := CylinderModel) (fun eps : ℝ => Ψ eps p) 0 (1 : ℝ)

/-- The energy density of a map `u : Cylinder → Cylinder` between the two charts with respect
to a frame `e_i` of the model cylinder: `∑_i Q(du(e_i), du(e_i))`. For an orthonormal frame
this is the Dirichlet energy density `ḡ^{ij}(u^*Q)_{ij}` (`paper/generic-type-i.tex`, line
16330). -/
def frameEnergyDensity (Q : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (u : Cylinder → Cylinder) (p : Cylinder) : ℝ :=
  ∑ i : Fin 3, Q.inner (u p)
    (mfderiv (I := CylinderModel) (I' := CylinderModel) u p (frame p i))
    (mfderiv (I := CylinderModel) (I' := CylinderModel) u p (frame p i))

/-- The frame energy `∫ ∑_i Q(du(e_i), du(e_i)) dμ̄` of a map between the two charts. -/
def frameEnergy (Q : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (u : Cylinder → Cylinder) : ℝ :=
  ∫ p, frameEnergyDensity Q frame u p ∂cylinderGaussianMeasure

/-- The tension field `τ_{g_src,g_tgt}(u)` of a map `u : Cylinder → Cylinder`, as the
`L²`-gradient of the Dirichlet energy against the Riemannian volume measure of the source
metric `g_src` (`paper/generic-type-i.tex`, lines 16042 and 16330--16360).  This is exactly the
cylinder specialization `IsTargetTensionFieldCyl`; the frame is orthonormal for the source
metric. -/
def IsTensionField (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (u : Cylinder → Cylinder)
    (tau : (p : Cylinder) → TangentSpace CylinderModel (u p)) : Prop :=
  IsTargetTensionFieldCyl g_src g_tgt frame u tau

/-- The harmonic-map heat flow equation of `lem:signed-long-harmonic`
(`paper/generic-type-i.tex`, lines 16042 and 16308--16360):
`u_s = τ_{Q₁,Q₀}(u) + du(V₁) - V₀ ∘ u` on `[S, KS]`, with the chart velocities `V₀`, `V₁`.
The map `u` runs from the target chart to the reference chart, and the tension is the
unweighted tension with source metric `Q₁` and target metric `Q₀`.  The orthonormal frame is
time-dependent and is quantified inside each time slice; it is a proof device, not a global
object. -/
def FastIsHarmonicMapHeatFlow (S K : ℝ)
    (Q0 Q1 : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (V0 V1 : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (u : ℝ → Cylinder → Cylinder) : Prop :=
  ∀ s ∈ Set.Icc S (K * S),
    ∃ (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
      (tau : (p : Cylinder) → TangentSpace CylinderModel (u s p)),
      IsTensionField (Q1 s) (Q0 s) frame (u s) tau ∧
      ∀ p : Cylinder, HasMFDerivAt 𝓘(ℝ, ℝ) CylinderModel (fun s' : ℝ => u s' p) s
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (tau p + mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p (V1 s p)
            - V0 s (u s p)))

/-- The `C^k` closeness of a map `u : Cylinder → Cylinder` to the model metric, measured by the
`C^k` distance of the pulled-back metric `u^*ḡ` from `ḡ` on the comparison tube. This is the
available form of the `C^k` norm of a map (the alpha-Hölder part and the iterated `mfderiv`
norms of maps are not in the snapshot; see `the project notes`). -/
def mapCloseness (k : ℕ) (u : Cylinder → Cylinder)
    (hu : ContMDiff CylinderModel CylinderModel ∞ u)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel u p)) : ℝ :=
  CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
    (axialTube 1 1 1) k
    (Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞) cylinderMetric u
      hu hinj le_rfl (by rw [ENat.coe_top_add_one]))
    cylinderMetric cylinderMetric

/-- The `C^{k,α}` closeness of a map `u : Cylinder → Cylinder`, measured by the `C^{k,α}`
closeness of the pulled-back metric `u^*ḡ` to `ḡ` on the comparison tube.  This is the
available form of the map norm in the snapshot; it uses the full Hölder seminorm of the `k`-th
covariant derivative of the pullback metric, so the exponent `α` is genuinely used
(`paper/generic-type-i.tex`, line 16022). -/
def mapCHolderCloseness (k : ℕ) (α : ℝ) (u : Cylinder → Cylinder)
    (hu : ContMDiff CylinderModel CylinderModel ∞ u)
    (hinj : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel u p)) : ℝ :=
  mapCloseness k u hu hinj +
    tensorHolderSeminormOn (axialTube 1 1 1) 2 k α
      (metricTensorField (I := CylinderModel) (M := Cylinder)
        (Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞)
          cylinderMetric u hu hinj le_rfl (by rw [ENat.coe_top_add_one])) -
        metricTensorField (I := CylinderModel) (M := Cylinder) cylinderMetric)

/-- Bounded displacement and bounded `C^{k,α}` norm on every closed unit block of time, the
uniqueness class of `lem:signed-long-harmonic` (`paper/generic-type-i.tex`, line 16033).  The
map's spatial derivatives through order `k` are bounded through the `C^{k,α}` pullback-metric
closeness `mapCHolderCloseness`. -/
def BoundedOnUnitBlocks (k : ℕ) (α : ℝ) (u : ℝ → Cylinder → Cylinder) : Prop :=
  ∀ (s : ℝ) (_m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    (∀ s' ∈ Set.Icc s (s + 1), ∀ p : Cylinder,
      (riemannianEDistOf cylinderMetric (u s' p) (u s p)).toReal ≤ C) ∧
    (∀ (s' : ℝ) (_hs' : s' ∈ Set.Icc s (s + 1))
        (hu : ContMDiff CylinderModel CylinderModel ∞ (u s'))
        (hi : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel (u s') p)),
      mapCHolderCloseness k α (u s') hu hi ≤ C)

/-- The *normalized* initial metric `b = g/T(g) = w.flow.base.metric 0` of a marked witness, as
a symmetric two-tensor (`paper/generic-type-i.tex`, lines 15114--15117 and 17547--17549: the
comparison and the secant `h = (b' - b)/γ` are for the normalized flow of lifespan one). -/
def normalizedInitial {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
  (w.flow.base.metric 0).toSymmTensor02Field

/-- The sequence of other witnesses that `prop:fixed-source-exclusion` excludes
(`paper/generic-type-i.tex`, lines 18025--18040): numbers `L_i > 0` with
`γ_i = L_i + |T_i - T| → 0`, `(g_i - g)/L_i → 𝔏.tensor` in `C^∞`, on a signed axis
`|y_i - y| = o(γ_i log(1/γ_i))`, and on a reflected axis the target has the marked plane
class of the source. -/
def IsSourceSequence {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M]
    (X : CylinderExponents)
    (L : Marking X (M := M))
    (w : MarkedWitness X L) (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ) : Prop :=
  (∀ i, 0 < Li i) ∧
  Tendsto (fun i => Li i + |(w_i i).T - w.T|) atTop (𝓝 0) ∧
  (∀ (k : ℕ), ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
    tensorCNormSup L.background k
      (fastSecant w.metric.toSymmTensor02Field (w_i i).metric.toSymmTensor02Field (Li i) -
        L.tensor) ≤ eps) ∧
  (¬ L.kind.isReflected → ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
    ∀ y y' : ℝ, (w_i i).mark_arc = some y' → w.mark_arc = some y →
      |y' - y| ≤ eps * (Li i + |(w_i i).T - w.T|) *
        Real.log (1 / (Li i + |(w_i i).T - w.T|))) ∧
  (L.kind = CylinderType.reflected → ∀ r : ReflectedAxisData M, L.reflected = some r →
    ∀ᶠ i in atTop, ∃ P : ReflectedPlaneClass X L (w_i i).chart, P.planeClass = r.planeClass)

/-- The exponent `λ = 1/2` on a signed axis and `λ = 0` under reflection
(`paper/generic-type-i.tex`, lines 18024--18028 and 15704). -/
def axisLambda (k : CylinderType) : ℝ :=
  match k with
  | CylinderType.reflected => 0
  | _ => 1 / 2

/-! ## The four remainders of `lem:uniform-fast-secants` (lines 17545--17570) -/

/-- The chart pullback of the normalized initial metric `b = g/T(g)` along the time-zero chart of
a marked witness. -/
def witnessInitialPullback {X : CylinderExponents}
    {L : Marking X
      (M := M)} (w : MarkedWitness X L) :
    SmoothRiemannianMetric CylinderModel Cylinder :=
  chartPullback (fun t : ℝ => w.flow.base.metric t) (w.chart 0) (w.chart_smooth 0)
    (w.chart_immersion 0) 0

/-- The reference chart pullback `Q_s = e^s F_s^* g(t_s)` of a marked witness at a prescribed
rescaled time `s`. -/
def witnessChartPullbackAt {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (s : ℝ) : SmoothRiemannianMetric CylinderModel Cylinder :=
  chartPullback (fun t : ℝ => w.flow.base.metric t) (w.chart s) (w.chart_smooth s)
    (w.chart_immersion s) s

/-- The shifted reference chart pullback `Q_S(b) = e^S F_S^* g(1 - (1 + b) e^{-S})`
(`paper/generic-type-i.tex`, lines 14325 and 14349), agreeing with `witnessChartPullbackAt w S`
at `b = 0`. -/
def shiftedChartPullback {X : CylinderExponents} {L : Marking X (M := M)}
    (w : MarkedWitness X L) (S b : ℝ) : SmoothRiemannianMetric CylinderModel Cylinder :=
  Bundle.ContMDiffRiemannianMetric.pullback (n := ∞) (s := ∞) (m := ∞)
    (scaleMetric (Real.exp S) (Real.exp_pos S)
      (w.flow.base.metric (1 - (1 + b) * Real.exp (-S))))
    (w.chart S) (w.chart_smooth S) (w.chart_immersion S) le_rfl
    (by rw [ENat.coe_top_add_one])

/-- The shifted reference scalar curvature `q_b(p) = R(Q_S(b))(p)`
(`paper/generic-type-i.tex`, line 14349). -/
def shiftedScalarCurvature {X : CylinderExponents} {L : Marking X (M := M)}
    (w : MarkedWitness X L) (S b : ℝ) (p : Cylinder) : ℝ :=
  metricScalarAt (I := CylinderModel) (M := Cylinder) (shiftedChartPullback w S b) p

/-- Links a clock perturbation `κ : ClockPerturbation T` to the chart's scalar curvature
difference quotient `κ_b = (q_b - q₀)/b` for `b ≠ 0` and its derivative
`κ₀ = ∂_b q_b|_{b=0}` at `b = 0` (`paper/generic-type-i.tex`, lines 14384--14387), with
`|b| ≤ 1/4`. -/
def IsChartClockPerturbation {X : CylinderExponents} {L : Marking X (M := M)}
    {T : ScalarTestPair} (w : MarkedWitness X L) (S b : ℝ)
    (κ : ClockPerturbation T) : Prop :=
  |b| ≤ 1 / 4 ∧
  (b ≠ 0 → ∀ p : Cylinder,
    κ.kappa p = (shiftedScalarCurvature w S b p - shiftedScalarCurvature w S 0 p) / b) ∧
  (b = 0 → ∀ p : Cylinder,
    HasDerivAt (fun c : ℝ => shiftedScalarCurvature w S c p) (κ.kappa p) 0)

/-- The slice scalar measurement maximum `M_s = max_η |∫ η (R(G_s) - R(Q_s)) dμ̄|` over the
two tests `ρ, ψ` (`paper/generic-type-i.tex`, line 17074). -/
def sliceScalarMeasurementMax {X : CylinderExponents} {L : Marking X (M := M)}
    (T : ScalarTestPair) (s : ℝ) (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) : ℝ :=
  let Q := witnessChartPullbackAt w s
  let G := scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)
  max |scalarTestFunctional T.rho Q G| |scalarTestFunctional T.psi Q G|

/-- The terminal two-functional remainder `|𝓣_b(h)| + |Λ_b(h)|` (`paper/generic-type-i.tex`,
line 17535), for the secant `h = (b' - b)/γ`.  This is the left-hand side of
`eq:necessary-two-flow-bound` (`paper:17534--17536`). -/
def necessaryRemainder {X : CylinderExponents}
    {L : Marking X
      (M := M)}
    (w w' : MarkedWitness X L) (γ : ℝ) : ℝ :=
  |w.functionals.time (fastSecant (normalizedInitial w) (normalizedInitial w') γ)|
    + |w.functionals.shape (fastSecant (normalizedInitial w) (normalizedInitial w') γ)|

/-- The two initial scalar measurements of `cor:initial-synchronous-observations` at the
regular time `T - e^{-S}` (normalized time `S`), after division by `γ` and comparing against
`-𝓣_b(h)` and `Λ_b(h)` (`paper/generic-type-i.tex`, lines 14152, 14313--14315, 17562--17565):
`|e^{-S} M_ρ / γ + 𝓣_b(h)| + |e^{-λS}(M_{ψ_i} - θ M_ρ) / γ - Λ_b(h)|`, where
`ψ_i = T.psiNormalized` and `θ = thetaFromClock T κ = (∫ ψ_i κ_b dμ)/(∫ ρ κ_b dμ)`. -/
def initialScalarRemainder {X : CylinderExponents}
    {L : Marking X
      (M := M)} (T : ScalarTestPair) (κ : ClockPerturbation T) (S lam : ℝ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (γ : ℝ) : ℝ :=
  let Q : SmoothRiemannianMetric CylinderModel Cylinder := witnessChartPullbackAt w S
  let G : SmoothRiemannianMetric CylinderModel Cylinder :=
    scaleMetric (Real.exp S) (Real.exp_pos S) (comp.pulledBack S)
  let h : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
    fastSecant (normalizedInitial w) (normalizedInitial w') γ
  |Real.exp (-S) * scalarTestFunctional T.rho Q G / γ + w.functionals.time h|
    + |Real.exp (-(lam * S)) *
        (scalarTestFunctional T.psiNormalized Q G
          - thetaFromClock T κ * scalarTestFunctional T.rho Q G) / γ
      - w.functionals.shape h|

/-- The normalized axial expansion error
`‖(v(s) - a(s) X(s)) / (γ e^{λs}) - 𝒱_b(h)‖_ℋ` at time `s ∈ [S, H]`
(`paper/generic-type-i.tex`, lines 16559 and 17566--17567), where `v(s) = cutoffShapeTensor`,
`a(s) = timeTranslationCoeff`, `X(s) = Xhom s`, and `𝒱_b(h) = shapeLimitTensor`. -/
def axialExpansionRemainder {X : CylinderExponents} {L : Marking X (M := M)}
    (s lam c_b : ℝ) (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Xhom : ℝ → CylinderTensor 2) (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (γ : ℝ) : ℝ :=
  let Q := witnessChartPullbackAt w s
  let G := scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)
  let h := fastSecant (normalizedInitial w) (normalizedInitial w') γ
  let a := timeTranslationCoeff χ hχ Q G
  let v := cutoffShapeTensor χ hχ Q G
  l2NormTensor ((Real.exp (-(lam * s)) / γ) • (v - a • Xhom s)
    - shapeLimitTensor L.kind (w.functionals.shape h) c_b)

/-- The axial component `(G - Q)(∂_x, ∂_x)` of the difference of two metrics on the model
cylinder. -/
def axialMetricComponent (Q G : SmoothRiemannianMetric CylinderModel Cylinder)
    (p : Cylinder) : ℝ :=
  G.inner p (0, 1) (0, 1) - Q.inner p (0, 1) (0, 1)

/-- The scalar residual `|e^{-S} a(S)/γ - 𝓣_b(h)|` of \eqref{eq:proper-seeded}
(`paper/generic-type-i.tex`, lines 15531 and 16420). -/
def seededScalarRemainder {X : CylinderExponents}
    {L : Marking X (M := M)} (S : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t))
    (gamma : ℝ) : ℝ :=
  |Real.exp (-S) *
      timeTranslationCoeff χ hχ
        (witnessChartPullbackAt w S)
        (scaleMetric (Real.exp S) (Real.exp_pos S) (comp.pulledBack S)) / gamma
    - w.functionals.time (fastSecant (normalizedInitial w) (normalizedInitial w') gamma)|

/-- The Gaussian `L²` tensor residual
`‖e^{-λS} v(S)/γ - 𝒱_b(h)‖_ℋ` of \eqref{eq:proper-seeded}
(`paper/generic-type-i.tex`, lines 15531 and 16420). -/
def seededTensorRemainder {X : CylinderExponents}
    {L : Marking X (M := M)} (S lam c_b : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t))
    (gamma : ℝ) : ℝ :=
  let Q := witnessChartPullbackAt w S
  let G := scaleMetric (Real.exp S) (Real.exp_pos S) (comp.pulledBack S)
  let h := fastSecant (normalizedInitial w) (normalizedInitial w') gamma
  l2NormTensor ((Real.exp (-(lam * S)) / gamma) • cutoffShapeTensor χ hχ Q G
    - shapeLimitTensor L.kind (w.functionals.shape h) c_b)

/-- The combined seeded-expansion remainder of \eqref{eq:proper-seeded}
(`paper/generic-type-i.tex`, lines 15531 and 17562): the sum of the scalar residual
`|e^{-S} a(S)/γ - 𝓣_b(h)|` and the Gaussian `L²` tensor residual
`‖e^{-λS} v(S)/γ - 𝒱_b(h)‖_ℋ`. -/
def seededRemainder {X : CylinderExponents}
    {L : Marking X (M := M)} (S lam c_b : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t))
    (gamma : ℝ) : ℝ :=
  seededScalarRemainder S χ hχ w w' comp gamma
    + seededTensorRemainder S lam c_b χ hχ w w' comp gamma

/-! ## The stopped comparison data of `lem:stopped-chart-overlap` -/

/-- The scalar-curvature difference `R(G) - R(Q)` on the model cylinder. -/
def scalarDifference (Q G : SmoothRiemannianMetric CylinderModel Cylinder)
    (p : Cylinder) : ℝ :=
  metricScalarAt (I := CylinderModel) (M := Cylinder) G p
    - metricScalarAt (I := CylinderModel) (M := Cylinder) Q p

/-- The tensor cutoff equations of the comparison (`paper/generic-type-i.tex`, lines
16411--16419): for the cut-off tensors `w_s = χ (G_s - Q_s)` and `p_s = χ · 2 Ric(Q_s)` on
`[S, F]`,
- `w_s, p_s ∈ V = H¹(dμ̄)` (`IsH1Tensor`), `f_s, g_s` are `V*`-integrable (`IsVDualIntegrable`),
  and `(vDualNormTensor (f s))²`, `(vDualNormTensor (g s))²` are integrable on unit subintervals
  (so no Bochner norm degenerates to `0` from nonintegrability);
- `w' = L w + B^full w + f` and `p' = L p + B^lin p - p + g` where `L = Δ_{f̄} + 2 Rm_{ḡ}`
  (`IsModelLTensor`);
- `B^full, B^lin` are linear operators with `V → V*` norm at most `C_B S δ`
  (`HasVDualOperatorBound`);
- the cutoff commutators `f, g` have unit-interval `L²(V*)` norm at most
  `Ccomm S^{Cexp} exp(-ccomm S^{2m})`;
- the denominator `(p_s, e₀)` is uniformly bounded below (`≥ 1/2`). -/
def CutoffEquations (m : ℕ) (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q G : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (c' S F : ℝ) (Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2)
    (C_B δ Ccomm Cexp ccomm : ℝ) : Prop :=
  IsEvenAxialCutoff χ c' S m ∧
  HasVDualOperatorBound Bfull S F (C_B * S * δ) ∧
  HasVDualOperatorBound Blin S F (C_B * S * δ) ∧
  (∀ s ∈ Set.Icc S F,
    IsH1Tensor (cutoffDiffTensor χ hχ (Q s) (G s)) ∧
    IsH1Tensor (cutoffRicciTensor χ hχ (Q s)) ∧
    1 / 2 ≤ l2InnerTensor (cutoffRicciTensor χ hχ (Q s)) cylinderSphereTensor) ∧
  ∃ (Lw Lp f g : ℝ → CylinderTensor 2),
    (∀ s ∈ Set.Icc S F,
      IsModelLTensor (cutoffDiffTensor χ hχ (Q s) (G s)) (Lw s) ∧
        IsModelLTensor (cutoffRicciTensor χ hχ (Q s)) (Lp s) ∧
        IsVDualIntegrable (f s) ∧ IsVDualIntegrable (g s)) ∧
    (∀ u : ℝ, S ≤ u → u + 1 ≤ F →
      IntegrableOn (fun s => (vDualNormTensor (f s)) ^ 2) (Set.Icc u (u + 1)) ∧
      IntegrableOn (fun s => (vDualNormTensor (g s)) ^ 2) (Set.Icc u (u + 1)) ∧
      l2VDualNormOn u (u + 1) f ≤ Ccomm * S ^ Cexp * Real.exp (-(ccomm * S ^ (2 * m))) ∧
      l2VDualNormOn u (u + 1) g ≤ Ccomm * S ^ Cexp * Real.exp (-(ccomm * S ^ (2 * m)))) ∧
    (∀ s ∈ Set.Icc S F, ∀ (x : Cylinder) (v u : TangentSpace CylinderModel x),
      HasDerivAt (fun t : ℝ => tensor2Eval (cutoffDiffTensor χ hχ (Q t) (G t)) x v u)
        (tensor2Eval (Lw s + Bfull s (cutoffDiffTensor χ hχ (Q s) (G s)) + f s) x v u) s) ∧
    (∀ s ∈ Set.Icc S F, ∀ (x : Cylinder) (v u : TangentSpace CylinderModel x),
      HasDerivAt (fun t : ℝ => tensor2Eval (cutoffRicciTensor χ hχ (Q t)) x v u)
        (tensor2Eval (Lp s + Blin s (cutoffRicciTensor χ hχ (Q s))
          - cutoffRicciTensor χ hχ (Q s) + g s) x v u) s)

/-- The homogeneous slope family `X(s) = v^c(s) / a^c(s)` of `paper/generic-type-i.tex`,
lines 16420--16424 and 16489--16493: `(v^c, a^c)` solves the homogeneous `(v, a)` system
with forcing `f = g = 0` and initial data `(0, 1)` at `S`. -/
def IsCutoffHomogeneousSlope
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (S H : ℝ) (Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2)
    (Xhom : ℝ → CylinderTensor 2) : Prop :=
  ∃ (vc Lvc : ℝ → CylinderTensor 2) (ac : ℝ → ℝ),
    vc S = 0 ∧ ac S = 1 ∧
    (∀ s ∈ Set.Icc S H, 0 < ac s ∧ IsH1Tensor (vc s) ∧ Xhom s = (ac s)⁻¹ • vc s) ∧
    (∀ s ∈ Set.Icc S H,
      let ps := cutoffRicciTensor χ hχ (Q s)
      let Dhom := Bfull s (vc s) + ac s • (Bfull s ps - Blin s ps)
      let denom := l2InnerTensor ps cylinderSphereTensor
      let projCoeff := l2InnerTensor Dhom cylinderSphereTensor / denom
      IsModelLTensor (vc s) (Lvc s) ∧
      (∀ (x : Cylinder) (u₁ u₂ : TangentSpace CylinderModel x),
        HasDerivAt (fun t : ℝ => tensor2Eval (vc t) x u₁ u₂)
          (tensor2Eval (Lvc s + Dhom - projCoeff • ps) x u₁ u₂) s) ∧
      HasDerivAt ac (ac s + projCoeff) s)

/-- The data of a stopped comparison between two marked witnesses `w, w'` at a prescribed
parameter `gamma ∈ (0, 1)` and a FIXED trim scale `ctrim ∈ (0, 1/4]` and controlled even cutoff
profile `eta` (`paper/generic-type-i.tex`, lines 16414--16420, 16660--16690, and 17299--17313):
- pins `chi = scaledAxialCutoff eta ctrim S X.m`, preventing shrinking `ctrim → 0` at fixed `S`;
- binds `comp : HarmonicComparisonMap` directly to `(w.chart, S, H)` with the harmonic map heat
  flow equation and agreement with the actual earlier Bamler--Kleiner comparison on
  `{|x| ≤ 2 * ctrim * S ^ X.m} ⊆ {|x| ≤ comp.joinRadius}` at `S`;
- ties `Q`, `G`, `xi`, and `D.aCoeff s = (w_s, e₀) / (p_s, e₀)` directly to `(w, w', comp)`. -/
structure StoppedChartData (X : CylinderExponents)
    (L : Marking X (M := M))
    (w w' : MarkedWitness X L) (gamma ctrim : ℝ) (eta : ℝ → ℝ) where
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  ctrim_pos : 0 < ctrim
  ctrim_le : ctrim ≤ 1 / 4
  /-- The trim constant is tied to the marking's chart constant `c_*`, not freely chosen
  (`paper/generic-type-i.tex`, line 16414: `R_* = c_0 S^m`). -/
  ctrim_le_cstar : ctrim ≤ (L.cstar : ℝ)
  eta_profile : IsEvenCutoffProfile eta
  /-- The actual harmonic comparison map between the two normalized witness flows. -/
  comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
    (fun t : ℝ => w'.flow.base.metric t)
  /-- The incoming time `S`. -/
  S : ℝ
  /-- The endpoint `F`. -/
  F : ℝ
  /-- The final time `H`. -/
  H : ℝ
  /-- The stopping time `S_stop`. -/
  S_stop : ℝ
  /-- The reference metrics `Q_s`, tied to `w.chart s` via `Q_eq`. -/
  Q : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  /-- The pulled-back target metrics `G_s`, tied to `comp.pulledBack s` via `G_eq`. -/
  G : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  /-- The axial coordinate `ξ` of the transported material mark, tied to `(w, w', comp)`. -/
  xi : ℝ → ℝ
  /-- The even axial cutoff `χ = scaledAxialCutoff eta ctrim S X.m` (line 16414). -/
  chi : Cylinder → ℝ
  chi_eq : chi = scaledAxialCutoff eta ctrim S X.m
  chi_smooth : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ chi
  chi_cutoff : IsEvenAxialCutoff chi ctrim S X.m
  S_eq : S = X.a0 * Real.log (1 / gamma)
  /-- The exponent `D` used for the final time `H = D log(1/γ)`: `X.D` on a signed axis and
  `X.Dref` under reflection (lines 15705--15706). -/
  Dexp : ℝ
  Dexp_eq : Dexp = if L.kind.isReflected then X.Dref else X.D
  H_eq : H = Dexp * Real.log (1 / gamma)
  comp_S_eq : comp.S = S
  comp_H_eq : comp.H = H
  comp_chart0_eq : comp.chart0 = w.chart
  comp_chart1_eq : comp.chart1 = w'.chart
  comp_join_covers_cutoff : 2 * ctrim * S ^ X.m ≤ comp.joinRadius
  /-- The reference chart is deck-orbit injective on the used tube `{|x| ≤ ctrim * S^X.m}`. -/
  chart0_inj_on_tube : ∀ s ∈ Set.Icc S F, ∀ p q : Cylinder,
    |axial p| ≤ ctrim * S ^ X.m → |axial q| ≤ ctrim * S ^ X.m →
      w.chart s p = w.chart s q → p = q ∨ p = L.kind.deck q
  /-- The target chart is deck-orbit injective on the used tube. -/
  chart1_inj_on_tube : ∀ s ∈ Set.Icc S F, ∀ p q : Cylinder,
    |axial p| ≤ ctrim * S ^ X.m → |axial q| ≤ ctrim * S ^ X.m →
      w'.chart s p = w'.chart s q → p = q ∨ p = L.kind.deck q
  Q_eq : ∀ s ∈ Set.Icc S F,
    Q s = chartPullback (fun t : ℝ => w.flow.base.metric t)
      (w.chart s) (w.chart_smooth s) (w.chart_immersion s) s
  G_eq : ∀ s ∈ Set.Icc S F,
    G s = scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)
  xi_eq : ∀ s ∈ Set.Icc S F, ∀ p_mark : M, w.mark_point = some p_mark →
    ∃ z0 z1 : Cylinder, w.chart s z0 = p_mark ∧ |axial z0| ≤ ctrim * S ^ X.m ∧
      comp.u s z1 = z0 ∧ axial z1 = xi s
  /-- The transported material coordinate `z1` is unique up to the `L.kind.deck`-orbit in the
  target chart on the used tube; on a signed axis `axial z1'` equals `xi s`, and on all quotient
  types `|axial z1'| = |xi s|`. -/
  xi_unique : ∀ s ∈ Set.Icc S F, ∀ p_mark : M, w.mark_point = some p_mark →
    ∀ z0 z0' z1 z1' : Cylinder,
      w.chart s z0 = p_mark → |axial z0| ≤ ctrim * S ^ X.m → comp.u s z1 = z0 →
      w.chart s z0' = p_mark → |axial z0'| ≤ ctrim * S ^ X.m → comp.u s z1' = z0' →
        (z1' = z1 ∨ z1' = L.kind.deck z1) ∧
        (¬ L.kind.isReflected → axial z1' = xi s) ∧
        |axial z1'| = |xi s|
  stop_eq : S_stop = firstExit S H (S ^ X.ell) xi
  /-- The endpoint satisfies `S + 4 ≤ F ≤ H` (line 17304). -/
  F_lower : S + 4 ≤ F
  F_mem : F ≤ H
  xi_le : ∀ s ∈ Set.Icc S F, |xi s| ≤ S ^ X.ell

/-- The manuscript's time-translation coefficient `a(s) = (w_s, e₀) / (p_s, e₀)` associated with
a `StoppedChartData` (`paper/generic-type-i.tex`, line 16420). -/
def StoppedChartData.aCoeff {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} {gamma ctrim : ℝ} {eta : ℝ → ℝ}
    (D : StoppedChartData X L w w' gamma ctrim eta) (s : ℝ) : ℝ :=
  timeTranslationCoeff D.chi D.chi_smooth (D.Q s) (D.G s)

/-- The scalar measurement `m_ψ(s) = ∫ ψ (R(G_s) - R(Q_s)) dμ̄` on the stopped interval. -/
def stoppedMeasurement (T : ScalarTestPair)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  scalarTestFunctional T.psi Q G

/-! ## The statements -/

/-- Spatial Hölder estimates for the product heat equation, scalar case
(`paper/generic-type-i.tex`, lines 15916--15935). Let `P_t` be the heat kernel of
`∂_x² - (x/2)∂_x + Δ_S + B` on `S²_{√2} × ℝ`, `0 < α < 1`, `0 < h ≤ 1`, `F` a bounded
strongly measurable family in `C^{j,α}` with `M = sup_{0≤u≤h} ‖F(u)‖_{C^{j,α}}`, and
`v(t) = ∫_0^t P_{t-u}F(u)du`. Then for `0 ≤ t ≤ h`,
`‖v(t)‖_{C^{j+2,α}} ≤ C M` and `‖v(t)‖_{C^{j+1,α}} ≤ C √h M`, with `C` independent of `h`
and `F`.  The `X^{j,α}_0` clause is the manuscript's conditional strong-continuity statement:
if every `F(u)` lies in `X^{j,α}_0` and `F` is continuous there, then `v` is continuous into
`X^{j+2,α}_0` at `t = 0`.  `Mbound` is an upper bound for every slice (the supremum, not assumed
attained); strong measurability is recorded pointwise and almost everywhere. -/
def Sec15ProductHeatSpatialHolderStatement : Prop :=
  ∀ (P : ProductHeatKernel) (j : ℕ) (α : ℝ), 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℝ) (F : ℝ → CylinderTensor 0) (Mbound : ℝ) (v : ℝ → CylinderTensor 0),
        0 < h → h ≤ 1 →
        (∀ u ∈ Set.Icc (0 : ℝ) h, cHolderNorm j α (F u) ≤ Mbound) →
        (∀ x : Cylinder, Measurable (fun u : ℝ => tensor0FunCyl (F u) x)) →
        (∀ x : Cylinder, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) h)),
          |tensor0FunCyl (F u) x| ≤ Mbound) →
        (∀ u ∈ Set.Icc (0 : ℝ) h, IsX0Scalar j α (F u)) →
        (∀ u ∈ Set.Icc (0 : ℝ) h,
          ContinuousAt (fun u' : ℝ => cHolderNorm j α (F u' - F u)) u) →
        (∀ (t : ℝ) (x : Cylinder), tensor0FunCyl (v t) x =
          productHeatDuhamel P (fun u y => tensor0FunCyl (F u) y) t x) →
        (∀ t ∈ Set.Icc (0 : ℝ) h, cHolderNorm (j + 2) α (v t) ≤ C * Mbound) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) h,
          cHolderNorm (j + 1) α (v t) ≤ C * Real.sqrt h * Mbound) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) h, IsX0Scalar (j + 2) α (v t)) ∧
        Tendsto (fun t : ℝ => cHolderNorm (j + 2) α (v t)) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Spatial Hölder estimates for the product heat equation, `TS²` case
(`paper/generic-type-i.tex`, lines 15916--15935: "on scalars or on the pullback of `TS²`").
The section is represented by a one-form (the metric dual of a section of `TS²`); `Δ` is the
round rough Laplacian of the product connection and `B` the fixed scalar endomorphism.  The
estimates and the `X^{j,α}_0` strong-continuity clause are the same as in the scalar case, with
the tensor `C^{j,α}` norm of `oneFormCHolderNorm`. -/
def Sec15ProductHeatTensorHolderStatement : Prop :=
  ∀ (P : ProductHeatKernel) (j : ℕ) (α : ℝ), 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℝ) (F : ℝ → CylinderTensor 1) (Mbound : ℝ) (v : ℝ → CylinderTensor 1),
        0 < h → h ≤ 1 →
        (∀ u ∈ Set.Icc (0 : ℝ) h, oneFormCHolderNorm j α (F u) ≤ Mbound) →
        (∀ (x : Cylinder) (v : TangentSpace CylinderModel x),
          Measurable (fun u : ℝ => (F u x) ![v])) →
        (∀ (x : Cylinder) (v : TangentSpace CylinderModel x),
          ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) h)),
            |(F u x) ![v]| ≤ Mbound) →
        (∀ u ∈ Set.Icc (0 : ℝ) h, IsHorizontalOneForm (F u)) →
        (∀ u ∈ Set.Icc (0 : ℝ) h, IsX0Tensor 1 j α (F u)) →
        (∀ u ∈ Set.Icc (0 : ℝ) h,
          ContinuousAt (fun u' : ℝ => tensorCHolderNorm 1 j α (F u' - F u)) u) →
        (∀ t ∈ Set.Icc (0 : ℝ) h, IsHorizontalOneForm (v t)) →
        IsTensorProductHeatEvolution P h F v →
        (∀ t ∈ Set.Icc (0 : ℝ) h, oneFormCHolderNorm (j + 2) α (v t) ≤ C * Mbound) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) h,
          oneFormCHolderNorm (j + 1) α (v t) ≤ C * Real.sqrt h * Mbound) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) h, IsX0Tensor 1 (j + 2) α (v t)) ∧
        Tendsto (fun t : ℝ => oneFormCHolderNorm (j + 2) α (v t)) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Lemma `lem:signed-long-harmonic` (`paper/generic-type-i.tex`, lines 16020--16039): fix
`k ≥ 4`, `0 < α < 1`, `K > 1`, `S ≥ 1`, `δ > 0` with `S²δ < 1`.  Let `Q_i` be smooth families
of metrics on the complete product with `‖Q_i - ḡ‖_{C^{k+3,α}} ≤ δ`, let `V_i` be their chart
velocities with `Z_i = V_i + (x/2)∂_x` of `C^{k+2,α}` norm at most `δ`, and require
`Q_i - ḡ`, `Z_i` to be supported in a bounded axial interval.  Let the initial map `u_S` be
smooth, equal to a model translation outside `|x| ≤ 1`, within `δ` of it in `C^{k+1,α}` and in
first-derivative distortion.  For small `S²δ` and `S ≥ 1` the target-to-reference initial value
problem
`u_s = τ_{Q₁,Q₀}(u) + du(V₁) - V₀ ∘ u`, `u(S) = u_S` has a smooth solution up to `KS`, unique
among solutions whose displacement and `C^{k,α}` norm are bounded on every closed unit block;
every time slice is a diffeomorphism; its `C^{k-1,α}` distortion of the model metric is at most
`C S δ`, independent of the initial axial translation `y₀`.  If the coefficients are invariant
under the deck action and `u_S` is equivariant, the solution is equivariant. -/
def LemSignedLongHarmonicStatement : Prop :=
  ∀ (k : ℕ) (_hk : 4 ≤ k) (α : ℝ) (_hα0 : 0 < α) (_hα1 : α < 1) (K : ℝ) (_hK : 1 < K)
    (S δ : ℝ) (_hS : 1 ≤ S) (_hδ : 0 < δ) (kind : CylinderType)
    (Q0 Q1 : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (V0 V1 : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Z0form Z1form : ℝ → CylinderTensor 1),
    (∀ s ∈ Set.Icc S (K * S), metricCHolderNorm (k + 3) α (Q0 s) ≤ δ) →
    (∀ s ∈ Set.Icc S (K * S), metricCHolderNorm (k + 3) α (Q1 s) ≤ δ) →
    (∀ (s : ℝ) (p : Cylinder) (v : TangentSpace CylinderModel p),
      Z0form s p ![v] = cylinderMetric.inner p (V0 s p - dilationVec p) v) →
    (∀ (s : ℝ) (p : Cylinder) (v : TangentSpace CylinderModel p),
      Z1form s p ![v] = cylinderMetric.inner p (V1 s p - dilationVec p) v) →
    (∀ s ∈ Set.Icc S (K * S), oneFormCHolderNorm (k + 2) α (Z0form s) ≤ δ) →
    (∀ s ∈ Set.Icc S (K * S), oneFormCHolderNorm (k + 2) α (Z1form s) ≤ δ) →
    (∃ R : ℝ, 0 < R ∧ ∀ s ∈ Set.Icc S (K * S),
      MetricSupportedIn R (Q0 s) ∧ MetricSupportedIn R (Q1 s) ∧
        VelocityErrorSupportedIn R (V0 s) ∧ VelocityErrorSupportedIn R (V1 s)) →
    (∀ s ∈ Set.Icc S (K * S), DeckInvariantMetric kind (Q0 s) ∧
      DeckInvariantMetric kind (Q1 s)) →
    (∀ s ∈ Set.Icc S (K * S), DeckEquivariantVectorField kind (V0 s) ∧
      DeckEquivariantVectorField kind (V1 s)) →
    (S ^ 2 * δ < 1) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (y₀ : ℝ) (uS : Cylinder → Cylinder),
        (huS : ContMDiff CylinderModel CylinderModel ∞ uS) →
        (hiS : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel uS p)) →
        (∀ p : Cylinder, axial p ∉ Set.Icc (-1) 1 →
          uS p = (p.1, axial p + y₀)) →
        (∀ p : Cylinder,
          (riemannianEDistOf cylinderMetric (uS p) (p.1, axial p + y₀)).toReal ≤ δ) →
        (∀ (p : Cylinder) (v : TangentSpace CylinderModel p),
          cylinderMetric.inner (uS p)
              (mfderiv (I := CylinderModel) (I' := CylinderModel) uS p v)
              (mfderiv (I := CylinderModel) (I' := CylinderModel) uS p v)
            ≤ (1 + δ) * cylinderMetric.inner p v v) →
        mapCHolderCloseness (k + 1) α uS huS hiS ≤ δ →
        ∃ u : ℝ → Cylinder → Cylinder,
          (∀ s ∈ Set.Icc S (K * S), ContMDiff CylinderModel CylinderModel ∞ (u s)) ∧
          FastIsHarmonicMapHeatFlow S K Q0 Q1 V0 V1 u ∧
          (∀ p : Cylinder, u S p = uS p) ∧
          (∀ s ∈ Set.Icc S (K * S), Function.Bijective (u s) ∧
            ∀ p : Cylinder, Function.Injective
              (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p)) ∧
          DistortionBound Q0 Q1 u (C * S * δ) ∧
          DistortionCHolderBound k α Q0 Q1 u S K (C * S * δ) ∧
          (∀ (s : ℝ) (_hs : s ∈ Set.Icc S (K * S))
            (hsm : ContMDiff CylinderModel CylinderModel ∞ (u s))
            (him : ∀ p : Cylinder, Function.Injective
              (mfderiv CylinderModel CylinderModel (u s) p)),
            mapCHolderCloseness (k - 1) α (u s) hsm him ≤ C * S * δ) ∧
          (DeckEquivariantMap kind uS → ∀ s ∈ Set.Icc S (K * S),
            DeckEquivariantMap kind (u s)) ∧
          (∀ (u' : ℝ → Cylinder → Cylinder),
            (∀ s ∈ Set.Icc S (K * S), ContMDiff CylinderModel CylinderModel ∞ (u' s)) →
            FastIsHarmonicMapHeatFlow S K Q0 Q1 V0 V1 u' →
            (∀ p : Cylinder, u' S p = uS p) → BoundedOnUnitBlocks k α u' →
            ∀ s ∈ Set.Icc S (K * S), ∀ p : Cylinder, u' s p = u s p)

/-- Interior estimate on a comparison interval (`paper/generic-type-i.tex`, lines 16571--16592):
on the fixed bounded cylinder with inner radius `Rin` and outer radius `Rout > Rin`, for any
tensor rank `r`, derivative order `n ≥ 1`, and numerical ellipticity/coefficient bounds
`(a0, A1, B1, C1)`, there exists a constant `Cn > 0` depending only on `(r, n, Rin, Rout, a0,
A1, B1, C1)` such that for time-dependent divergence-form operators with uniform spatial bounds
on `cylinderSlab Rout`:
1. (Unit interval `[0, 1]`) If `u` solves `op` on `[0, 1] × cylinderSlab Rout`, then
   `‖u(1)‖_{H^n(inner)} ≤ Cn ‖u‖_{L²([0,1] × outer)}`.
2. (Shorter interval `[0, T₁]`, `0 < T₁ < 1`) If `u` solves `op` on `[0, T₁] × cylinderSlab Rout`,
   then `‖u(T₁)‖_{H^n(inner)} ≤ Cn ‖u‖_{L²([0,T₁] × outer)} + Cn ‖u(0)‖_{H^n(outer)}`.
3. (Interior join at `t₀ ∈ (0, 1)`) If `u₁` solves `op₁` on `[0, t₀] × cylinderSlab Rout` and
   `u₂` solves `op₂` on `[t₀, 1] × cylinderSlab Rout` with matching spatial trace on
   `cylinderSlab Rout` at `t₀`, then the unit-time estimate holds without an initial-slice norm:
   `‖u₂(1)‖_{H^n(inner)} ≤ Cn (‖u₁‖_{L²([0,t₀] × outer)} + ‖u₂‖_{L²([t₀,1] × outer)})`
   (and on any shorter joined interval `[0, T₁]` with `0 < t₀ < T₁ < 1`, the bound gains
   `+ Cn ‖u₁(0)‖_{H^n(outer)}`). -/
def Sec15ComparisonInteriorEstimateStatement : Prop :=
  ∀ (r n : ℕ) (_hn : 1 ≤ n) (Rin Rout a0 A1 B1 C1 : ℝ)
    (_hRin : 0 < Rin) (_hR : Rin < Rout) (_ha0 : 0 < a0)
    (_hA1 : 0 ≤ A1) (_hB1 : 0 ≤ B1) (_hC1 : 0 ≤ C1),
    ∃ Cn : ℝ, 0 < Cn ∧
      ∀ (frame : (x : Cylinder) → Fin 3 → TangentSpace CylinderModel x)
        (_hframe : ∀ (x : Cylinder) (i j : Fin 3),
          cylinderMetric.inner x (frame x i) (frame x j) = if i = j then 1 else 0),
        (∀ (op : DivergenceFormOperator r n (Set.Icc 0 1) (cylinderSlab Rout) a0 A1 B1 C1)
            (u : ℝ → CylinderTensor r),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ cylinderSlab Rout,
            ∀ v : Fin r → TangentSpace CylinderModel x,
              HasDerivAt (fun s : ℝ => (u s x) v)
                (divergenceFormOperator op frame t (u t) x v) t) →
          sobolevNormOn (cylinderSlab Rin) r n (u 1) ≤
            Cn * spacetimeL2NormOn (cylinderSlab Rout) r 1 u) ∧
        (∀ (T₁ : ℝ), 0 < T₁ → T₁ < 1 →
          ∀ (op : DivergenceFormOperator r n (Set.Icc 0 T₁) (cylinderSlab Rout) a0 A1 B1 C1)
            (u : ℝ → CylinderTensor r),
          (∀ t ∈ Set.Icc (0 : ℝ) T₁, ∀ x ∈ cylinderSlab Rout,
            ∀ v : Fin r → TangentSpace CylinderModel x,
              HasDerivAt (fun s : ℝ => (u s x) v)
                (divergenceFormOperator op frame t (u t) x v) t) →
          sobolevNormOn (cylinderSlab Rin) r n (u T₁) ≤
            Cn * spacetimeL2NormOn (cylinderSlab Rout) r T₁ u
            + Cn * sobolevNormOn (cylinderSlab Rout) r n (u 0)) ∧
        (∀ (t₀ : ℝ), 0 < t₀ → t₀ < 1 →
          ∀ (op₁ : DivergenceFormOperator r n (Set.Icc 0 t₀) (cylinderSlab Rout) a0 A1 B1 C1)
            (op₂ : DivergenceFormOperator r n (Set.Icc t₀ 1) (cylinderSlab Rout) a0 A1 B1 C1)
            (u₁ u₂ : ℝ → CylinderTensor r),
          (∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ x ∈ cylinderSlab Rout,
            ∀ v : Fin r → TangentSpace CylinderModel x,
              HasDerivAt (fun s : ℝ => (u₁ s x) v)
                (divergenceFormOperator op₁ frame t (u₁ t) x v) t) →
          (∀ t ∈ Set.Icc t₀ 1, ∀ x ∈ cylinderSlab Rout,
            ∀ v : Fin r → TangentSpace CylinderModel x,
              HasDerivAt (fun s : ℝ => (u₂ s x) v)
                (divergenceFormOperator op₂ frame t (u₂ t) x v) t) →
          (∀ x ∈ cylinderSlab Rout, u₂ t₀ x = u₁ t₀ x) →
          sobolevNormOn (cylinderSlab Rin) r n (u₂ 1) ≤
            Cn * (spacetimeL2NormOn (cylinderSlab Rout) r t₀ u₁
              + Real.sqrt (∫ t in Set.Ioc t₀ 1,
                  ∫ x in cylinderSlab Rout,
                    normSq0S (I := CylinderModel) cylinderMetric x r (u₂ t x)
                    ∂cylinderGaussianMeasure))) ∧
        (∀ (t₀ T₁ : ℝ), 0 < t₀ → t₀ < T₁ → T₁ < 1 →
          ∀ (op₁ : DivergenceFormOperator r n (Set.Icc 0 t₀) (cylinderSlab Rout) a0 A1 B1 C1)
            (op₂ : DivergenceFormOperator r n (Set.Icc t₀ T₁) (cylinderSlab Rout) a0 A1 B1 C1)
            (u₁ u₂ : ℝ → CylinderTensor r),
          (∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ x ∈ cylinderSlab Rout,
            ∀ v : Fin r → TangentSpace CylinderModel x,
              HasDerivAt (fun s : ℝ => (u₁ s x) v)
                (divergenceFormOperator op₁ frame t (u₁ t) x v) t) →
          (∀ t ∈ Set.Icc t₀ T₁, ∀ x ∈ cylinderSlab Rout,
            ∀ v : Fin r → TangentSpace CylinderModel x,
              HasDerivAt (fun s : ℝ => (u₂ s x) v)
                (divergenceFormOperator op₂ frame t (u₂ t) x v) t) →
          (∀ x ∈ cylinderSlab Rout, u₂ t₀ x = u₁ t₀ x) →
          sobolevNormOn (cylinderSlab Rin) r n (u₂ T₁) ≤
            Cn * (spacetimeL2NormOn (cylinderSlab Rout) r t₀ u₁
              + Real.sqrt (∫ t in Set.Ioc t₀ T₁,
                  ∫ x in cylinderSlab Rout,
                    normSq0S (I := CylinderModel) cylinderMetric x r (u₂ t x)
                    ∂cylinderGaussianMeasure))
            + Cn * sobolevNormOn (cylinderSlab Rout) r n (u₁ 0))

/-- Core of `prop:test` (`paper/generic-type-i.tex`, lines 16980--17000) for a fixed axial test
pair `T` on any compact cylindrical slab `cylinderSlab R` (`1 ≤ R`, containing the open central
subslab `{|x| < 1}`): `C > 0` depends only on `(T, R)`; for `Q_j, G_j → ḡ` in `C²` on
`cylinderSlab R` and `C♯_j → g_S = cylinderSphereTensor` in `L²(cylinderSlab R, dμ̄)`, there exists
`ε_j → 0` (chosen before `ℓ`) such that every decomposition
`G_j - Q_j = a_j C♯_j + b_j dx² + q_j P g_S + r_j` on `cylinderSlab R` satisfies the upper bound
with `l2NormTensorOn (cylinderSlab R)` (so every smooth tensor is genuinely integrable on the
compact slab and Bochner integrals cannot silently vanish), and whenever
`v_j / d_j → bLim dx² + ℓ P g_S` in `L²(cylinderSlab R, dμ̄)` with `ℓ ≠ 0`,
`c d_j ≤ sup_{|x|<1} |R(G_j) - R(Q_j)|` eventually. -/
def PropTestCore (T : ScalarTestPair) : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q G : ℕ → SmoothRiemannianMetric CylinderModel Cylinder)
        (Csharp : ℕ → CylinderTensor 2),
        (∀ k : ℕ, k ≤ 2 → ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop,
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (cylinderSlab R) k (Q j) cylinderMetric cylinderMetric ≤ η) →
        (∀ k : ℕ, k ≤ 2 → ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop,
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (cylinderSlab R) k (G j) cylinderMetric cylinderMetric ≤ η) →
        (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
          l2NormTensorOn (cylinderSlab R) (Csharp j - cylinderSphereTensor) ≤ η) →
        ∃ ε : ℕ → ℝ, (∀ j, 0 ≤ ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
          (∀ (a b q : ℕ → ℝ) (r : ℕ → CylinderTensor 2),
            (∀ j, DecomposesOn (cylinderSlab R) (fun y => T.profile y) (G j) (Q j) (Csharp j)
              cylinderDx2Tensor cylinderSphereTensor (a j) (b j) (q j) (r j)) →
            ∀ᶠ j in atTop, |a j| + |q j| ≤
              C * (twoTestMaximum T (Q j) (G j) +
                l2NormTensorOn (cylinderSlab R) (r j) + ε j * |b j|)) ∧
          (∀ (ℓ : ℝ), ℓ ≠ 0 → ∃ c : ℝ, 0 < c ∧
            ∀ (a : ℕ → ℝ) (d : ℕ → ℝ) (bLim : ℝ) (v : ℕ → CylinderTensor 2),
              (∀ j, 0 < d j) →
              (∀ j, DecomposesOn (cylinderSlab R) (fun y => T.profile y) (G j) (Q j) (Csharp j)
                cylinderDx2Tensor cylinderSphereTensor (a j) 0 0 (v j)) →
              (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
                l2NormTensorOn (cylinderSlab R)
                  ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) ≤ η) →
              ∀ᶠ j in atTop,
                c * d j ≤ centralScalarDifferenceSup (Q j) (G j))

/-- Proposition `prop:test` (`paper/generic-type-i.tex`, lines 16980--17000): canonical statement
for smooth axial test pairs (`IsAxialTest T`), on compact cylindrical slabs `cylinderSlab R`
(`1 ≤ R`), using the actual `cylinderDx2Tensor` and `cylinderSphereTensor` (`e₀ = g_S`). -/
def PropTestStatement : Prop :=
  ∀ T : ScalarTestPair, IsAxialTest T → PropTestCore T

/-- Lemma `lem:scalar-stopped-times` (`paper/generic-type-i.tex`, lines 17062--17087): fix the
marking, compact initial family `K`, bounded secant norm `B₀`, mark separation `Ay`, axial test
pair `T` matching the axis kind (`MatchesAxisKind L.kind T`), and a FIXED trim scale
`ctrim ∈ (0, 1/4]` and controlled even cutoff profile `eta` BEFORE choosing `(εgamma, gstar, C)`.
For all small `0 < γ ≤ gstar < 1`, all marked witness pairs, and all stopped witness comparisons
`D : StoppedChartData X L w w' gamma ctrim eta` (binding `D.chi = scaledAxialCutoff eta ctrim D.S`
and binding `D.comp` to the harmonic map heat flow and earlier comparison) satisfying
`CutoffEquations` on `[D.S, D.F]` and the `cor:fast-center-balls` slab inclusions, the bounds
`|a(s)| + γ e^{λ s} |Λ_b(h)| ≤ C M_s + ε_γ γ e^{λ s}` and
`|a(s)| + γ e^{λ s} |Λ_b(h)| ≤ C e^{-β s} + ε_γ γ e^{λ s}` hold on `[D.S, D.F]`. -/
def LemScalarStoppedTimesStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M))
    (T : ScalarTestPair) (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (B₀ Ay δ C_B Ccomm Cexp ccomm ctrim : ℝ) (eta : ℝ → ℝ),
    IsAxialTest T →
    MatchesAxisKind L.kind T →
    IsCompact K →
    (∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric) →
    0 ≤ B₀ → 0 ≤ Ay → 0 < δ → 0 < C_B → 0 < Ccomm → 0 < ccomm →
    0 < ctrim → ctrim ≤ 1 / 4 → ctrim ≤ (L.cstar : ℝ) → IsEvenCutoffProfile eta →
    ∃ (εgamma : ℝ → ℝ) (gstar C : ℝ),
      0 < gstar ∧ gstar < 1 ∧ 0 < C ∧ (∀ g : ℝ, 0 ≤ εgamma g) ∧
      Tendsto εgamma (𝓝 0) (𝓝 0) ∧
      ∀ (gamma : ℝ) (w w' : MarkedWitness X L),
        0 < gamma → gamma ≤ gstar →
        (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (⟨w'.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (∀ s : ℝ, 0 < s → tensorCNormSup L.background 0
          (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) ≤ B₀) →
        (¬ L.kind.isReflected →
          ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
            |y' - y| ≤ Ay * gamma ^ X.alpha) →
        (L.kind.isReflected →
          ∀ r : ReflectedAxisData M, L.reflected = some r →
            ∃ P : ReflectedPlaneClass X L w'.chart, P.planeClass = r.planeClass) →
        ∀ (D : StoppedChartData X L w w' gamma ctrim eta),
          (∃ Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2,
            CutoffEquations X.m D.chi D.chi_smooth D.Q D.G ctrim D.S D.F
              Bfull Blin C_B δ Ccomm Cexp ccomm) →
          (∀ s ∈ Set.Icc D.S D.F, ∀ p : Cylinder, |axial p| < 1 →
            letI : MetricSpace M := inducedMetricSpace (w.flow.base.metric (rescaledTime s))
            letI : MetricSpace M := inducedMetricSpace (w'.flow.base.metric (rescaledTime s))
            (riemannianEDistOf (w.flow.base.metric (rescaledTime s))
              (w.chart s p) (w.chart s (p.1, 0))).toReal ≤
              (L.Cstar : ℝ) * Real.exp (-(s / 2)) ∧
            (riemannianEDistOf (w'.flow.base.metric (rescaledTime s))
              (D.comp.toFun s p) (w'.chart s (p.1, 0))).toReal ≤
              (L.Cstar : ℝ) * Real.exp (-(s / 2))) →
          let lam : ℝ := axisLambda L.kind
          let Λbh : ℝ := w.functionals.shape
            (fastSecant (normalizedInitial w) (normalizedInitial w') gamma)
          ∀ s ∈ Set.Icc D.S D.F,
            (|D.aCoeff s| + gamma * Real.exp (lam * s) * |Λbh| ≤
              C * twoTestMaximum T (D.Q s) (D.G s) +
                εgamma gamma * gamma * Real.exp (lam * s)) ∧
            (|D.aCoeff s| + gamma * Real.exp (lam * s) * |Λbh| ≤
              C * Real.exp (-(X.beta * s)) +
                εgamma gamma * gamma * Real.exp (lam * s))

/-- Lemma `lem:stopped-chart-overlap` (`paper/generic-type-i.tex`, lines 17299--17313): fix the
marking, compact initial family `K`, secant bound `B₀`, mark bound `Ay`, axial test pair `T`
matching the axis kind (`MatchesAxisKind L.kind T`), and a FIXED trim scale `ctrim ∈ (0, 1/4]`
and controlled even cutoff profile `eta` BEFORE choosing `(gstar, C, C_B, Ccomm, Cexp, ccomm)`.
For all sufficiently small increments `0 < γ ≤ gstar < 1` and every stopped witness comparison
`D : StoppedChartData X L w w' gamma ctrim eta` (binding `D.chi = scaledAxialCutoff eta ctrim D.S`
and binding `D.comp` to the harmonic map heat flow and earlier Bamler--Kleiner comparison, with
`D.F = D.H` in the reflected case), `CutoffEquations` hold on `[D.S, D.F]` with uniform constants,
the scalar bounds \eqref{eq:stopped-intrinsic-scalar} hold on `{|x| ≤ ctrim * D.S^m}`, and on a
signed axis `|D.aCoeff D.F| ≤ C S δ` and `sup_{[S,F]} |ξ| → 0` uniformly as `γ → 0`. -/
def LemStoppedChartOverlapStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M))
    (T : ScalarTestPair) (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (B₀ Ay δ ctrim : ℝ) (eta : ℝ → ℝ),
    IsAxialTest T →
    MatchesAxisKind L.kind T →
    IsCompact K →
    (∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric) →
    0 ≤ B₀ → 0 ≤ Ay → 0 < δ →
    0 < ctrim → ctrim ≤ 1 / 4 → ctrim ≤ (L.cstar : ℝ) → IsEvenCutoffProfile eta →
    ∃ (gstar C C_B Ccomm Cexp ccomm : ℝ),
      0 < gstar ∧ gstar < 1 ∧ 0 < C ∧ 0 < C_B ∧ 0 < Ccomm ∧ 0 < ccomm ∧
      (∀ (gamma : ℝ) (w w' : MarkedWitness X L),
        0 < gamma → gamma ≤ gstar →
        (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (⟨w'.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (∀ s : ℝ, 0 < s → tensorCNormSup L.background 0
          (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) ≤ B₀) →
        (¬ L.kind.isReflected →
          ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
            |y' - y| ≤ Ay * gamma ^ X.alpha) →
        (L.kind.isReflected →
          ∀ r : ReflectedAxisData M, L.reflected = some r →
            ∃ P : ReflectedPlaneClass X L w'.chart, P.planeClass = r.planeClass) →
        ∀ (D : StoppedChartData X L w w' gamma ctrim eta),
          (L.kind.isReflected → D.F = D.H) →
          (∃ Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2,
            CutoffEquations X.m D.chi D.chi_smooth D.Q D.G ctrim D.S D.F
              Bfull Blin C_B δ Ccomm Cexp ccomm) ∧
          (∀ s ∈ Set.Icc D.S D.F, ∀ x : Cylinder, |axial x| ≤ ctrim * D.S ^ X.m →
            |scalarDifference (D.Q s) (D.G s) x| ≤ 2 * C * Real.exp (-(X.beta * s))) ∧
          (∀ (u : ℝ) (v : ℝ), u ∈ Set.Icc D.S D.F → v ∈ Set.Icc D.S D.F → u ≤ v →
            |stoppedMeasurement T (D.Q v) (D.G v) -
                Real.exp (-(v - u)) * stoppedMeasurement T (D.Q u) (D.G u)| ≤
              C * Real.exp (-(X.beta * v)) *
                (1 - Real.exp (-((1 - X.beta) * (v - u)))) / (1 - X.beta)) ∧
          (¬ L.kind.isReflected →
            |D.aCoeff D.F| ≤ C * D.S * δ)) ∧
      (¬ L.kind.isReflected →
        ∀ eps : ℝ, 0 < eps → ∃ g0 : ℝ, 0 < g0 ∧ g0 ≤ gstar ∧
          ∀ (gamma : ℝ) (w w' : MarkedWitness X L),
            0 < gamma → gamma ≤ g0 →
            (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
            (⟨w'.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
            (∀ s : ℝ, 0 < s → tensorCNormSup L.background 0
              (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) ≤ B₀) →
            (∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
              |y' - y| ≤ Ay * gamma ^ X.alpha) →
            ∀ (D : StoppedChartData X L w w' gamma ctrim eta),
              ∀ s ∈ Set.Icc D.S D.F, |D.xi s| ≤ eps)

/-- The modulus statement of `lem:uniform-fast-secants` (`paper/generic-type-i.tex`, lines
17545--17570): fix the geometric entries of a marking, the compact family `K` of normalized
initial metrics of lifespan one, a bound `B₀` on the uniform norm of `h = (b' - b)/γ`, and, on
a signed axis, a bound `A_y` on `|y' - y|/γ^{α}` with `α = X.alpha` (so `D/2 < α < 1`). There
are a modulus `ω(r)` with `ω(r) ↓ 0` (nonnegative and monotone), a threshold `r₀ > 0`, and
uniform constants `C_nec, C_b ≥ 0` such that for `0 < γ < 1`, `γ ≤ r ≤ r₀`, every pair of
marked witnesses with the same marking, both initial metrics in `K`, `‖h‖ ≤ B₀`, the signed
arc bound `|y' - y| ≤ A_y γ^α` and the reflected same-plane-class condition admits a comparison
`comp` through `H` (with `H = D log(1/γ)` on a signed axis and `H = Dref log(1/γ)` on a
reflected axis, and `S = a₀ log(1/γ)`), bound to both witness charts (`comp.chart0 = w.chart`,
`comp.chart1 = w'.chart`), an exact shifted projection root `b : ℝ` solving
`(χ_S [G_S - Q_S(b)], e₀) = 0` (`paper:13343`) with `|b| ≤ 1/4`, `|b| ≤ C_b γ e^S`, and
`|b - a(S)| ≤ C_b (γ e^S)^2` (`paper:14139`), a chart clock perturbation `κ` satisfying
`IsChartClockPerturbation` at shift `b`, and the homogeneous perturbation family `Xhom` solving
`IsCutoffHomogeneousSlope` for the comparison's form-small `CutoffEquations` on `[S, H]`
(with finite-energy `IsL2Tensor` bounds on `Xhom s` and on the residual tensors, ruling out
Bochner nonintegrability, and `‖Xhom s‖_ℋ ≤ ω(r)` on `[S, H]`), with the pinned reflected
coefficient `w.functionals.reflectedCoeff h`, such that `|θ| ≤ C_* e^{-βS}`, the seeded
remainder, the initial scalar remainder (with normalized `T.psiNormalized`), and the axial
expansion remainder on `[S, H]` are at most `ω(r)`, and `eq:necessary-two-flow-bound` holds
at `H`. -/
def LemUniformFastSecantsStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents) (L : Marking X (M := M))
    (T : ScalarTestPair) (B₀ Ay ctrim : ℝ) (eta : ℝ → ℝ)
    (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
    IsAxialTest T → MatchesAxisKind L.kind T →
    0 ≤ B₀ → 0 ≤ Ay → 0 < ctrim → ctrim ≤ 1 / 4 → ctrim ≤ (L.cstar : ℝ) →
    (heta : IsEvenCutoffProfile eta) → IsCompact K →
    (∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric) →
    ∃ (omega : ℝ → ℝ) (r₀ C_nec C_b : ℝ),
      0 < r₀ ∧ 0 ≤ C_nec ∧ 0 ≤ C_b ∧ (∀ r : ℝ, 0 ≤ omega r) ∧
      Monotone omega ∧ Tendsto omega (𝓝 0) (𝓝 0) ∧
      ∀ (gamma r : ℝ) (w w' : MarkedWitness X L),
        0 < gamma → gamma < 1 → gamma ≤ r → r ≤ r₀ →
        (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (⟨w'.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
        (∀ s : ℝ, 0 < s → tensorCNormSup L.background 0
          (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) ≤ B₀) →
        (¬ L.kind.isReflected →
          ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
            |y' - y| ≤ Ay * gamma ^ X.alpha) →
        (L.kind.isReflected → ∀ r₀' : ReflectedAxisData M, L.reflected = some r₀' →
          ∃ P : ReflectedPlaneClass X L w'.chart, P.planeClass = r₀'.planeClass) →
        let S : ℝ := X.a0 * Real.log (1 / gamma)
        let H : ℝ := (if L.kind.isReflected then X.Dref else X.D) * Real.log (1 / gamma)
        let χ : Cylinder → ℝ := scaledAxialCutoff eta ctrim S X.m
        let hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ :=
          scaledAxialCutoff_smooth heta ctrim S X.m
        ∃ (κ : ClockPerturbation T)
            (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
              (fun t : ℝ => w'.flow.base.metric t))
            (Xhom : ℝ → CylinderTensor 2)
            (b : ℝ),
          let Q : ℝ → SmoothRiemannianMetric CylinderModel Cylinder :=
            fun s => witnessChartPullbackAt w s
          let G : ℝ → SmoothRiemannianMetric CylinderModel Cylinder :=
            fun s => scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)
          let h := fastSecant (normalizedInitial w) (normalizedInitial w') gamma
          l2InnerTensor (cutoffDiffTensor χ hχ (shiftedChartPullback w S b) (G S))
            cylinderSphereTensor = 0 ∧
          |b| ≤ 1 / 4 ∧
          |b| ≤ C_b * (gamma * Real.exp S) ∧
          |b - timeTranslationCoeff χ hχ (Q S) (G S)| ≤
            C_b * (gamma * Real.exp S) ^ 2 ∧
          IsChartClockPerturbation w S b κ ∧
          |thetaFromClock T κ| ≤ (L.Cstar : ℝ) * Real.exp (-(X.beta * S)) ∧
          SeededCoefficientData χ hχ (Q S) (G S) ∧
          comp.S = S ∧
          comp.H = H ∧
          comp.chart0 = w.chart ∧ comp.chart1 = w'.chart ∧
          IsL2Tensor ((Real.exp (-(axisLambda L.kind * S)) / gamma) •
            cutoffShapeTensor χ hχ (Q S) (G S) -
            shapeLimitTensor L.kind (w.functionals.shape h)
              (w.functionals.reflectedCoeff h)) ∧
          (∃ (Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2)
              (C_B δ Ccomm Cexp ccomm : ℝ),
            0 < C_B ∧ 0 < δ ∧ 0 < Ccomm ∧ 0 < ccomm ∧
            (1 + H - S) * (C_B * S * δ) ≤ omega r ∧
            CutoffEquations X.m χ hχ Q G ctrim S H Bfull Blin C_B δ Ccomm Cexp ccomm ∧
            IsCutoffHomogeneousSlope χ hχ Q S H Bfull Blin Xhom) ∧
          Xhom S = 0 ∧
          (∀ s ∈ Set.Icc S H, IsL2Tensor (Xhom s) ∧ l2NormTensor (Xhom s) ≤ omega r) ∧
          seededRemainder S (axisLambda L.kind) (w.functionals.reflectedCoeff h)
            χ hχ w w' comp gamma ≤ omega r ∧
          initialScalarRemainder T κ S (axisLambda L.kind) w w' comp gamma ≤ omega r ∧
          (∀ s ∈ Set.Icc S H,
            IsL2Tensor ((Real.exp (-(axisLambda L.kind * s)) / gamma) •
              (cutoffShapeTensor χ hχ (Q s) (G s) -
                timeTranslationCoeff χ hχ (Q s) (G s) • Xhom s) -
              shapeLimitTensor L.kind (w.functionals.shape h)
                (w.functionals.reflectedCoeff h)) ∧
            axialExpansionRemainder s (axisLambda L.kind)
              (w.functionals.reflectedCoeff h) χ hχ Xhom w w' comp gamma ≤ omega r) ∧
          necessaryRemainder w w' gamma ≤
            C_nec * sliceScalarMeasurementMax T H w w' comp /
              (gamma * Real.exp (axisLambda L.kind * H)) + omega r

/-- Category deduction with the source fixed (`paper/generic-type-i.tex`, lines 17842--17862):
fix a label with `v = 𝔏.tensor ≠ 0` and lifespan bounds `0 < T_- ≤ T ≤ T_+ < ∞`, and the
exponents of `X` (with `λ = 1/2` on a signed axis and `λ = 0` under reflection, recorded by
`axisLambda`). Suppose that for each fixed source witness the sequence `IsSourceSequence` is
impossible. Then the metrics admitting witnesses of this label lie in a countable union of
closed sets, each meeting every affine line `t ↦ g + t v` in a set of length zero on the
interval where `g + t v` is positive definite; for a reflected label those intersections are
countable; in particular the projected set is meagre. -/
def Sec15FixedSourceCategoryStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents) (L : Marking X (M := M))
    (_hv : L.tensor ≠ 0)
    (_hseq : ∀ w : MarkedWitness X L,
      ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ), IsSourceSequence X L w w_i Li),
    ∃ (W : ℕ → Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
      (∀ n, IsClosed (W n)) ∧
      (markedMetricSet X L ⊆ ⋃ n, W n) ∧
      (∀ (n : ℕ) (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
        MeasureTheory.volume {t : ℝ | ∃ h : IsPosDefTensor02
            (g.toSymmTensor02Field + t • L.tensor),
          Met.addSmul g L.tensor t h ∈ W n} = 0) ∧
      (L.kind = CylinderType.reflected →
        ∀ (n : ℕ) (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
          {t : ℝ | ∃ h : IsPosDefTensor02
              (g.toSymmTensor02Field + t • L.tensor),
            Met.addSmul g L.tensor t h ∈ W n}.Countable) ∧
      IsMeagre (markedMetricSet X L)

/-- Proposition `prop:fixed-source-exclusion` (`paper/generic-type-i.tex`, lines 18022--18045):
for a marking `𝔏`, with `λ = 1/2` on a signed axis and `λ = 0` under reflection
(`axisLambda`), and with `β, D, α, a₀` as fixed in Section 14 (`X.beta`, `X.D`, `X.alpha`,
`X.a0`), there is no source sequence `IsSourceSequence`; equivalently, every marked witness
satisfies the exclusion hypothesis of the category deduction with the source fixed. -/
def PropFixedSourceExclusionStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents) (L : Marking X (M := M))
    (_hv : L.tensor ≠ 0) (w : MarkedWitness X L),
    ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ), IsSourceSequence X L w w_i Li

end Section15Vars
end GenericTypeI
