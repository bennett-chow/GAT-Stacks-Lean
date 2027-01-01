/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiSpectral
import RicciFlow.VolumeDichotomy.LoweredTopLine

/-! # Actual lower-plane and centered lower tensors in the Bianchi decomposition -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual metric-lowered rank-one tensor n♭⊗n♭. -/
def bianchiLineTensor (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) : Tensor0SField (I := I) (M := M) ∞ 2 :=
  tensor0SFieldProduct ∞ (partialEval0SField (metricTensorField g) n)
    (partialEval0SField (metricTensorField g) n)

omit [T2Space M] in
@[simp] theorem bianchiLineTensor_apply (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) (U V : TangentSpace I x) :
    bianchiLineTensor g n x ![U,V] = g.inner x (n x) U * g.inner x (n x) V := by
  rw [bianchiLineTensor, tensor0SField_product_apply]
  simp only [partialEval0SField_apply, tensor0S_curry_apply_cons]
  change metricTensorField g x ![n x,U] * metricTensorField g x ![n x,V] = _
  rw [metricTensorField_apply, metricTensorField_apply]
  rfl

/-- For orthonormal ν,n this is the lowered projector onto {ν,n}⊥. -/
def bianchiLowerPlaneTensor (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) : Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTensorField g - bianchiLineTensor g ν - bianchiLineTensor g n

omit [T2Space M] in
@[simp] theorem bianchiLowerPlaneTensor_apply (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M) (U V : TangentSpace I x) :
    bianchiLowerPlaneTensor g ν n x ![U,V] = g.inner x U V -
      g.inner x (ν x) U * g.inner x (ν x) V - g.inner x (n x) U * g.inner x (n x) V := by
  simp [bianchiLowerPlaneTensor, metricTensorField_apply]

/-- The actual zero-extended E minus its top part and lower mean part.
When b is the lower trace this is precisely the trace-free lower block C0. -/
def bianchiCenteredLowerTensor (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  signedPlaneTensor g ν - tensor0SFieldSmulByFun ∞ (w : M → ℝ) w.contMDiff
    (bianchiLineTensor g n) - tensor0SFieldSmulByFun ∞ (fun y => b y / 2)
      (b.contMDiff.div_const 2) (bianchiLowerPlaneTensor g ν n)

@[simp] theorem bianchiCenteredLowerTensor_apply (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (U V : TangentSpace I x) :
    bianchiCenteredLowerTensor g ν n w b x ![U,V] =
      signedPlaneTensor g ν x ![U,V] - w x * bianchiLineTensor g n x ![U,V] -
        (b x / 2) * bianchiLowerPlaneTensor g ν n x ![U,V] := by
  simp [bianchiCenteredLowerTensor, tensor0SField_smulByFun_apply]

/-- Reconstruction is an equality of actual smooth covariant tensors. -/
theorem signedPlaneTensor_bianchi_reconstruction (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) :
    signedPlaneTensor g ν = tensor0SFieldSmulByFun ∞ (w : M → ℝ) w.contMDiff
      (bianchiLineTensor g n) + tensor0SFieldSmulByFun ∞ (fun y => b y / 2)
      (b.contMDiff.div_const 2) (bianchiLowerPlaneTensor g ν n) +
      bianchiCenteredLowerTensor g ν n w b := by
  unfold bianchiCenteredLowerTensor
  abel

omit [T2Space M] in
theorem bianchiLineTensor_neg (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) :
    bianchiLineTensor g (-n) = bianchiLineTensor g n := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, bianchiLineTensor_apply, bianchiLineTensor_apply]
  change g.inner x (-(n x)) (v 0) * g.inner x (-(n x)) (v 1) = _
  simp

omit [T2Space M] in
omit [T2Space M] in
theorem bianchiLowerPlaneTensor_neg (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) :
    bianchiLowerPlaneTensor g ν (-n) = bianchiLowerPlaneTensor g ν n := by
  simp only [bianchiLowerPlaneTensor, bianchiLineTensor_neg]

theorem bianchiCenteredLowerTensor_neg (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) :
    bianchiCenteredLowerTensor g ν (-n) w b = bianchiCenteredLowerTensor g ν n w b := by
  simp only [bianchiCenteredLowerTensor, bianchiLineTensor_neg, bianchiLowerPlaneTensor_neg]

/-- The constructed lower block kills the radial slot exactly. This is the
geometric cancellation of the derivative of the Gaussian in the weak identity. -/
theorem bianchiCenteredLowerTensor_normal_first (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (hν : g.inner x (ν x) (ν x) = 1) (hnν : g.inner x (n x) (ν x) = 0)
    (V : TangentSpace I x) : bianchiCenteredLowerTensor g ν n w b x ![ν x,V] = 0 := by
  have hE : signedPlaneTensor g ν x ![ν x,V] = 0 :=
    normalComplementTwoTensor_normal_first g ν (horizontalEinsteinCurvatureTensor g ν) x hν V
  simp only [bianchiCenteredLowerTensor_apply, hE, bianchiLineTensor_apply,
    bianchiLowerPlaneTensor_apply, hν, hnν, one_mul, zero_mul, sub_self, mul_zero]

/-- The lower block also kills the top slot, from the true tensor eigenrelation. -/
theorem bianchiCenteredLowerTensor_top_last (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (hn : g.inner x (n x) (n x) = 1) (hnν : g.inner x (n x) (ν x) = 0)
    (he : ∀ U : TangentSpace I x, signedPlaneTensor g ν x ![U,n x] =
      w x * g.inner x U (n x)) (U : TangentSpace I x) :
    bianchiCenteredLowerTensor g ν n w b x ![U,n x] = 0 := by
  have hνn : g.inner x (ν x) (n x) = 0 := (g.symm x _ _).trans hnν
  rw [bianchiCenteredLowerTensor_apply, he U, bianchiLineTensor_apply,
    bianchiLowerPlaneTensor_apply, hn, hνn, mul_one, mul_zero, sub_zero,
    g.symm x (n x) U]
  ring

end RicciFlow.VolumeDichotomy
