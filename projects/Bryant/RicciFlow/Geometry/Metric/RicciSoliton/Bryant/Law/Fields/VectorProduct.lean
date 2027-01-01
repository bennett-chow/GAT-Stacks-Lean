/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorGreen
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.CurvatureContractions

/-! # The connection Laplacian on a scalar multiple of a vector field -/

noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)]
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

omit [I.Boundaryless] [T2Space M] in
private theorem derivativePairing_smoothSmul (g : SmoothRiemannianMetric I M)
    (s : C^∞⟮I, M; ℝ⟯) (U W : Vec) (x : M) :
    vectorDerivativePairing g (smoothSmul s s.contMDiff U) W x =
      s x * vectorDerivativePairing g U W x +
      g.inner x (U x) ((LeviCivita g) W x (gradFun g s x)) := by
  let b := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x
  have he := tangent_eq_sum_orthonormal g x b ho (gradFun g s x)
  rw [he, map_sum, map_sum]
  simp only [inner_gradFun, b, smoothOrthoFrameBasis_apply,
    vectorDerivativePairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let v := smoothOrthoFrame g x i x
  have hcov : (LeviCivita g) (smoothSmul s s.contMDiff U) x v =
      s x • (LeviCivita g) U x v + mvfderiv I s x v • U x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v)
      ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz U.mdifferentiableAt
        ((s.contMDiff x).mdifferentiableAt (by simp)))
  have hm (a : ℝ) : (LeviCivita g) W x (a • v) = a • (LeviCivita g) W x v := map_smul _ _ _
  rw [hcov]
  change _ = _ + g.inner x (U x) ((LeviCivita g) W x (mvfderiv I s x v • v))
  rw [hm]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rfl

/-- Testing the connection Laplacian on a product gives the scalar principal
part, twice the first derivative of the frame, and the Laplacian of the frame. -/
theorem weightedVectorLaplacian_smoothSmul (g : SmoothRiemannianMetric I M)
    (p s : C^∞⟮I, M; ℝ⟯) (U : Vec) (x : M) :
    weightedVectorLaplacian g p (smoothSmul s s.contMDiff U) x =
      weightedLaplacian g p s x • U x + (2 : ℝ) • (LeviCivita g) U x (gradFun g s x) +
        s x • weightedVectorLaplacian g p U x := by
  let V := smoothSmul s s.contMDiff U
  have he (W : Vec) : g.inner x (weightedVectorLaplacian g p V x) (W x) =
      g.inner x (weightedLaplacian g p s x • U x +
        (2 : ℝ) • (LeviCivita g) U x (gradFun g s x) + s x • weightedVectorLaplacian g p U x)
        (W x) := by
    have hpr : vectorPairing g V W = s * vectorPairing g U W := by
      ext y
      change g.inner y (s y • U y) (W y) = _
      simp only [map_smul, smul_apply, smul_eq_mul]
      rfl
    have ht := weightedLaplacian_vectorPairing g p V W x
    rw [hpr, weightedLaplacian_mul, weightedLaplacian_vectorPairing, inner_gradFun_right] at ht
    have hd := (LeviCivita_isMetricCompatible g).mvfderiv_inner (gradFun g s x)
      U.mdifferentiableAt W.mdifferentiableAt
    change mfderiv I 𝓘(ℝ, ℝ) (vectorPairing g U W) x (gradFun g s x) = _ at hd
    rw [hd, show V = smoothSmul s s.contMDiff U from rfl, derivativePairing_smoothSmul] at ht
    change _ = g.inner x _ _ + g.inner x (s x • U x) _ + _ at ht
    simp only [map_smul, smul_apply, smul_eq_mul] at ht
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    change _ = weightedLaplacian g p s x * (vectorPairing g U W x) + _ + _
    linarith only [ht]
  let b := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x
  let v := weightedVectorLaplacian g p V x
  let w := weightedLaplacian g p s x • U x + (2 : ℝ) • (LeviCivita g) U x (gradFun g s x) +
    s x • weightedVectorLaplacian g p U x
  change v = w
  calc v = ∑ i, g.inner x v (b i) • b i := tangent_eq_sum_orthonormal g x b ho _
       _ = ∑ i, g.inner x w (b i) • b i := by
         apply Finset.sum_congr rfl
         intro i _
         apply congrArg (fun a : ℝ => a • b i)
         rw [show b i = smoothOrthoFrame g x i x from smoothOrthoFrameBasis_apply g x i]
         exact he ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
       _ = w := (tangent_eq_sum_orthonormal g x b ho _).symm

end BryantBlueprint
