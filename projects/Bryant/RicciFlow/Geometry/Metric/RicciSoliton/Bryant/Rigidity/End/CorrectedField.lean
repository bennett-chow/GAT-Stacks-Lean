/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.HarmonicDivergence
import DifferentialGeometry.Geometry.Metric.LieDerivative.Basic

/-! # The correction modulo Ricci for Law's asymptotic rotations

The constant supplied by the weighted kernel estimate gives one corrected vector
field for each of the six input fields. This section verifies the Lie-strain and
vector equations for the correction in the bundle and metric of the source soliton.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- Covariant derivative in a smooth vector direction as a smooth section. -/
def smoothNablaAlong (g : SmoothRiemannianMetric I M) (Y U : Vec) : Vec :=
  ⟨covApply (LeviCivita g) Y U,
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := LeviCivita g) Y.contMDiff U.contMDiff)⟩

omit [I.Boundaryless] [T2Space M] in
private theorem cov_add_const_smul (g : SmoothRiemannianMetric I M)
    (U V : Vec) (a : ℝ) (x : M) :
    (LeviCivita g) (U + a • V : Vec) x = (LeviCivita g) U x + a • (LeviCivita g) V x := by
  let cov := LeviCivita g
  change cov ((U : ∀ x, TangentSpace I x) + a • (V : ∀ x, TangentSpace I x)) x = _
  have h := cov.isCovariantDerivativeOnUniv.add U.mdifferentiableAt
    (σ' := a • (V : ∀ x, TangentSpace I x)) ((a • V : Vec).mdifferentiableAt (x := x))
  rw [h, cov.isCovariantDerivativeOnUniv.smul_const a V.mdifferentiableAt]

/-- Both terms of the second covariant derivative are linear in the differentiated
field for a constant coefficient, including the derivative of the frame. -/
theorem secondVectorDerivative_add_smul (g : SmoothRiemannianMetric I M)
    (U V Y : Vec) (a : ℝ) (x : M) :
    secondVectorDerivative g Y (U + a • V : Vec) x =
      secondVectorDerivative g Y U x + a • secondVectorDerivative g Y V x := by
  let N := smoothNablaAlong g Y
  have hd : N (U + a • V) = N U + a • N V := by
    ext y
    change (LeviCivita g) (U + a • V : Vec) y (Y y) =
      (LeviCivita g) U y (Y y) + a • (LeviCivita g) V y (Y y)
    rw [cov_add_const_smul]
    rfl
  change (LeviCivita g) (N (U + a • V)) x (Y x) -
    (LeviCivita g) (U + a • V : Vec) x ((LeviCivita g) Y x (Y x)) = _
  rw [hd, cov_add_const_smul, cov_add_const_smul]
  simp only [secondVectorDerivative, add_apply, smul_apply, smul_sub]
  have hN (Z : Vec) : ⇑(N Z) = covApply (LeviCivita g) Y Z := rfl
  rw [hN, hN]
  abel

/-- The drift rough Laplacian is real linear on smooth vector fields. -/
theorem weightedVectorLaplacian_add_smul [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) (U V : Vec) (a : ℝ) (x : M) :
    weightedVectorLaplacian g p (U + a • V : Vec) x =
      weightedVectorLaplacian g p U x + a • weightedVectorLaplacian g p V x := by
  let Y (i : Fin (Module.finrank ℝ E)) : Vec :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
  have hL (B : Vec) : connLaplacianVector g B x =
      ∑ i, secondVectorDerivative g (Y i) B x := rfl
  simp only [weightedVectorLaplacian, hL, secondVectorDerivative_add_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, cov_add_const_smul, add_apply, smul_apply, smul_sub]
  abel

/-- Law's corrected rotation uses the outward gradient and the scalar coefficient
furnished by decay modulo Ricci. -/
def correctedRotation (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (U : Vec) (a : ℝ) : Vec := U + (-a / 2) • smoothGradientField g f

theorem correctedRotation_strain (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) (U : Vec) (a : ℝ)
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric g (correctedRotation g f U a) x v w =
      lieDerivMetric g U x v w - a * ricciTensor g x v w := by
  have hg : lieDerivMetric g (smoothGradientField g f) x v w =
      2 * ricciTensor g x v w := by
    rw [cartan_formula_for_lie_deriv_metric, g.symm x v]
    change g.inner x ((LeviCivita g) (gradFun g f) x v) w +
      g.inner x ((LeviCivita g) (gradFun g f) x w) v = _
    rw [← hessFun_eq_cov_grad g f.contMDiff, ← hessFun_eq_cov_grad g f.contMDiff,
      hessian_outward_potential g f hsol, hessian_outward_potential g f hsol,
      ricciTensor_symm g x w v]
    ring
  rw [correctedRotation, lieDerivMetric_add_vectorField, lieDerivMetric_smul_vectorField, hg]
  ring

/-- The Ricci correction preserves the elliptic equation of the input vector field. -/
theorem correctedRotation_drift [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hsol : gradientRicciSoliton g (-f) 0) {c : ℝ}
    (hf : ∀ y, weightedLaplacian g (-f) f y = c) (U : Vec)
    (hU : ∀ x, weightedVectorLaplacian g (-f) U x = 0) (a : ℝ) (x : M) :
    weightedVectorLaplacian g (-f) (correctedRotation g f U a) x = 0 := by
  rw [correctedRotation, weightedVectorLaplacian_add_smul, hU,
    show weightedVectorLaplacian g (-f) (smoothGradientField g f) x = 0 from
      weightedVectorLaplacian_gradient_eq_zero g (-f) f hsol hf x]
  simp

/-- The corrected strain as an actual smooth covariant two-tensor field. -/
def correctedStrain (g : SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2) (a : ℝ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  h - a • metricRicci g

/-- The tensor in Law's weighted integral realizes the Lie derivative of the corrected
vector field, in all slots on the original manifold. -/
theorem correctedStrain_realizes (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) (U : Vec) (a : ℝ)
    (h : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hh : ∀ x v w, h x (vec2 (I := I) v w) = lieDerivMetric g U x v w)
    (x : M) (v w : TangentSpace I x) :
    correctedStrain g h a x (vec2 (I := I) v w) =
      lieDerivMetric g (correctedRotation g f U a) x v w := by
  change h x (vec2 (I := I) v w) - a * (metricRicci g x (vec2 (I := I) v w)) = _
  rw [hh, metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, correctedRotation_strain g f hsol]

end BryantBlueprint
