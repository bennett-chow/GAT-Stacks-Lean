/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Geometry
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities

/-! # The Gaussian formal adjoint on compactly supported smooth tests

Source: `VolumeDichotomy02.tex`, definition of `Q` and `eq:partition`.
All integrals use the actual Riemannian volume of the boundaryless manifold.
The compact-support identities below require no global compactness assumption.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The manuscript operator `(1-S)-Δ_f`, with the pinned weighted Laplacian. -/
def calibrationOperator (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯) : M → ℝ :=
  fun x => (1 - metricScalarAt g x) * u x - weightedLaplacian g f u x

omit [SigmaCompactSpace M] in
/-- The sign and normalization agree with the intrinsic operator
`-Δ + ⟨∇f,∇·⟩ + (1-S)` in the manuscript. -/
theorem calibrationOperator_eq_intrinsic (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (x : M) :
    calibrationOperator g f u x =
      -laplacian (LeviCivita g) g (u : M → ℝ) x +
        g.inner x (gradientFun g f x) (gradientFun g u x) +
          (1 - metricScalarAt g x) * u x := by
  dsimp only [calibrationOperator, weightedLaplacian]
  have hlap : laplacian (LeviCivita g) g (u : M → ℝ) x = ΔG g u x :=
    laplacian_levi_eq g u.contMDiff x
  rw [hlap, Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun]
  change (1 - metricScalarAt g x) * u x -
    (ΔG g u x - g.inner x (gradFun g f x) (gradFun g u x)) = _
  ring

/-- The formal adjoint against unweighted Riemannian volume. -/
def calibrationAdjoint (g : SmoothRiemannianMetric I M) (f w : C^∞⟮I, M; ℝ⟯) : M → ℝ :=
  fun x => (1 - metricScalarAt g x) * w x - ΔG g w x - w x * ΔG g f x -
    g.inner x (gradFun g f x) (gradFun g w x)

omit [T2Space M] [SigmaCompactSpace M] in
private theorem grad_pair_smooth (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) : ContMDiff I 𝓘(ℝ) ∞
      (fun x => g.inner x (gradFun g f x) (gradFun g u x)) := by
  have h := tangentSectionAction_contMDiff (gradG g f) u.contMDiff
  convert h using 1
  ext x
  rw [tangentSectionAction_eq_inner_grad_g g u (gradG g f) x]
  rfl

omit [SigmaCompactSpace M] in
private theorem grad_pair_compact (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (hu : HasCompactSupport (u : M → ℝ)) :
    HasCompactSupport (fun x => g.inner x (gradFun g f x) (gradFun g u x)) := by
  have h := hasCompactSupport_tangentSectionAction
    (hasCompactSupport_grad_g g u hu) (f : M → ℝ)
  convert h using 1
  ext x
  rw [tangentSectionAction_eq_inner_grad_g g f (gradG g u) x]
  change g.inner x (gradFun g f x) (gradFun g u x) =
    g.inner x (gradFun g u x) (gradFun g f x)
  exact g.symm x _ _

/-- The Gaussian is a genuine smooth scalar field on the manifold. -/
def gaussianSmoothWeight (f : C^∞⟮I, M; ℝ⟯) (T : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨gaussianWeight (f : M → ℝ) T,
    Real.contDiff_exp.contMDiff.comp (f.contMDiff.neg.div_const T)⟩

omit [SigmaCompactSpace M] in
private theorem laplacian_smul (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (a : ℝ) (x : M) :
    ΔG g (a • f) x = a * ΔG g f x := by
  have hgrad := (gradientFun_contMDiffAt g (f.contMDiff x)).mdifferentiableAt (by simp)
  calc
    ΔG g (a • f) x = laplacian (LeviCivita g) g (a • f : M → ℝ) x :=
      (laplacian_levi_eq g (a • f).contMDiff x).symm
    _ = a * laplacian (LeviCivita g) g (f : M → ℝ) x :=
      laplacian_const_smul (LeviCivita g) g a
        (f.contMDiff.mdifferentiable (by simp)) hgrad
    _ = a * ΔG g f x := congrArg (a * ·) (laplacian_levi_eq g f.contMDiff x)

/-- Computation of the formal adjoint on the Gaussian from the actual shrinker
trace and Hamilton identities. This fixes the sign of every drift term. -/
theorem calibrationAdjoint_gaussianSmoothWeight
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (T : ℝ) (x : M) :
    calibrationAdjoint g f (gaussianSmoothWeight f T) x =
      gaussianTranspose (f : M → ℝ) (metricScalarAt g) T x := by
  let q : C^∞⟮I, M; ℝ⟯ := T⁻¹ • f
  have hweight : gaussianSmoothWeight f T =
      (⟨fun y => Real.exp (-(q y)),
        Real.contDiff_exp.contMDiff.comp q.contMDiff.neg⟩ : C^∞⟮I, M; ℝ⟯) := by
    ext y
    change Real.exp (-f y / T) = Real.exp (-(T⁻¹ * f y))
    congr 1
    ring
  have hgradq : gradFun g q x = T⁻¹ • gradFun g f x :=
    Operator.gradFun_const_smul g T⁻¹ (f.contMDiff.mdifferentiableAt (by simp))
  have hgradw : gradFun g (gaussianSmoothWeight f T) x =
      (-gaussianWeight (f : M → ℝ) T x * T⁻¹) • gradFun g f x := by
    rw [hweight]
    change gradFun g (fun y => Real.exp (-(q y))) x = _
    rw [gradFun_exp_neg g (q.contMDiff.mdifferentiableAt (by simp)), hgradq]
    rw [smul_smul]
    congr 1
    unfold gaussianWeight
    change -Real.exp (-(T⁻¹ * f x)) * T⁻¹ = -Real.exp (-f x / T) * T⁻¹
    congr 3
    ring
  have hlap := expNegLap g q.contMDiff x
  have htrace := gradientRicciSoliton_trace hn.2.1 x
  rw [hdim] at htrace
  have hham := hn.2.2 x
  have hlapw : ΔG g (gaussianSmoothWeight f T) x =
      gaussianWeight (f : M → ℝ) T x *
        (-T⁻¹ * ΔG g f x + T⁻¹ ^ 2 *
          g.inner x (gradFun g f x) (gradFun g f x)) := by
    rw [hweight]
    rw [hlap]
    change Real.exp (-(q x)) *
      (-ΔG g q x + g.inner x (gradFun g q x) (gradFun g q x)) = _
    rw [hgradq, laplacian_smul g f T⁻¹ x]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change Real.exp (-(T⁻¹ * f x)) * _ = _
    have he : Real.exp (-(T⁻¹ * f x)) = gaussianWeight (f : M → ℝ) T x := by
      unfold gaussianWeight
      congr 1
      ring
    rw [he]
    ring
  dsimp only [calibrationAdjoint]
  rw [hlapw, hgradw]
  change (1 - metricScalarAt g x) * gaussianWeight (f : M → ℝ) T x -
    gaussianWeight (f : M → ℝ) T x * _ -
    gaussianWeight (f : M → ℝ) T x * ΔG g f x - _ = _
  simp only [map_smul, smul_eq_mul]
  change metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = f x at hham
  have ht : ΔG g f x = 2 - metricScalarAt g x := by
    change metricScalarAt g x + ΔG g f x = (4 : ℝ) * 1 / 2 at htrace
    rw [show (4 : ℝ) * 1 / 2 = 2 by norm_num] at htrace
    linarith
  have hh : g.inner x (gradFun g f x) (gradFun g f x) = f x - metricScalarAt g x := by
    linarith
  rw [ht, hh]
  unfold gaussianTranspose
  ring

/-- Smooth compactly supported functions satisfy the genuine drift-operator
adjoint identity. The proof uses a compactly supported vector-field flux. -/
theorem integral_calibrationOperator_mul_eq
    (g : SmoothRiemannianMetric I M) (f u w : C^∞⟮I, M; ℝ⟯)
    (hu : HasCompactSupport (u : M → ℝ)) :
    (∫ x, calibrationOperator g f u x * w x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, u x * calibrationAdjoint g f w x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let gu : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g u
  let gw : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g w
  let gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g f
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := smoothSmul (u : M → ℝ) u.contMDiff gw
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := smoothSmul (fun x => -w x) w.contMDiff.neg gu
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothSmul (fun x => u x * w x) (u.contMDiff.mul w.contMDiff) gf
  have hgu : HasCompactSupport gu := hasCompactSupport_grad_g g u hu
  have hX : HasCompactSupport X := by
    change HasCompactSupport ((u : M → ℝ) •
      (gw : (x : M) → TangentSpace I x))
    exact hu.smul_right
  have hY : HasCompactSupport Y := by
    change HasCompactSupport ((fun x => -w x) •
      (gu : (x : M) → TangentSpace I x))
    exact hgu.smul_left
  have hZ : HasCompactSupport Z := by
    change HasCompactSupport ((fun x => u x * w x) •
      (gf : (x : M) → TangentSpace I x))
    exact (hu.mul_right).smul_right
  have hXYZ : HasCompactSupport (X + Y + Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
    change HasCompactSupport
      ((X : (x : M) → TangentSpace I x) +
        (Y : (x : M) → TangentSpace I x) + (Z : (x : M) → TangentSpace I x))
    exact (hX.add hY).add hZ
  have hflux := integral_divergence_eq_zero_of_hasCompactSupport g (X + Y + Z) hXYZ
  have hact (v z : C^∞⟮I, M; ℝ⟯) (x : M) :
      tangentSectionAction (gradG g v) (z : M → ℝ) x =
        g.inner x (gradFun g v x) (gradFun g z x) := by
    rw [tangentSectionAction_eq_inner_grad_g g z (gradG g v) x]
    rfl
  have hneg (x : M) : tangentSectionAction gu (fun y => -w y) x =
      -tangentSectionAction gu (w : M → ℝ) x := by
    have hh : mfderiv I 𝓘(ℝ, ℝ) (-(w : M → ℝ)) x =
        -mfderiv I 𝓘(ℝ, ℝ) (w : M → ℝ) x :=
      (w.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
    change (mfderiv I 𝓘(ℝ, ℝ) (-(w : M → ℝ)) x) (gu x) = _
    rw [hh]
    rfl
  have hdiv (x : M) : divergenceG g (X + Y + Z) x =
      calibrationOperator g f u x * w x - u x * calibrationAdjoint g f w x := by
    rw [divergence_g_add g (X + Y) Z x, divergence_g_add g X Y x]
    dsimp only [X, Y, Z]
    have hprod := tangentSectionAction_mul gf (f := (u : M → ℝ))
      (h := (w : M → ℝ)) u.contMDiff w.contMDiff x
    change tangentSectionAction gf (fun x => u x * w x) x = _ at hprod
    rw [divergence_g_smoothSmul g _ u.contMDiff gw x,
      divergence_g_smoothSmul g _ w.contMDiff.neg gu x,
      divergence_g_smoothSmul g (fun x => u x * w x)
        (u.contMDiff.mul w.contMDiff) gf x,
      hprod, hneg]
    change u x * ΔG g w x + tangentSectionAction gw (u : M → ℝ) x +
      (-w x * ΔG g u x - tangentSectionAction gu (w : M → ℝ) x) +
      (u x * w x * ΔG g f x +
        (tangentSectionAction gf (u : M → ℝ) x * w x +
          u x * tangentSectionAction gf (w : M → ℝ) x)) = _
    dsimp only [gu, gw, gf]
    rw [hact, hact, hact, hact]
    rw [g.symm x (gradFun g w x) (gradFun g u x)]
    dsimp [calibrationOperator, calibrationAdjoint, weightedLaplacian]
    ring
  have hQu : ContMDiff I 𝓘(ℝ) ∞ (calibrationOperator g f u) :=
    ((contMDiff_const.sub (metricScalar_smooth g)).mul u.contMDiff).sub
      (weightedLaplacian_contMDiff g f u)
  have hQcs : HasCompactSupport (calibrationOperator g f u) := by
    have hlu : HasCompactSupport (ΔG g u) :=
      hasCompactSupport_divergence_g g hgu
    exact (hu.mul_left).sub (hlu.sub (grad_pair_compact g f u hu))
  have hAdj : ContMDiff I 𝓘(ℝ) ∞ (calibrationAdjoint g f w) := by
    exact ((((contMDiff_const.sub (metricScalar_smooth g)).mul w.contMDiff).sub
      (Δ_g_contMDiff g w)).sub (w.contMDiff.mul (Δ_g_contMDiff g f))).sub
        (grad_pair_smooth g f w)
  have hli := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (hQu.continuous.mul w.contMDiff.continuous) hQcs.mul_right
  have hri := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (u.contMDiff.continuous.mul hAdj.continuous) hu.mul_right
  have hz : (∫ x, calibrationOperator g f u x * w x - u x * calibrationAdjoint g f w x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hdiv)]
    exact hflux
  rw [integral_sub (f := fun x => calibrationOperator g f u x * w x)
    (g := fun x => u x * calibrationAdjoint g f w x) hli hri] at hz
  exact sub_eq_zero.mp hz

/-- Exact geometric Gaussian transpose identity for every smooth compactly
supported test. Both sides use the pinned geometric operator and volume; the
right side is the existing explicit transpose used in the partition argument. -/
theorem integral_calibrationOperator_gaussianWeight
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (u : C^∞⟮I, M; ℝ⟯) (hu : HasCompactSupport (u : M → ℝ)) (T : ℝ) :
    (∫ x, calibrationOperator g f u x * gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      transposePairing (riemannianVolumeMeasure (I := I) (M := M) g)
        (f : M → ℝ) (metricScalarAt g) (u : M → ℝ) T := by
  have hi := integral_calibrationOperator_mul_eq g f u (gaussianSmoothWeight f T) hu
  apply hi.trans
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    exact congrArg (u x * ·) (calibrationAdjoint_gaussianSmoothWeight hn hdim T x))

end RicciFlow.VolumeDichotomy
