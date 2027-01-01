/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CompactGreen
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField

/-! # Green's formula for the weighted vector Laplacian

Raising the covector `v ↦ g(∇ᵥV,U)` produces a flux with compact support
whenever the multiplier field `U` is compactly supported. Its weighted
divergence computes the distributional action of the vector Laplacian.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

/-- The smooth metric dual of a smooth covariant one-tensor. -/
def sharpOneForm (g : SmoothRiemannianMetric I M) (θ : Field 1) : Vec :=
  ⟨fun x => inverseMetricSharpFib g x (θ x),
    ContMDiff.clm_bundle_apply (b := id) (inverseMetricSharpField_contMDiff g) θ.contMDiff⟩

omit [I.Boundaryless] in
theorem sharpOneForm_inner (g : SmoothRiemannianMetric I M) (θ : Field 1)
    (x : M) (v : TangentSpace I x) :
    g.inner x (sharpOneForm g θ x) v = θ x (fun _ => v) := by
  change g.inner x (inverseMetricSharpFib g x (θ x)) v = _
  rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_apply]

/-- The Green flux obtained by pairing the multiplier with the covariant derivative. -/
def vectorGreenFlux (g : SmoothRiemannianMetric I M) (U V : Vec) : Vec :=
  sharpOneForm g (partialEval0SField
    (Tensor0SField.domDomCongr ∞ (Equiv.swap 0 1) (metricNabla0S g (metricDualOneForm g V))) U)

theorem vectorGreenFlux_inner (g : SmoothRiemannianMetric I M) (U V : Vec)
    (x : M) (v : TangentSpace I x) :
    g.inner x (vectorGreenFlux g U V x) v = g.inner x ((LeviCivita g) V x v) (U x) := by
  rw [vectorGreenFlux, sharpOneForm_inner, partialEval0SField_apply, tensor0S_curry_apply_cons,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  convert metricNabla_metricDualOneForm g V x v (U x) using 2
  funext i
  fin_cases i <;> simp [vec2]

theorem vectorGreenFlux_diagonal (g : SmoothRiemannianMetric I M) (U V Y : Vec) (x : M) :
    g.inner x ((LeviCivita g) (vectorGreenFlux g U V) x (Y x)) (Y x) =
      g.inner x (secondVectorDerivative g Y V x) (U x) +
      g.inner x ((LeviCivita g) V x (Y x)) ((LeviCivita g) U x (Y x)) := by
  let cov := LeviCivita g
  let X := vectorGreenFlux g U V
  let VY : Vec := ⟨covApply cov Y V, contMDiffOn_univ.mp
    (covApply_contMDiffOn (cov := cov) Y.contMDiff V.contMDiff)⟩
  have hp : (fun y => g.inner y (X y) (Y y)) = fun y => g.inner y (VY y) (U y) :=
    funext fun y => vectorGreenFlux_inner g U V y _
  have hl := (LeviCivita_isMetricCompatible g).mvfderiv_inner (Y x)
    X.mdifferentiableAt Y.mdifferentiableAt
  have hr := (LeviCivita_isMetricCompatible g).mvfderiv_inner (Y x)
    VY.mdifferentiableAt U.mdifferentiableAt
  rw [hp, hr, show g.inner x (X x) (cov Y x (Y x)) = _ from
    vectorGreenFlux_inner g U V x _] at hl
  unfold secondVectorDerivative
  rw [map_sub, sub_apply]
  change g.inner x (cov X x (Y x)) (Y x) = _
  change g.inner x (cov VY x (Y x)) (U x) + g.inner x (VY x) (cov U x (Y x)) =
    g.inner x (cov X x (Y x)) (Y x) + g.inner x (cov V x (cov Y x (Y x))) (U x) at hl
  change g.inner x (cov X x (Y x)) (Y x) = g.inner x (cov VY x (Y x)) (U x) -
    g.inner x (cov V x (cov Y x (Y x))) (U x) + g.inner x (VY x) (cov U x (Y x))
  linarith only [hl]

variable [NeZero (Module.finrank ℝ E)]

theorem vectorGreenFlux_divergence (g : SmoothRiemannianMetric I M) (U V : Vec) (x : M) :
    divergenceG g (vectorGreenFlux g U V) x =
      g.inner x (connLaplacianVector g V x) (U x) + vectorDerivativePairing g V U x := by
  classical
  let X := vectorGreenFlux g U V
  let e := smoothOrthoFrameBasis g x
  let Y (i : Fin (Module.finrank ℝ E)) : Vec :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
  have he (i j) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [e, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  have htr := linearMap_trace_eq_sum_inv_inner_apply g x e _
    (metricInverseInBasis_of_orthonormal g e he) ((LeviCivita g) X x).toLinearMap
  have hdiv : divergenceG g X x = LinearMap.trace ℝ _ ((LeviCivita g) X x).toLinearMap :=
    divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X
      BoundarylessManifold.isInteriorPoint
  rw [hdiv, htr]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, connLaplacianVector, localConnLapVector, vectorDerivativePairing,
    map_sum, sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show e i = Y i x from smoothOrthoFrameBasis_apply g x i]
  exact vectorGreenFlux_diagonal g U V (Y i) x

variable [SigmaCompactSpace M]

/-- Compact-test integration by parts for the actual weighted vector Laplacian. -/
theorem integral_weightedVectorLaplacian_add_pairing (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) (U V : Vec) (hU : HasCompactSupport U) :
    ∫ x, Real.exp (-p x) * (g.inner x (weightedVectorLaplacian g p V x) (U x) +
      vectorDerivativePairing g V U x) ∂(riemannianVolumeMeasure I M g) = 0 := by
  let e := fun x => Real.exp (-p x)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := Real.contDiff_exp.contMDiff.comp p.contMDiff.neg
  let X := vectorGreenFlux g U V
  let Y := smoothSmul (I := I) e he X
  have hY : HasCompactSupport Y := by
    apply HasCompactSupport.of_support_subset_isCompact hU
    intro x hx
    by_contra hn
    have hUz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hn
    have hz : X x = 0 := by
      by_contra hne
      have hpos := g.pos x (X x) hne
      rw [show g.inner x (X x) (X x) = _ from vectorGreenFlux_inner g U V x _,
        hUz, map_zero] at hpos
      exact lt_irrefl _ hpos
    exact hx (by change e x • X x = 0; simp [hz])
  rw [← integral_divergence_eq_zero_of_hasCompactSupport g Y hY]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hde : tangentSectionAction X e x = -e x * tangentSectionAction X p x := by
    exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (X x))
      (mfderiv_exp_neg_toLinearMap ((p.contMDiff x).mdifferentiableAt (by simp)))
  rw [show Y = smoothSmul (I := I) e he X from rfl, divergence_g_smoothSmul,
    hde, tangentSectionAction_eq_inner_grad_g g p, vectorGreenFlux_inner,
    vectorGreenFlux_divergence]
  simp only [weightedVectorLaplacian, map_sub, sub_apply]
  dsimp only [e]
  change _ = Real.exp (-p x) * (_ + _) + -Real.exp (-p x) *
    g.inner x ((LeviCivita g) V x (gradFun g p x)) (U x)
  ring

end BryantBlueprint
