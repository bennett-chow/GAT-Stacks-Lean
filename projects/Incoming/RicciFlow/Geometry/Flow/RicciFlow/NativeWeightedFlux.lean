/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDivergenceDifferential

/-! # Weighted divergence and the smooth density flux -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- For an arbitrary smooth positive density, differentiate the weighted
divergence in the normalized direction and cancel the density drift. -/
def nativeWeightedFluxContract (g : Met) : Prop :=
  ∀ (ρ : Sc) (hp : ∀ x, 0 < ρ x) (W : Vec),
    let X := smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ fun y => (hp y).ne') W
    let d := rowAdjointDivergence g ρ W
    ∀ U : Vec, (∀ x, U x = LeviCivita g X x (X x)) →
    ∃ R : Vec, (∀ x, R x = d x • W x - ρ x • U x) ∧
      ∀ x, divergenceG g R x = ρ x * (d x ^ 2 +
        mvfderiv II (divergenceG g X) x (X x) +
        hessFun g (fun y => Real.log (ρ y)) x (X x) (X x) - divergenceG g U x)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_action (g : Met) (ρ : Sc) (hp : ∀ x, 0 < ρ x)
    (X : Vec) (x : M) : tangentSectionAction X (ρ : M → ℝ) x =
      ρ x * g.inner x (X x) (gradFun g (fun y => Real.log (ρ y)) x) := by
  have hlog := Real.hasDerivAt_log (hp x).ne'
  have hρ : gradFun g ρ x = ρ x • gradFun g (fun y => Real.log (ρ y)) x := by
    rw [gradFun_comp g hlog.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x),
      hlog.deriv, smul_smul, mul_inv_cancel₀ (hp x).ne', one_smul]
  rw [tangentSectionAction_eq_inner_grad_g g ρ X x]
  change g.inner x (X x) (gradFun g ρ x) = _
  rw [hρ, map_smul, smul_eq_mul]

omit [SigmaCompactSpace M] in
private lemma drift_derivative (g : Met) (ρ : Sc) (hp : ∀ x, 0 < ρ x)
    (W X U : Vec) (he : smoothSmul ρ ρ.contMDiff X = W)
    (hu : ∀ x, U x = LeviCivita g X x (X x)) (x : M) :
    let d := rowAdjointDivergence g ρ W
    mvfderiv II d x (X x) = mvfderiv II (divergenceG g X) x (X x) +
      g.inner x (U x) (gradFun g (fun y => Real.log (ρ y)) x) +
      hessFun g (fun y => Real.log (ρ y)) x (X x) (X x) := by
  intro d
  let L : Sc := ⟨fun y => Real.log (ρ y),
    fun y => (Real.contDiffAt_log.mpr (hp y).ne').contMDiffAt.comp y (ρ.contMDiff y)⟩
  have hd : ContMDiff II 𝓘(ℝ) ∞ d :=
    (ρ.contMDiff.inv₀ fun y => (hp y).ne').mul (divergence_g_contMDiff g W)
  have hh : (fun y => g.inner y (X y) (gradG g L y)) = d - divergenceG g X := by
    funext y
    have h := divergence_g_smoothSmul g ρ ρ.contMDiff X y
    rw [he, density_action g ρ hp X, ← mul_add] at h
    change g.inner y (X y) (gradFun g (fun z => Real.log (ρ z)) y) =
      (ρ y)⁻¹ * divergenceG g W y - divergenceG g X y
    rw [h, inv_mul_cancel_left₀ (hp y).ne', add_sub_cancel_left]
  have hm := (LeviCivita_isMetricCompatible g).mvfderiv_inner (X x)
    (X.contMDiff.mdifferentiable (by simp) x)
    ((gradG g L).contMDiff.mdifferentiable (by simp) x)
  rw [hh, mvfderiv_sub (hd.mdifferentiable (by simp) x)
    ((divergence_g_contMDiff g X).mdifferentiable (by simp) x),
    sub_apply, g.symm x (X x)] at hm
  change mvfderiv II d x (X x) = mvfderiv II (divergenceG g X) x (X x) +
    g.inner x (U x) (gradG g L x) + hessFun g L x (X x) (X x)
  rw [hu, hessFun_eq_cov_grad g L.contMDiff, add_assoc]
  exact sub_eq_iff_eq_add'.mp hm

omit [SigmaCompactSpace M] in
/-- Differentiate the single normalized field. The drift in its weighted
divergence cancels the derivative of the density on the acceleration. -/
theorem native_weighted_flux (g : Met) : nativeWeightedFluxContract g := by
  intro ρ hp W X d U hu
  have he : smoothSmul ρ ρ.contMDiff X = W := by
    apply ContMDiffSection.ext
    intro y
    exact smul_inv_smul₀ (hp y).ne' (W y)
  have hd : ContMDiff II 𝓘(ℝ) ∞ d :=
    (ρ.contMDiff.inv₀ fun y => (hp y).ne').mul (divergence_g_contMDiff g W)
  let A := smoothSmul d hd W
  let B := smoothSmul ρ ρ.contMDiff U
  refine ⟨A - B, fun _ => rfl, ?_⟩
  intro x
  have hw : W x = ρ x • X x := congrArg (fun Z : Vec => Z x) he.symm
  have ht : tangentSectionAction W d x = ρ x * mvfderiv II d x (X x) := by
    change mvfderiv II d x (W x) = _
    rw [hw, map_smul, smul_eq_mul]
  have hv : divergenceG g W x = ρ x * d x :=
    (mul_inv_cancel_left₀ (hp x).ne' (divergenceG g W x)).symm
  have ha := divergence_g_add g (A - B) B x
  rw [sub_add_cancel] at ha
  have hd' : mvfderiv II d x (X x) = _ := drift_derivative g ρ hp W X U he hu x
  rw [eq_sub_of_add_eq ha.symm]
  unfold A B
  rw [divergence_g_smoothSmul, divergence_g_smoothSmul, density_action g ρ hp U, ht, hd', hv]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
