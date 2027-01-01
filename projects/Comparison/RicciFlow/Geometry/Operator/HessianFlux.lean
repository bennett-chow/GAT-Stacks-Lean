/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Geometry.Operator.CutoffEnergy
import RicciFlow.Geometry.Operator.TwoFieldCalibration

/-!
# Actual rank-one Hessian fluxes

The derivative of dφ(B) has its actual Levi-Civita Hessian and connection
terms. Its rank-one flux has an exact weighted divergence formula and a
metric energy bound. These identities support integration of the summed
Hermitian contraction without separate integrability of its summands.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- Differentiating an actual directional derivative splits into Hessian and connection terms. -/
theorem mvfderiv_directionalDerivative_eq_hessian_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => mvfderiv I φ y (B y)) x v =
      hessFun g φ x v (B x) + mvfderiv I φ x ((LeviCivita g).toFun B x v) := by
  have hφ := cotangentCov_mvfderiv_smooth φ.contMDiff
  have hh := cotangentCov_dualPairing (LeviCivita g)
    (hφ.contMDiffAt.mdifferentiableAt (by simp)) B.mdifferentiableAt v
  rw [hessFun_eq_abstract g φ.contMDiff]
  exact hh
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual weighted divergence of a rank-one Hessian flux has a first-order correction. -/
theorem weightedDivergence_rankOneHessianFlux
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    weightedDivergence g m
      ((fun y => w y * mvfderiv I φ y (B y)) •
        (B : (y : M) → TangentSpace I y)) x =
      w x * hessFun g φ x (B x) (B x) +
        mvfderiv I φ x
          ((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
            w x • ((LeviCivita g).toFun B x (B x))) := by
  have hw := w.contMDiff.mdifferentiable (by simp) x
  have hd := (contMDiff_directionalDerivative φ.contMDiff B).mdifferentiable (by simp) x
  have hp := weightedDivergence_smul g m (hw.mul hd) B.mdifferentiableAt
  change weightedDivergence g m
    ((fun y => w y * mvfderiv I φ y (B y)) •
      (B : (y : M) → TangentSpace I y)) x = _ at hp
  rw [hp]
  have hprod := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (B x))
    (_root_.mvfderiv_mul hw hd)
  simp only [add_apply, smul_apply, smul_eq_mul] at hprod
  rw [hprod, mvfderiv_directionalDerivative_eq_hessian_add g φ B x (B x)]
  simp only [Pi.mul_apply, map_add, map_smul, smul_eq_mul]
  ring
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Bounded coefficients and directions give an L2 energy bound for the actual rank-one flux. -/
theorem metric_energy_rankOneHessianFlux_le
    (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (x : M) (B : TangentSpace I x) {w W C : ℝ}
    (hw : |w| ≤ W) (hB : g.inner x B B ≤ C ^ 2) :
    g.inner x ((w * mvfderiv I φ x B) • B) ((w * mvfderiv I φ x B) • B) ≤
      W ^ 2 * C ^ 4 * g.inner x (gradientFun g φ x) (gradientFun g φ x) := by
  rw [g.metric_inner_smul_self, mul_pow]
  have hwsq : w ^ 2 ≤ W ^ 2 := by nlinarith [sq_abs w, abs_nonneg w]
  have hd := directionalDerivative_sq_le_energy g φ x B hB
  calc
    w ^ 2 * (mvfderiv I φ x B) ^ 2 * g.inner x B B ≤
        w ^ 2 * (mvfderiv I φ x B) ^ 2 * C ^ 2 :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg (sq_nonneg w) (sq_nonneg _))
    _ ≤ W ^ 2 * (mvfderiv I φ x B) ^ 2 * C ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwsq (sq_nonneg _)) (sq_nonneg C)
    _ ≤ W ^ 2 * (C ^ 2 *
        g.inner x (gradientFun g φ x) (gradientFun g φ x)) * C ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (sq_nonneg W)) (sq_nonneg C)
    _ = _ := by ring
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The smooth rank-one flux obtained by applying w B tensor B to dφ. -/
def rankOneHessianFlux (w φ : C^∞⟮I, M; ℝ⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  multiplySmoothVectorField
    ⟨fun x => w x * mvfderiv I φ x (B x),
      w.contMDiff.mul (contMDiff_directionalDerivative φ.contMDiff B)⟩ B

/-- The bundled flux has its prescribed pointwise value. -/
theorem rankOneHessianFlux_apply (w φ : C^∞⟮I, M; ℝ⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    rankOneHessianFlux w φ B x = (w x * mvfderiv I φ x (B x)) • B x := rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
open DifferentialGeometry.Geometry.Connection
/-- The paired flux contains the summed Hessian and its actual first-order correction. -/
theorem weightedDivergence_pairedHessianFlux
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    weightedDivergence g m
      ((1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)) x =
      w x / 2 * (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) +
        mvfderiv I φ x ((1 / 2 : ℝ) •
          (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
            w x • ((LeviCivita g).toFun B x (B x))) +
           ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
            w x • ((LeviCivita g).toFun K x (K x))))) := by
  have hs := weightedDivergence_smooth_smul g m (1 / 2 : ℝ)
    (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K) x
  simp only [ContMDiffSection.coe_add] at hs
  rw [hs, weightedDivergence_smooth_add]
  have hb := weightedDivergence_rankOneHessianFlux g m w φ B x
  have hk := weightedDivergence_rankOneHessianFlux g m w φ K x
  change weightedDivergence g m (rankOneHessianFlux w φ B) x = _ at hb
  change weightedDivergence g m (rankOneHessianFlux w φ K) x = _ at hk
  rw [hb, hk]
  simp only [map_smul, map_add, smul_eq_mul]
  ring
end DifferentialGeometry.Geometry.Operator


