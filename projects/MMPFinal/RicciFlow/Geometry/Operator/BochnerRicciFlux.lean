/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import RicciFlow.Geometry.Operator.HessianFlux

/-!
# Scalar Bochner flux for a gradient Ricci contraction

The constructed flux cancels the third derivative in scalar Bochner.
Its weighted divergence contains the actual Hessian norm and Ricci
contraction, with explicit first-order density and profile terms.
This is a pointwise identity; integration requires separate domains.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- The smooth flux whose divergence cancels the third derivative in scalar Bochner. -/
def bochnerRicciFlux (g : SmoothRiemannianMetric I M) (w X : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  let u : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g X, normGradSqFun_contMDiff g X.contMDiff⟩
  let ell : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g X, Δ_g_contMDiff g X⟩
  (1 / 2 : ℝ) • multiplySmoothVectorField w (gradG g u) +
    (-1 : ℝ) • multiplySmoothVectorField (w * ell) (gradG g X)

/-- The constructed flux has the prescribed gradient-minus-Laplacian value. -/
theorem bochnerRicciFlux_apply
    (g : SmoothRiemannianMetric I M) (w X : C^∞⟮I, M; ℝ⟯) (x : M) :
    bochnerRicciFlux g w X x =
      (w x / 2) • gradientFun g (normGradSqFun g X) x -
        (w x * ΔG g X x) • gradientFun g X x := by
  change (1 / 2 : ℝ) • (w x • gradientFun g (normGradSqFun g X) x) +
    (-1 : ℝ) • ((w x * ΔG g X x) • gradientFun g X x) = _
  rw [smul_smul, neg_one_smul,
    show (1 / 2 : ℝ) * w x = w x / 2 by ring]
  rw [sub_eq_add_neg]

omit [I.Boundaryless] [T2Space M] in
private theorem divergence_smooth_linearCombination
    (g : SmoothRiemannianMetric I M)
    (A B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a b : ℝ) (x : M) :
    divergence (LeviCivita g) (a • A + b • B) x =
      a * divergence (LeviCivita g) A x + b * divergence (LeviCivita g) B x := by
  have ha := divergence_add (LeviCivita g) inferInstance (x := x)
    (a • A).mdifferentiableAt (b • B).mdifferentiableAt
  simp only [ContMDiffSection.coe_smul] at ha
  rw [ha, divergence_const_smul (LeviCivita g) inferInstance a A.mdifferentiableAt,
    divergence_const_smul (LeviCivita g) inferInstance b B.mdifferentiableAt]

private theorem divergence_bochnerRicciFlux
    (g : SmoothRiemannianMetric I M) (w X : C^∞⟮I, M; ℝ⟯) (x : M) :
    let u : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g X, normGradSqFun_contMDiff g X.contMDiff⟩
    let ell : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g X, Δ_g_contMDiff g X⟩
    divergence (LeviCivita g) (bochnerRicciFlux g w X) x =
      w x / 2 * ΔG g u x - w x * (ell x) ^ 2 +
      (1 / 2 : ℝ) * mvfderiv I w x (gradG g u x) -
      w x * mvfderiv I ell x (gradG g X x) -
      ell x * mvfderiv I w x (gradG g X x) := by
  dsimp only
  let u : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g X, normGradSqFun_contMDiff g X.contMDiff⟩
  let ell : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g X, Δ_g_contMDiff g X⟩
  have hd (f : C^∞⟮I, M; ℝ⟯) :
      divergence (LeviCivita g) (gradG g f) x = ΔG g f x := divergence_levi_eq g _ x
  have hd₁ := divergence_smul (LeviCivita g) inferInstance
    (w.contMDiff.mdifferentiable (by simp) x) (gradG g u).mdifferentiableAt
  have hd₂ := divergence_smul (LeviCivita g) inferInstance
    ((w * ell).contMDiff.mdifferentiable (by simp) x) (gradG g X).mdifferentiableAt
  have hm := mvfderiv_mul (gradG g X x)
    (w.contMDiff.mdifferentiable (by simp) x)
    (ell.contMDiff.mdifferentiable (by simp) x)
  change divergence (LeviCivita g) (fun y => w y • gradG g u y) x = _ at hd₁
  change divergence (LeviCivita g) (fun y => (w y * ell y) • gradG g X y) x = _ at hd₂
  rw [hd u] at hd₁
  rw [hd X] at hd₂
  change divergence (LeviCivita g)
    ((1 / 2 : ℝ) • multiplySmoothVectorField w (gradG g u) +
      (-1 : ℝ) • multiplySmoothVectorField (w * ell) (gradG g X)) x = _
  rw [divergence_smooth_linearCombination g]
  change (1 / 2 : ℝ) * divergence (LeviCivita g) (fun y => w y • gradG g u y) x +
    (-1 : ℝ) * divergence (LeviCivita g) (fun y => (w y * ell y) • gradG g X y) x = _
  rw [hd₁, hd₂]
  change (1 / 2 : ℝ) * (w x * ΔG g u x + mvfderiv I w x (gradG g u x)) +
    -1 * (w x * ell x * ΔG g X x +
      mvfderiv I (fun y => w y * ell y) x (gradG g X x)) = _
  rw [hm]
  change (1 / 2 : ℝ) * (w x * ΔG g u x + mvfderiv I w x (gradG g u x)) +
    -1 * (w x * ell x * ell x +
      (w x * mvfderiv I ell x (gradG g X x) +
        mvfderiv I w x (gradG g X x) * ell x)) =
      w x / 2 * ΔG g u x - w x * ell x ^ 2 +
        (1 / 2 : ℝ) * mvfderiv I w x (gradG g u x) -
        w x * mvfderiv I ell x (gradG g X x) -
        ell x * mvfderiv I w x (gradG g X x)
  ring

/-- Scalar Bochner cancels all third derivatives in the actual weighted flux divergence. -/
theorem weightedDivergence_bochnerRicciFlux
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (w X : C^∞⟮I, M; ℝ⟯) (x : M) :
    weightedDivergence g m (bochnerRicciFlux g w X) x =
      w x * normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g)
        X X.contMDiff x) +
      w x * metricRicciAt g x (fun _ : Fin 2 => gradientFun g X x) -
      w x * (ΔG g X x) ^ 2 +
      (1 / 2 : ℝ) * mvfderiv I w x (gradientFun g (normGradSqFun g X) x) -
      ΔG g X x * mvfderiv I w x (gradientFun g X x) +
      mvfderiv I m x (bochnerRicciFlux g w X x) / m x := by
  let u : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g X, normGradSqFun_contMDiff g X.contMDiff⟩
  let ell : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g X, Δ_g_contMDiff g X⟩
  have hb := laplacian_gradient_norm_sq_eq g X.contMDiff x
  have hLX : (fun y => laplacian (metricCov g) g X y) = ΔG g X := by
    funext y
    exact laplacian_levi_eq g X.contMDiff y
  have hLu : laplacian (metricCov g) g (normGradSqFun g X) x = ΔG g u x :=
    laplacian_levi_eq g u.contMDiff x
  change laplacian (metricCov g) g (normGradSqFun g X) x = _ at hb
  rw [hLu, hLX] at hb
  have hB : g.inner x (gradientFun g X x) (gradientFun g (ΔG g X) x) =
      mvfderiv I ell x (gradientFun g X x) := by
    rw [g.symm, inner_gradientFun]
    rfl
  rw [hB] at hb
  have hv : vec2 (gradientFun g X x) (gradientFun g X x) =
      (fun _ : Fin 2 => gradientFun g X x) := by funext i; simp [vec2]
  rw [hv] at hb
  rw [weightedDivergence, divergence_bochnerRicciFlux]
  change w x / 2 * ΔG g u x - w x * ell x ^ 2 +
      (1 / 2 : ℝ) * mvfderiv I w x (gradG g u x) -
      w x * mvfderiv I ell x (gradG g X x) -
      ell x * mvfderiv I w x (gradG g X x) + _ = _
  rw [hb]
  change w x / 2 *
      (2 * normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g)
        X X.contMDiff x) +
        2 * metricRicciAt g x (fun _ : Fin 2 => gradientFun g X x) +
        2 * mvfderiv I ell x (gradientFun g X x)) - w x * (ΔG g X x) ^ 2 +
      (1 / 2 : ℝ) * mvfderiv I w x (gradientFun g (normGradSqFun g X) x) -
      w x * mvfderiv I ell x (gradientFun g X x) -
      ΔG g X x * mvfderiv I w x (gradientFun g X x) + _ = _
  ring
end DifferentialGeometry.Geometry.Operator

