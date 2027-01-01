/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-!
# Smooth scalar composition for the native Laplace–Beltrami operator

The operator is exactly `ΔG = divergenceG ∘ gradG`, with the plus div-grad sign.
The proof uses the native smooth-section product rule without an alternate Laplacian.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- The smooth scalar chain rule for the actual native plus div-grad Laplacian. -/
theorem Δ_g_comp_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : M) :
    ΔG g ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩ x =
      deriv φ (f x) * ΔG g f x + deriv (deriv φ) (f x) *
        g.inner x (gradFun g f x) (gradFun g f x) := by
  let F : C^∞⟮I, M; ℝ⟯ := ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩
  change ΔG g F x = _
  have hd : ContDiff ℝ ∞ (deriv φ) := by
    simpa only [Function.iterate_one] using hφ.iterate_deriv 1
  have ha : ContMDiff I 𝓘(ℝ) ∞ (fun y => deriv φ (f y)) :=
    hd.contMDiff.comp f.contMDiff
  have hg : gradG g F =
      smoothSmul (fun y => deriv φ (f y)) ha (gradG g f) := by
    ext y
    change gradFun g (fun z => φ (f z)) y = deriv φ (f y) • gradFun g f y
    exact gradFun_comp g (hφ.differentiable (by simp) (f y))
      (f.contMDiff.mdifferentiable (by simp) y)
  rw [Δ_g_def, hg, divergence_g_smoothSmul]
  change _ + mfderiv I 𝓘(ℝ) (fun y => deriv φ (f y)) x (gradFun g f x) = _
  rw [← inner_gradFun g (fun y => deriv φ (f y)) x,
    gradFun_comp g (hd.differentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x)]
  simp only [map_smul, smul_apply, smul_eq_mul, Δ_g_def]
  rfl

end DifferentialGeometry.Geometry.Operator
