/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! Fixed-metric linearity interfaces for unbundled smooth scalar functions.
The proof follows the elementary linearity calculation also used in the pinned
DifferentialGeometry Perelman entropy module. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Connection Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The fixed-metric Laplacian of an affine combination of three smooth functions. -/
theorem laplacian_linear_combination_three
    (g : SmoothRiemannianMetric I M)
    (a b c d : ℝ) (f h k : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k) (x : M) :
    laplacian (LeviCivita g) g (fun y => a * f y + b * h y + c * k y + d) x =
      a * laplacian (LeviCivita g) g f x + b * laplacian (LeviCivita g) g h x +
        c * laplacian (LeviCivita g) g k x := by
  let fd := hf.mdifferentiable (by simp)
  let hd := hh.mdifferentiable (by simp)
  let kd := hk.mdifferentiable (by simp)
  have hfa : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => a * f y) := contMDiff_const.mul hf
  have hhb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => b * h y) := contMDiff_const.mul hh
  have hkc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => c * k y) := contMDiff_const.mul hk
  rw [show (fun y => a * f y + b * h y + c * k y + d) =
      (fun y => d + (a * f y + b * h y + c * k y)) by funext y; ring]
  rw [laplacian_add_const (LeviCivita g) g d
    (f := fun y => a * f y + b * h y + c * k y)
    (Filter.Eventually.of_forall (((hfa.add hhb).add hkc).mdifferentiable (by simp)))
    (gradientFun_mdiffAt g ((hfa.add hhb).add hkc) x)]
  rw [laplacian_add_at (LeviCivita g) g
    (f := fun y => a * f y + b * h y) (h := fun y => c * k y)
    (Filter.Eventually.of_forall ((hfa.add hhb).mdifferentiable (by simp)))
    (Filter.Eventually.of_forall (hkc.mdifferentiable (by simp)))
    (gradientFun_mdiffAt g (hfa.add hhb) x)
    (gradientFun_mdiffAt g hkc x)]
  rw [laplacian_add_at (LeviCivita g) g
    (f := fun y => a * f y) (h := fun y => b * h y)
    (Filter.Eventually.of_forall (hfa.mdifferentiable (by simp)))
    (Filter.Eventually.of_forall (hhb.mdifferentiable (by simp)))
    (gradientFun_mdiffAt g hfa x)
    (gradientFun_mdiffAt g hhb x)]
  change laplacian (LeviCivita g) g (a • f) x +
    laplacian (LeviCivita g) g (b • h) x +
    laplacian (LeviCivita g) g (c • k) x = _
  rw [laplacian_const_smul (LeviCivita g) g a fd
    (gradientFun_mdiffAt g hf x),
    laplacian_const_smul (LeviCivita g) g b hd
    (gradientFun_mdiffAt g hh x),
    laplacian_const_smul (LeviCivita g) g c kd
    (gradientFun_mdiffAt g hk x)]

/-- The gradient of an affine combination of three differentiable functions. -/
theorem gradient_linear_combination_three
    (g : SmoothRiemannianMetric I M) (a b c d : ℝ) (f h k : M → ℝ) {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hk : MDifferentiableAt I 𝓘(ℝ, ℝ) k x) :
    gradientFun g (fun y => a * f y + b * h y + c * k y + d) x =
      a • gradientFun g f x + b • gradientFun g h x + c • gradientFun g k x := by
  have hfa : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => a * f y) x :=
    mdifferentiableAt_const.mul hf
  have hhb : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => b * h y) x :=
    mdifferentiableAt_const.mul hh
  have hkc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c * k y) x :=
    mdifferentiableAt_const.mul hk
  rw [gradientFun_add g (f := fun y => a * f y + b * h y + c * k y)
    (h := fun _ => d) (((hfa.add hhb).add hkc)) mdifferentiableAt_const,
    gradientFun_const, add_zero]
  rw [gradientFun_add g (f := fun y => a * f y + b * h y)
    (h := fun y => c * k y) (hfa.add hhb) hkc,
    gradientFun_add g (f := fun y => a * f y) (h := fun y => b * h y) hfa hhb]
  change gradientFun g (a • f) x + gradientFun g (b • h) x + gradientFun g (c • k) x = _
  rw [gradientFun_const_smul g a hf, gradientFun_const_smul g b hh,
    gradientFun_const_smul g c hk]

end RicciFlow.Geometry.Operator
