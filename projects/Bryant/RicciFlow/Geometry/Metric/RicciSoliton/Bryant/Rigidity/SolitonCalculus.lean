/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts

/-! # Positive-potential calculus on normalized steady four-solitons

The formal potential in the foundation is the negative of the potential used here.
The trace and Hamilton identities give geometric chain rules in the potential variable.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The local steady equation and Hamilton normalization on a smooth chart. -/
structure SteadySolitonEquations (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) : Prop where
  soliton : gradientRicciSoliton g (-f) 0
  hamilton : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = 1

/-- Local equations and inequalities inherited by an orbifold uniformizing ball. -/
structure PositiveSolitonChart (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) : Prop extends SteadySolitonEquations g f where
  potential_nonneg : ∀ x, 0 ≤ f x
  scalar_pos : ∀ x, 0 < metricScalarAt g x

/-- Forget the global conditions on the normalized soliton. -/
theorem NormalizedSmoothSoliton.toChart (h : NormalizedSmoothSoliton g f) :
    PositiveSolitonChart g f := by
  obtain ⟨_, _, _, he, _, hf, _, hR⟩ := h
  exact ⟨⟨he, fun x => (hR x).2⟩, hf, fun x => (hR x).1⟩

omit [SigmaCompactSpace M] in
/-- In the positive-potential convention the trace equation is Δf = R. -/
theorem SteadySolitonEquations.laplacian_potential (h : SteadySolitonEquations g f) (x : M) :
    laplacian (LeviCivita g) g f x = metricScalarAt g x := by
  have htrace := gradientRicciSoliton_trace h.soliton x
  have hneg := laplacian_const_smul (I := I₄) (LeviCivita g) g (-1)
    (fun y => f.contMDiff.mdifferentiable (by simp) y) ((gradG g f).mdifferentiable x)
  have he : (-1 : ℝ) • (f : M → ℝ) = ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) := by
    funext y
    simp
  rw [he, laplacian_levi_eq g (-f).contMDiff x] at hneg
  change ΔG g (-f) x = -1 * laplacian (LeviCivita g) g f x at hneg
  simp only [mul_zero, zero_div] at htrace
  linarith

omit [SigmaCompactSpace M] in
/-- The ordinary Laplacian of a scalar profile in potential coordinates. -/
theorem SteadySolitonEquations.laplacian_profile (h : SteadySolitonEquations g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    laplacian (LeviCivita g) g (fun y => φ (f y)) x =
      deriv φ (f x) * metricScalarAt g x +
        deriv (deriv φ) (f x) * (1 - metricScalarAt g x) := by
  have hnorm := h.hamilton x
  have hlap := laplacian_comp (I := I₄) (LeviCivita g) g (hφ.differentiable (by simp))
    (((hφ.of_le (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by decide)).deriv' (n := 1)).differentiable
      (by norm_num) (f x))
    (fun y => f.contMDiff.mdifferentiable (by simp) y) ((gradG g f).mdifferentiable x)
  rw [hlap, h.laplacian_potential]
  change _ + _ * g.inner x (gradFun g f x) (gradFun g f x) = _
  rw [show g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x by linarith]

omit [SigmaCompactSpace M] in
/-- The positive-drift Laplacian of a profile has unit coefficient on its first derivative. -/
theorem SteadySolitonEquations.weightedLaplacian_profile (h : SteadySolitonEquations g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    weightedLaplacian g (-f) ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩ x =
      deriv φ (f x) + deriv (deriv φ) (f x) * (1 - metricScalarAt g x) := by
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hgrad := gradFun_comp g (hφ.differentiable (by simp) (f x)) hf
  have hneg : gradFun g (⇑(-f)) x = (-1 : ℝ) • gradFun g f x := by
    have he : (-1 : ℝ) • (f : M → ℝ) = ⇑(-f) := by funext y; simp
    rw [← he]
    exact Operator.gradFun_const_smul g (-1) hf
  have hnorm := h.hamilton x
  let F : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩
  change weightedLaplacian g (-f) F x = _
  have hG : ΔG g F x = laplacian (LeviCivita g) g (fun y => φ (f y)) x :=
    (laplacian_levi_eq g F.contMDiff x).symm
  rw [weightedLaplacian_apply, hG]
  change laplacian (LeviCivita g) g (fun y => φ (f y)) x -
    g.inner x (gradFun g (⇑(-f)) x) (gradFun g (fun y => φ (f y)) x) = _
  rw [h.laplacian_profile hφ, hneg]
  rw [hgrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [show g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x by linarith]
  ring

theorem NormalizedSmoothSoliton.laplacian_potential (h : NormalizedSmoothSoliton g f) (x : M) :
    laplacian (LeviCivita g) g f x = metricScalarAt g x :=
  h.toChart.toSteadySolitonEquations.laplacian_potential x

theorem NormalizedSmoothSoliton.laplacian_profile (h : NormalizedSmoothSoliton g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    laplacian (LeviCivita g) g (fun y => φ (f y)) x =
      deriv φ (f x) * metricScalarAt g x +
        deriv (deriv φ) (f x) * (1 - metricScalarAt g x) :=
  h.toChart.toSteadySolitonEquations.laplacian_profile hφ x

theorem NormalizedSmoothSoliton.weightedLaplacian_profile (h : NormalizedSmoothSoliton g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    weightedLaplacian g (-f) ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩ x =
      deriv φ (f x) + deriv (deriv φ) (f x) * (1 - metricScalarAt g x) :=
  h.toChart.toSteadySolitonEquations.weightedLaplacian_profile hφ x

end BryantBlueprint
