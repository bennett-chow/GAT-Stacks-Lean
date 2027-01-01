/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.RegularizedPotential

/-! # Exact heat equation and information inequality after regularization -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Adding a positive constant changes the potential exactly as displayed.
This is an actual equation, including for a nonzero conjugate potential. -/
theorem regularized_heat_equation
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (q : M → ℝ)
    {t ε : ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t)) (x : M) (hne : u t x + ε ≠ 0)
    (hheat : HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x - q x * u t x) t) :
    HasDerivAt (fun r => u r x + ε)
      (laplacian (LeviCivita g) g (fun y => u t y + ε) x -
        regularizedPotential q (u t) ε x * (u t x + ε)) t := by
  have hlap : laplacian (LeviCivita g) g (fun y => u t y + ε) x =
      laplacian (LeviCivita g) g (u t) x := by
    have hh := laplacian_add_const (LeviCivita g) g ε (x := x)
      (Eventually.of_forall (hu.mdifferentiable (by norm_num)))
      ((gradientFun_contMDiffAt_one g hu.contMDiffAt).mdifferentiableAt (by norm_num))
    simpa only [add_comm] using hh
  rw [hlap]
  have hq : regularizedPotential q (u t) ε x * (u t x + ε) = q x * u t x := by
    unfold regularizedPotential
    field_simp
  rw [hq]
  exact hheat.add_const ε

variable [I.Boundaryless] [T2Space M]

/-- Information production for the exact regularized equation. Its reaction
coefficient depends on the potential bound but not on epsilon or amplitude. -/
theorem regularized_information_evolution_le
    {U : Set ℝ} (hU : IsOpen U) {t ε : ℝ} (ht : t ∈ U) (hε : 0 < ε)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (q : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hpos : ∀ r ∈ U, ∀ y : M, 0 ≤ u r y) (x : M)
    (S : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * S (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t)
    {K Q G : ℝ} (hQ : 0 ≤ Q)
    (hS : ∀ v : TangentSpace I x,
      S (vec2 v v) - metricRicciAt (g t) x (vec2 v v) ≤ K * (g t).inner x v v)
    (hqabs : |q x| ≤ Q)
    (hqgrad : (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) q x) ≤ G) :
    let w := fun r y => u r y + ε
    let e := fun r y => (g r).inner y (gradientFun (g r) (w r) y)
      (gradientFun (g r) (w r) y) / w r y
    deriv (fun r => e r x) t - laplacian (metricCov (g t)) (g t) (e t) x +
      regularizedPotential q (u t) ε x * e t x ≤
        (2 * K + 1 + 2 * Q ^ 2) * e t x + 2 * G * w t x := by
  let w := fun r y => u r y + ε
  have hw (r : ℝ) (hr : r ∈ U) (y : M) : 0 < w r y :=
    add_pos_of_nonneg_of_pos (hpos r hr y) hε
  have heq (y : M) := regularized_heat_equation (g t) u q
    (hu.of_le (by simp)) y (hw t ht y).ne' (hheat y)
  have hgrad : gradientFun (g t) (w t) x = gradientFun (g t) (u t) x := by
    rw [gradientFun_add (g t) (hu.mdifferentiable (by simp) x) mdifferentiableAt_const,
      gradientFun_const, add_zero]
  have hqg := regularizedPotential_gradient_le (g t) hε hQ x
    (hq.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)
    (hpos t ht x) hqabs hqgrad
  have h := potential_information_evolution_le hU ht g (hF.add contMDiffOn_const)
    (hu.add contMDiff_const) (regularizedPotential q (u t) ε)
    (regularizedPotential_contMDiff hε hq hu (hpos t ht)) hw x S hg heq K
    (2 * G + 2 * Q ^ 2 * ((g t).inner x (gradientFun (g t) (u t) x)
      (gradientFun (g t) (u t) x) / (u t x + ε) ^ 2)) hS hqg
  have hne : u t x + ε ≠ 0 := (hw t ht x).ne'
  have hid :
      (2 * K + 1) * ((g t).inner x (gradientFun (g t) (w t) x)
        (gradientFun (g t) (w t) x) / w t x) +
      (2 * G + 2 * Q ^ 2 * ((g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) / (u t x + ε) ^ 2)) * w t x =
      (2 * K + 1 + 2 * Q ^ 2) * ((g t).inner x (gradientFun (g t) (w t) x)
        (gradientFun (g t) (w t) x) / w t x) + 2 * G * w t x := by
    rw [hgrad]
    dsimp only [w]
    field_simp [hne]
    ring
  exact h.trans_eq hid

end RicciFlow.Analysis.Parabolic
