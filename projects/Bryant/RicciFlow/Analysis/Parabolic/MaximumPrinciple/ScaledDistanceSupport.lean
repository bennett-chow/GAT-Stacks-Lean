/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Operator
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Exponential compensation of a moving distance support -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exponential scaling cancels the possible negative time derivative of a
distance upper support. The connection and spatial norm are those of `G`. -/
theorem exponential_distance_support
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T t K L r : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : M) (ρ : ℝ → M → ℝ)
    (heq : ρ t x = r) (htime : DifferentiableAt ℝ (fun s => ρ s x) t)
    (hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y)
    (hgrad : MDiffAt (T% fun y => gradientFun (G.metric t) (ρ t) y) x)
    (hnorm : (G.metric t).inner x (gradientFun (G.metric t) (ρ t) x)
      (gradientFun (G.metric t) (ρ t) x) = 1)
    (hlap : laplacian (G.connection t) (G.metric t) (ρ t) x ≤ L)
    (hdt : -K * r ≤ deriv (fun s => ρ s x) t) :
    let ψ := fun s y => Real.exp (K * s) * ρ s y
    ψ t x = Real.exp (K * t) * r ∧
    DifferentiableAt ℝ (fun s => ψ s x) t ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ t) y) ∧
    MDiffAt (T% fun y => gradientFun (G.metric t) (ψ t) y) x ∧
    (G.metric t).inner x (gradientFun (G.metric t) (ψ t) x)
      (gradientFun (G.metric t) (ψ t) x) = Real.exp (2 * K * t) ∧
    -Real.exp (K * t) * L ≤ parabolicOperatorWithDrift G T
      (fun _ y => (0 : TangentSpace I y)) ψ t x := by
  dsimp only
  have hexp := ((hasDerivAt_id t).const_mul K).exp
  have hψtime := hexp.mul htime.hasDerivAt
  simp only [id_eq, mul_one] at hψtime
  change HasDerivAt (fun s => Real.exp (K * s) * ρ s x)
    (Real.exp (K * t) * K * ρ t x +
      Real.exp (K * t) * deriv (fun s => ρ s x) t) t at hψtime
  have hψspace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.exp (K * t) * ρ t y) y := by
    filter_upwards [hspace] with y hy
    exact hy.const_smul _
  have hgeq : (fun y => gradientFun (G.metric t)
      (fun z => Real.exp (K * t) * ρ t z) y) =ᶠ[𝓝 x]
      (fun y => Real.exp (K * t) • gradientFun (G.metric t) (ρ t) y) := by
    filter_upwards [hspace] with y hy
    exact gradientFun_const_smul (G.metric t) _ hy
  have hψgrad : MDiffAt (T% fun y => gradientFun (G.metric t)
      (fun z => Real.exp (K * t) * ρ t z) y) x := by
    apply (hgrad.smul_const_section (a := Real.exp (K * t))).congr_of_eventuallyEq
    filter_upwards [hgeq] with y hy
    exact congrArg (fun v => (⟨y, v⟩ : TotalSpace E (TangentSpace I))) hy
  refine ⟨by rw [heq], hψtime.differentiableAt, hψspace, hψgrad, ?_, ?_⟩
  · have hh := hgeq.self_of_nhds
    dsimp only at hh
    rw [hh]
    simp only [map_smul, smul_apply, smul_eq_mul, hnorm, mul_one]
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
      heatOperator_eq_laplacianAt, laplacianAt_eq,
      hψtime.differentiableAt.derivWithin
        ((uniqueDiffOn_Icc (ht.trans_le htT)) t ⟨ht.le, htT⟩), hψtime.deriv]
    have hs := laplacian_smul_at (G.connection t) (G.metric t) (Real.exp (K * t)) hspace hgrad
    change laplacian (G.connection t) (G.metric t)
      (fun y => Real.exp (K * t) * ρ t y) x =
        Real.exp (K * t) * laplacian (G.connection t) (G.metric t) (ρ t) x at hs
    rw [hs]
    have h1 := mul_le_mul_of_nonneg_left hdt (Real.exp_pos (K * t)).le
    have h2 := mul_le_mul_of_nonneg_left hlap (Real.exp_pos (K * t)).le
    rw [heq]
    nlinarith only [h1, h2]

end RicciFlow.Analysis.Parabolic
