/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatNaturalPower
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing

/-! # Natural powers of heat-gradient energy

The accepted natural-power heat chain rule and the diagonal heat-gradient
pairing identity give exact evolution and Hessian dissipation of
`|grad u|^(2n+4)`. These are the diagonal, even-power pointwise ingredients
at alpha = 0 preceding `eq_int_nab2nab_p` and `eq_nab2yypealphC` in Bamler III,
arXiv:2009.03243v2, `Prop_properties_splitting_map`, with `p = 2n+2`.
The scalar Bochner input corresponds to Chow et al., Part IV, MSM293,
Chapter 6, `eq: grad est unif heat RF`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Exact natural-power evolution of gradient energy on the original open time band. -/
theorem heat_gradient_power_evolution
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (n : ℕ) (x : M) :
    deriv (fun r => normGradSqFun (S.base.metric r) (u r) x ^ (n + 2)) t -
      sliceLaplacian S.base.metric t
        (fun y => normGradSqFun (S.base.metric t) (u t) y ^ (n + 2)) x =
    -2 * (n + 2 : ℝ) * normGradSqFun (S.base.metric t) (u t) x ^ (n + 1) *
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) -
      (n + 2 : ℝ) * (n + 1) * normGradSqFun (S.base.metric t) (u t) x ^ n *
        normGradSqFun (S.base.metric t) (normGradSqFun (S.base.metric t) (u t)) x := by
  let Q := fun r => normGradSqFun (S.base.metric r) (u r)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (show Ioo s d ⊆ Icc a b from
      fun r hr => ⟨has.trans hr.1.le, hr.2.le.trans hdb⟩) Subset.rfl)
  have hj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q)
      (Ioo s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed S.base.metric hmetric hu
  have hQt : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry Q) (t, x) :=
    (hj.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le
      (by simp)
  have hb := heat_gradient_pairing_evolution S hS hg has hdb hflow
    u u hu hu ht hheat_u hheat_u x
  change deriv (fun r => Q r x) t -
    laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (Q t) x =
    -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) at hb
  have hp := heat_residual_pow_add_two_at (S.base.metric t) hQt n
  rw [hb] at hp
  change deriv (fun r => Q r x ^ (n + 2)) t -
    laplacian (LeviCivita (S.base.metric t)) (S.base.metric t)
      (fun y => Q t y ^ (n + 2)) x = _
  rw [hp]
  dsimp only [Q]
  ring

/-- A full weighted Hessian dissipation bound, including critical points and `n = 0`. -/
theorem heat_gradient_power_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (n : ℕ) (x : M) :
    deriv (fun r => normGradSqFun (S.base.metric r) (u r) x ^ (n + 2)) t -
      sliceLaplacian S.base.metric t
        (fun y => normGradSqFun (S.base.metric t) (u t) y ^ (n + 2)) x ≤
    -2 * (n + 2 : ℝ) * normGradSqFun (S.base.metric t) (u t) x ^ (n + 1) *
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) := by
  rw [heat_gradient_power_evolution S hS hg has hdb hflow u hu ht hheat_u n x]
  apply sub_le_self
  have hQ := normGradSqFun_nonneg (S.base.metric t) (u t) x
  have hgradQ := normGradSqFun_nonneg (S.base.metric t)
    (normGradSqFun (S.base.metric t) (u t)) x
  positivity

end DifferentialGeometry.PDE.RicciFlow
