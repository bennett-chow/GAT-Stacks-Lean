/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatMixedGradientPowers
import RicciFlow.Bamler.Entropy.KernelPotentialWeightedBound
import RicciFlow.Geometry.Operator.Hessian.MixedGradientPower

/-! # Original-band weighted mixed-gradient heat residual

The actual potential-weighted bound is combined with the mixed heat residual
and spatial gradient-length estimates. Both negative Hessian terms and all
explicit error terms remain, before Young absorption. The coordinates need
smoothness only on their original open time band and heat equations only
at the selected time. This supplies the first upper estimate leading to
`eq_ealphf_square_nab2_nab_p` in Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`, for `p = 2n+4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- Weighted mixed-gradient residual on the original coordinate band. -/
theorem kernelPotential_weighted_mixed_gradient_power_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hdT : d ≤ T) (hTb : T ≤ b) (z : M)
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (hheat_v : ∀ x, HasDerivAt (fun r => v r x) (sliceLaplacian S.base.metric t (v t) x) t)
    (n : ℕ) (α : ℝ) (x : M) :
    let g := S.base.metric
    let Q := fun r => normGradSqFun (g r) (u r)
    let P := fun r => normGradSqFun (g r) (v r)
    let Hu := normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
    let Hv := normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)
    let f := fun r => kernelPotential g K r T z
    let V := normGradSqFun (g t) (f t) x
    deriv (fun r => Q r x * P r x ^ (n + 2) * Real.exp (α * f r x)) t -
      sliceLaplacian g t (fun y => Q t y * P t y ^ (n + 2) * Real.exp (α * f t y)) x ≤
    Real.exp (α * f t x) *
      (-2 * Hu * P t x ^ (n + 2) - 2 * (n + 2 : ℝ) * Q t x * P t x ^ (n + 1) * Hv +
        4 * (n + 2 : ℝ) * (Hu * Q t x + Hv * P t x ^ (2 * n + 3)) +
        |α| * (Q t x * P t x ^ (n + 2)) *
          (2 * Real.sqrt (Module.finrank ℝ E : ℝ) *
              Real.sqrt (normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x)) +
            V + |metricScalarAt (g t) x| + (Module.finrank ℝ E : ℝ) / (2 * (T - t))) +
        4 * |α| *
          (Real.sqrt Hu * Real.sqrt (Q t x) * P t x ^ (n + 2) +
            (n + 2 : ℝ) * Q t x * P t x ^ (n + 1) * Real.sqrt Hv * Real.sqrt (P t x)) *
          Real.sqrt V) := by
  let g := S.base.metric
  let Q := fun r => normGradSqFun (g r) (u r)
  let P := fun r => normGradSqFun (g r) (v r)
  let W := fun r y => Q r y * P r y ^ (n + 2)
  let Hu := normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
  let Hv := normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)
  let f := fun r => kernelPotential g K r T z
  let V := normGradSqFun (g t) (f t) x
  have hband : Ioo s d ⊆ Ioo a T := fun r hr => ⟨has.trans_lt hr.1, hr.2.trans_le hdT⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (show Ioo s d ⊆ Icc a b from fun r hr =>
      ⟨has.trans hr.1.le, hr.2.le.trans (hdT.trans hTb)⟩) Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q)
      (Ioo s d ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hmetric hu
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P)
      (Ioo s d ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hmetric hv
  have hW : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry W) (t, x) :=
    ((hQ.mul (hP.pow (n + 2))).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)
  have hW0 : 0 ≤ W t x :=
    mul_nonneg (normGradSqFun_nonneg (g t) (u t) x)
      (pow_nonneg (normGradSqFun_nonneg (g t) (v t) x) _)
  have hw := kernelPotential_weighted_heat_le S hS hflow hg hK (hband ht) hTb z W x hW α hW0
  have hbase := heat_mixed_gradient_power_le S hS hg has (hdT.trans hTb)
    (hband.trans hflow) u v hu hv ht hheat_u hheat_v n x
  have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  have hvs : ContMDiff I 𝓘(ℝ) ∞ (v t) :=
    hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  have hgrad := sqrt_normGradSq_mixed_gradient_power_le (g t) (u t) (v t) hus hvs n x
  have hc : 2 * |α| * Real.sqrt (normGradSqFun (g t) (W t) x) * Real.sqrt V ≤
      4 * |α| * (Real.sqrt Hu * Real.sqrt (Q t x) * P t x ^ (n + 2) +
        (n + 2 : ℝ) * Q t x * P t x ^ (n + 1) * Real.sqrt Hv * Real.sqrt (P t x)) *
        Real.sqrt V := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg α)))
      (Real.sqrt_nonneg V)
    dsimp only [W, Q, P, Hu, Hv] at hh ⊢
    nlinarith only [hh]
  dsimp only [W, Q, P, g, Hu, Hv, V, f] at hw hbase hc ⊢
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  linarith only [hbase, hc]

end RicciFlow.Bamler.Entropy
