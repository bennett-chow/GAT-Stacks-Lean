/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPowers
import RicciFlow.Geometry.Operator.Hessian.Kato

/-! # Mixed gradient-power evolution and Hessian bounds

The product of two actual heat-gradient energies has an exact intrinsic
Ricci-flow evolution. Kato and a polynomial Young argument bound its mixed
term while retaining both negative Hessian terms. This is the even-power
`p = 2n+4` pointwise ingredient preceding `eq_ealphf_square_nab2_nab_p`
and `eq_int_nab2nab_p` in Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`. The diagonal sharper bound remains in
`HeatGradientPowers`; no distinct-coordinate assumption is imposed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

private theorem mixed_young {A Q B P c k : ℝ}
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hP : 0 ≤ P) (n : ℕ)
    (hk : 0 ≤ k)
    (hc : |c| ≤ 4 * Real.sqrt A * Real.sqrt Q * Real.sqrt B * Real.sqrt P) :
    -2 * k * P ^ (n + 1) * c ≤ 4 * k * (A * Q + B * P ^ (2 * n + 3)) := by
  have hb := mul_le_mul_of_nonneg_left ((neg_le_abs c).trans hc)
    (show 0 ≤ 2 * k * P ^ (n + 1) by positivity)
  have heA : (Real.sqrt A * Real.sqrt Q) ^ 2 = A * Q := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hQ]
  have heB : (Real.sqrt B * P ^ (n + 1) * Real.sqrt P) ^ 2 =
      B * P ^ (2 * n + 3) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hP, ← pow_mul,
      mul_assoc, ← pow_succ]
    congr 2
    omega
  have hy : 2 * (Real.sqrt A * Real.sqrt Q) *
      (Real.sqrt B * P ^ (n + 1) * Real.sqrt P) ≤ A * Q + B * P ^ (2 * n + 3) := by
    nlinarith only [sq_nonneg (Real.sqrt A * Real.sqrt Q -
      Real.sqrt B * P ^ (n + 1) * Real.sqrt P), heA, heB]
  have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ 4 * k by positivity)
  nlinarith only [hb, hy']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem smooth_slice {s d r : ℝ} {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Ioo s d ×ˢ univ))
    (hr : r ∈ Ioo s d) : ContMDiff I 𝓘(ℝ) ∞ (w r) :=
  hw.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hr, mem_univ y⟩)

/-- Exact product evolution of two heat-gradient energies and a natural power. -/
theorem heat_mixed_gradient_power_evolution
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (hheat_v : ∀ x, HasDerivAt (fun r => v r x) (sliceLaplacian S.base.metric t (v t) x) t)
    (n : ℕ) (x : M) :
    deriv (fun r => normGradSqFun (S.base.metric r) (u r) x *
        normGradSqFun (S.base.metric r) (v r) x ^ (n + 2)) t -
      sliceLaplacian S.base.metric t (fun y => normGradSqFun (S.base.metric t) (u t) y *
        normGradSqFun (S.base.metric t) (v t) y ^ (n + 2)) x =
    -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) *
        normGradSqFun (S.base.metric t) (v t) x ^ (n + 2) -
      2 * (n + 2 : ℝ) * normGradSqFun (S.base.metric t) (u t) x *
        normGradSqFun (S.base.metric t) (v t) x ^ (n + 1) *
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (v t) x) -
      (n + 2 : ℝ) * (n + 1) * normGradSqFun (S.base.metric t) (u t) x *
        normGradSqFun (S.base.metric t) (v t) x ^ n *
        normGradSqFun (S.base.metric t) (normGradSqFun (S.base.metric t) (v t)) x -
      2 * (n + 2 : ℝ) * normGradSqFun (S.base.metric t) (v t) x ^ (n + 1) *
        (S.base.metric t).inner x
          (gradientFun (S.base.metric t) (normGradSqFun (S.base.metric t) (u t)) x)
          (gradientFun (S.base.metric t) (normGradSqFun (S.base.metric t) (v t)) x) := by
  let g := S.base.metric
  let Q := fun r => normGradSqFun (g r) (u r)
  let P := fun r => normGradSqFun (g r) (v r)
  have hQs : ContMDiff I 𝓘(ℝ) ∞ (Q t) := normGradSqFun_contMDiff (g t) (smooth_slice hu ht)
  have hPs : ContMDiff I 𝓘(ℝ) ∞ (P t) := normGradSqFun_contMDiff (g t) (smooth_slice hv ht)
  have hPps : ContMDiff I 𝓘(ℝ) ∞ (fun y => P t y ^ (n + 2)) := hPs.pow _
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (show Ioo s d ⊆ Icc a b from
      fun r hr => ⟨has.trans hr.1.le, hr.2.le.trans hdb⟩) Subset.rfl)
  have hdiff (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Ioo s d ×ˢ univ)) :
      DifferentiableAt ℝ (fun r => normGradSqFun (g r) (w r) x) t := by
    have hj := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hw
    have hc : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
        (fun r => normGradSqFun (g r) (w r) x) (Ioo s d) :=
      hj.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun r hr => ⟨hr, mem_univ x⟩)
    exact (hc.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hd : deriv (fun r => Q r x * P r x ^ (n + 2)) t =
      deriv (fun r => Q r x) t * P t x ^ (n + 2) +
        Q t x * deriv (fun r => P r x ^ (n + 2)) t :=
    ((hdiff u hu).hasDerivAt.mul ((hdiff v hv).pow (n + 2)).hasDerivAt).deriv
  have hl := laplacian_mul_at (LeviCivita (g t)) (g t)
    (Eventually.of_forall (hQs.mdifferentiable (by simp)))
    (Eventually.of_forall (hPps.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hQs x) (gradientFun_mdiffAt (g t) hPps x)
  have hgp := gradientFun_pow (g t) (n + 1) (hPs.mdifferentiableAt (by simp) (x := x))
  simp only [Nat.add_assoc, Nat.reduceAdd] at hgp
  have heq := heat_gradient_pairing_evolution S hS hg has hdb hflow
    u u hu hu ht hheat_u hheat_u x
  change deriv (fun r => Q r x) t -
    laplacian (LeviCivita (g t)) (g t) (Q t) x =
    -2 * normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) at heq
  have hep := heat_gradient_power_evolution S hS hg has hdb hflow v hv ht hheat_v n x
  change deriv (fun r => Q r x * P r x ^ (n + 2)) t -
    laplacian (LeviCivita (g t)) (g t) (fun y => Q t y * P t y ^ (n + 2)) x = _
  rw [hd, hl, hgp, map_smul, smul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  dsimp only [Q, P, g, sliceLaplacian] at heq hep ⊢
  linear_combination normGradSqFun (S.base.metric t) (v t) x ^ (n + 2) * heq +
    normGradSqFun (S.base.metric t) (u t) x * hep

/-- Both Hessian dissipation terms survive a polynomial Young bound for the mixed term. -/
theorem heat_mixed_gradient_power_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (hheat_v : ∀ x, HasDerivAt (fun r => v r x) (sliceLaplacian S.base.metric t (v t) x) t)
    (n : ℕ) (x : M) :
    deriv (fun r => normGradSqFun (S.base.metric r) (u r) x *
        normGradSqFun (S.base.metric r) (v r) x ^ (n + 2)) t -
      sliceLaplacian S.base.metric t (fun y => normGradSqFun (S.base.metric t) (u t) y *
        normGradSqFun (S.base.metric t) (v t) y ^ (n + 2)) x ≤
    -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) *
        normGradSqFun (S.base.metric t) (v t) x ^ (n + 2) -
      2 * (n + 2 : ℝ) * normGradSqFun (S.base.metric t) (u t) x *
        normGradSqFun (S.base.metric t) (v t) x ^ (n + 1) *
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (v t) x) +
      4 * (n + 2 : ℝ) *
        (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) *
          normGradSqFun (S.base.metric t) (u t) x +
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (v t) x) *
          normGradSqFun (S.base.metric t) (v t) x ^ (2 * n + 3)) := by
  rw [heat_mixed_gradient_power_evolution S hS hg has hdb hflow
    u v hu hv ht hheat_u hheat_v n x]
  let g := S.base.metric t
  let Q := normGradSqFun g (u t) x
  let P := normGradSqFun g (v t) x
  let Hu := normSq0S g x 2 (hessTensorAt g (u t) x)
  let Hv := normSq0S g x 2 (hessTensorAt g (v t) x)
  let Z := normGradSqFun g (normGradSqFun g (v t)) x
  let c := g.inner x (gradientFun g (normGradSqFun g (u t)) x)
    (gradientFun g (normGradSqFun g (v t)) x)
  have hQ : 0 ≤ Q := normGradSqFun_nonneg g _ x
  have hP : 0 ≤ P := normGradSqFun_nonneg g _ x
  have hHu : 0 ≤ Hu := normSq0S_nonneg g x 2 _
  have hHv : 0 ≤ Hv := normSq0S_nonneg g x 2 _
  have hZ : 0 ≤ Z := normGradSqFun_nonneg g _ x
  let Zu := normGradSqFun g (normGradSqFun g (u t)) x
  have hcs : |c| ≤ Real.sqrt Zu * Real.sqrt Z :=
    SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (gradientFun g (normGradSqFun g (u t)) x) (gradientFun g (normGradSqFun g (v t)) x)
  have hku : Real.sqrt Zu ≤ 2 * Real.sqrt Hu * Real.sqrt Q :=
    sqrt_normGradSq_normGradSq_le g (smooth_slice hu ht) x
  have hkv : Real.sqrt Z ≤ 2 * Real.sqrt Hv * Real.sqrt P :=
    sqrt_normGradSq_normGradSq_le g (smooth_slice hv ht) x
  have hpos : 0 ≤ 2 * Real.sqrt Hu * Real.sqrt Q :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg Hu)) (Real.sqrt_nonneg Q)
  have hc : |c| ≤ 4 * Real.sqrt Hu * Real.sqrt Q * Real.sqrt Hv * Real.sqrt P := by
    calc
      _ ≤ Real.sqrt Zu * Real.sqrt Z := hcs
      _ ≤ (2 * Real.sqrt Hu * Real.sqrt Q) * Real.sqrt Z :=
        mul_le_mul_of_nonneg_right hku (Real.sqrt_nonneg _)
      _ ≤ (2 * Real.sqrt Hu * Real.sqrt Q) * (2 * Real.sqrt Hv * Real.sqrt P) :=
        mul_le_mul_of_nonneg_left hkv hpos
      _ = _ := by ring
  have hy := mixed_young hHu hQ hHv hP n (show 0 ≤ (n + 2 : ℝ) by positivity) hc
  have hchain : 0 ≤ (n + 2 : ℝ) * (n + 1) * Q * P ^ n * Z :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hQ)
      (pow_nonneg hP n)) hZ
  change -2 * Hu * P ^ (n + 2) - 2 * (n + 2 : ℝ) * Q * P ^ (n + 1) * Hv -
    (n + 2 : ℝ) * (n + 1) * Q * P ^ n * Z - 2 * (n + 2 : ℝ) * P ^ (n + 1) * c ≤
    -2 * Hu * P ^ (n + 2) - 2 * (n + 2 : ℝ) * Q * P ^ (n + 1) * Hv +
      4 * (n + 2 : ℝ) * (Hu * Q + Hv * P ^ (2 * n + 3))
  linarith only [hy, hchain]

end DifferentialGeometry.PDE.RicciFlow
