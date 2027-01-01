/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Operator.Hessian.Kato
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Coordinate-weighted heat-gradient energy

Exact product evolution and an explicit Young bound for
`|grad u|² v^(2n+2)` under the actual Ricci flow, for two heat solutions.
This is the even-integer pointwise ingredient of Bamler III,
arXiv:2009.03243v2, `Prop_properties_splitting_map`, the final differential
display preceding `eq_nab2_no_nab`. The polynomial proof includes signed
coordinates, their zero sets, critical points, and `n = 0`.
The scalar Bochner input corresponds to Chow et al., Part IV, MSM293,
Chapter 6, `eq: grad est unif heat RF`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

private theorem coordinate_young {H Q P c z k : ℝ}
    (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hk : 0 ≤ k)
    (hc : |c| ≤ 2 * Real.sqrt H * Real.sqrt Q * Real.sqrt P) :
    -4 * k * z * c ≤ H * z ^ 2 + 16 * k ^ 2 * Q * P := by
  have ha : -4 * k * z * c ≤ 4 * k * |z| * |c| := by
    calc
      _ ≤ |-4 * k * z * c| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk]; norm_num
  have hb := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * k * |z| by positivity)
  have hy := sq_nonneg (Real.sqrt H * |z| - 4 * k * Real.sqrt Q * Real.sqrt P)
  have heH : (Real.sqrt H * |z|) ^ 2 = H * z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hH, sq_abs]
  have heQP : (4 * k * Real.sqrt Q * Real.sqrt P) ^ 2 = 16 * k ^ 2 * Q * P := by
    simp only [mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt hP]
    norm_num
  nlinarith only [ha, hb, hy, heH, heQP]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem smooth_slice {s d r : ℝ} {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Ioo s d ×ˢ univ))
    (hr : r ∈ Ioo s d) : ContMDiff I 𝓘(ℝ) ∞ (w r) :=
  hw.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hr, mem_univ y⟩)

private theorem gradient_sq_evolution
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat : ∀ x, HasDerivAt (fun r => w r x) (sliceLaplacian S.base.metric t (w t) x) t)
    (x : M) :
    deriv (fun r => normGradSqFun (S.base.metric r) (w r) x) t -
      sliceLaplacian S.base.metric t (normGradSqFun (S.base.metric t) (w t)) x =
      -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (w t) x) := by
  have hb := heat_gradient_sq_evolution hg has hdb w hw ht hheat x
  let V := gradientFun (S.base.metric t) (w t) x
  have hm := metricDerivAt S hS ⟨t, hflow ht⟩ x V V
  change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 V V)) t at hm
  have he : deriv (fun r => (S.base.metric r).inner x V V) t =
      -2 * ricciTensor (S.base.metric t) x V V := by
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv
  change deriv (fun r => normGradSqFun (S.base.metric r) (w r) x) t -
    sliceLaplacian S.base.metric t (normGradSqFun (S.base.metric t) (w t)) x =
      -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (w t) x) -
        (deriv (fun r => (S.base.metric r).inner x V V) t +
          2 * ricciTensor (S.base.metric t) x V V) at hb
  rw [he] at hb
  linarith only [hb]

/-- Exact evolution of gradient energy times an even natural coordinate power. -/
theorem heat_gradient_coordinate_power_evolution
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
    deriv (fun r => normGradSqFun (S.base.metric r) (u r) x * v r x ^ (2 * n + 2)) t -
      sliceLaplacian S.base.metric t
        (fun y => normGradSqFun (S.base.metric t) (u t) y * v t y ^ (2 * n + 2)) x =
    -2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) *
        v t x ^ (2 * n + 2) -
      (2 * n + 2 : ℝ) * (2 * n + 1) * normGradSqFun (S.base.metric t) (u t) x *
        v t x ^ (2 * n) * normGradSqFun (S.base.metric t) (v t) x -
      4 * (n + 1 : ℝ) * v t x ^ (2 * n + 1) *
        (S.base.metric t).inner x
          (gradientFun (S.base.metric t) (normGradSqFun (S.base.metric t) (u t)) x)
          (gradientFun (S.base.metric t) (v t) x) := by
  let g := S.base.metric
  let Q := fun r => normGradSqFun (g r) (u r)
  have hus := smooth_slice hu ht
  have hvs := smooth_slice hv ht
  have hQs : ContMDiff I 𝓘(ℝ) ∞ (Q t) := normGradSqFun_contMDiff (g t) hus
  have hps : ContMDiff I 𝓘(ℝ) ∞ (fun y => v t y ^ (2 * n + 2)) := hvs.pow _
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (show Ioo s d ⊆ Icc a b from
      fun r hr => ⟨has.trans hr.1.le, hr.2.le.trans hdb⟩) Subset.rfl)
  have hj := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hu
  have hc : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => Q r x) (Ioo s d) :=
    hj.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun r hr => ⟨hr, mem_univ x⟩)
  have hdiff := (hc.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have hd := (hdiff.hasDerivAt.mul ((hheat_v x).pow (2 * n + 2))).deriv
  have hl := laplacian_mul_at (LeviCivita (g t)) (g t)
    (Eventually.of_forall (hQs.mdifferentiable (by simp)))
    (Eventually.of_forall (hps.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hQs x) (gradientFun_mdiffAt (g t) hps x)
  have hder : deriv (fun z : ℝ => z ^ (2 * n + 2)) =
      fun z => (2 * n + 2 : ℝ) * z ^ (2 * n + 1) := by
    funext z
    simp only [deriv_pow_field, hsub, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
  have hder' (z : ℝ) : HasDerivAt
      (fun z : ℝ => (2 * n + 2 : ℝ) * z ^ (2 * n + 1))
      ((2 * n + 2 : ℝ) * ((2 * n + 1) * z ^ (2 * n))) z := by
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using (hasDerivAt_pow (2 * n + 1) z).const_mul (2 * n + 2 : ℝ)
  have hp := laplacian_comp_at (LeviCivita (g t)) (g t)
    (phi := fun z : ℝ => z ^ (2 * n + 2))
    (fun z => (hasDerivAt_pow (2 * n + 2) z).differentiableAt)
    (show DifferentiableAt ℝ (deriv (fun z : ℝ => z ^ (2 * n + 2))) (v t x) from
      hder ▸ (hder' (v t x)).differentiableAt)
    (Eventually.of_forall (hvs.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hvs x)
  rw [hder, (hder' (v t x)).deriv] at hp
  have hgp := gradientFun_pow (g t) (2 * n + 1)
    (hvs.mdifferentiableAt (by simp) (x := x))
  have he := gradient_sq_evolution S hS hg has hdb hflow u hu ht hheat_u x
  change deriv (fun r => Q r x * v r x ^ (2 * n + 2)) t -
    laplacian (LeviCivita (g t)) (g t) (fun y => Q t y * v t y ^ (2 * n + 2)) x = _
  change deriv (fun r => Q r x * v r x ^ (2 * n + 2)) t = _ at hd
  simp only [Pi.pow_apply] at hd
  simp only [Nat.add_assoc, Nat.reduceAdd] at hgp
  rw [hd, hl, hp, hgp, map_smul, smul_eq_mul]
  simp only [hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change deriv (fun r => Q r x) t -
    laplacian (LeviCivita (g t)) (g t) (Q t) x = _ at he
  change _ = -2 * normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) *
    v t x ^ (2 * n + 2) -
    (2 * n + 2 : ℝ) * (2 * n + 1) * Q t x * v t x ^ (2 * n) *
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) -
    4 * (n + 1 : ℝ) * v t x ^ (2 * n + 1) *
      (g t).inner x (gradientFun (g t) (Q t) x) (gradientFun (g t) (v t) x)
  dsimp only [sliceLaplacian]
  linear_combination v t x ^ (2 * n + 2) * he

/-- Young bounds the mixed term and retains one full coordinate-weighted Hessian square. -/
theorem heat_gradient_coordinate_power_le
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
    deriv (fun r => normGradSqFun (S.base.metric r) (u r) x * v r x ^ (2 * n + 2)) t -
      sliceLaplacian S.base.metric t
        (fun y => normGradSqFun (S.base.metric t) (u t) y * v t y ^ (2 * n + 2)) x ≤
    -normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) *
        v t x ^ (2 * n + 2) +
      16 * (n + 1 : ℝ) ^ 2 * normGradSqFun (S.base.metric t) (u t) x *
        v t x ^ (2 * n) * normGradSqFun (S.base.metric t) (v t) x := by
  rw [heat_gradient_coordinate_power_evolution S hS hg has hdb hflow
    u v hu hv ht hheat_u hheat_v n x]
  let g := S.base.metric t
  let Q := normGradSqFun g (u t) x
  let P := normGradSqFun g (v t) x
  let H := normSq0S g x 2 (hessTensorAt g (u t) x)
  let c := g.inner x (gradientFun g (normGradSqFun g (u t)) x) (gradientFun g (v t) x)
  have hQ : 0 ≤ Q := normGradSqFun_nonneg g _ x
  have hP : 0 ≤ P := normGradSqFun_nonneg g _ x
  have hH : 0 ≤ H := normSq0S_nonneg g x 2 _
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
    (gradientFun g (normGradSqFun g (u t)) x) (gradientFun g (v t) x)
  have hkato := sqrt_normGradSq_normGradSq_le g (smooth_slice hu ht) x
  have hc : |c| ≤ 2 * Real.sqrt H * Real.sqrt Q * Real.sqrt P :=
    hcs.trans (mul_le_mul_of_nonneg_right hkato (Real.sqrt_nonneg _))
  have hy := coordinate_young hH hQ hP (show 0 ≤ (n + 1 : ℝ) by positivity) hc
    (z := v t x)
  have hw : 0 ≤ v t x ^ (2 * n) := by rw [pow_mul]; positivity
  have hweighted := mul_le_mul_of_nonneg_right hy hw
  have hneg : 0 ≤ (2 * n + 2 : ℝ) * (2 * n + 1) * Q * v t x ^ (2 * n) * P := by
    positivity
  change -2 * H * v t x ^ (2 * n + 2) -
    (2 * n + 2 : ℝ) * (2 * n + 1) * Q * v t x ^ (2 * n) * P -
    4 * (n + 1 : ℝ) * v t x ^ (2 * n + 1) * c ≤
      -H * v t x ^ (2 * n + 2) + 16 * (n + 1 : ℝ) ^ 2 * Q * v t x ^ (2 * n) * P
  rw [pow_add, pow_add, pow_one]
  nlinarith only [hweighted, hneg]

end DifferentialGeometry.PDE.RicciFlow
