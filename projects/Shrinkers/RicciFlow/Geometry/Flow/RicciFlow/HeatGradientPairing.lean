/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Operator.Gradient.Polarization
import RicciFlow.Geometry.Operator.Hessian.Linearity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Heat-gradient pairing evolution under Ricci flow

Polarization of the scalar Bochner identity, with the actual Ricci-flow
metric derivative, gives the mixed Hessian residual. Its absolute value
is bounded by the two Hessian squares. These are the pointwise inputs in
Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`, the proof
of `eq_nabyinabyj_p` at alpha = 0. Compare Chow et al., Part IV, MSM293,
Chapter 6, `eq: grad est unif heat RF`, polarized in the two heat solutions.

Only smoothness on the original open time band is used. No compactness,
conjugate kernel, entropy bound, or extension beyond that band is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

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

/-- The mixed Bochner identity for two actual heat solutions at an interior
time of their original smooth band, with the Ricci-flow curvature terms cancelled. -/
theorem heat_gradient_pairing_evolution
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (hheat_v : ∀ x, HasDerivAt (fun r => v r x) (sliceLaplacian S.base.metric t (v t) x) t)
    (x : M) :
    deriv (fun r => (S.base.metric r).inner x
        (gradientFun (S.base.metric r) (u r) x) (gradientFun (S.base.metric r) (v r) x)) t -
      sliceLaplacian S.base.metric t (fun y => (S.base.metric t).inner y
        (gradientFun (S.base.metric t) (u t) y) (gradientFun (S.base.metric t) (v t) y)) x =
      -2 * inner0S (S.base.metric t) x 2
        (hessTensorAt (S.base.metric t) (u t) x) (hessTensorAt (S.base.metric t) (v t) x) := by
  let g := S.base.metric
  let up := fun r y => u r y + v r y
  let um := fun r y => u r y - v r y
  let Gp := fun r => normGradSqFun (g r) (up r)
  let Gm := fun r => normGradSqFun (g r) (um r)
  let P := fun r y => (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (v r) y)
  have hus := smooth_slice hu ht
  have hvs := smooth_slice hv ht
  have hups : ContMDiff I 𝓘(ℝ) ∞ (up t) := hus.add hvs
  have hums : ContMDiff I 𝓘(ℝ) ∞ (um t) := hus.sub hvs
  have hhp (y : M) : HasDerivAt (fun r => up r y) (sliceLaplacian g t (up t) y) t := by
    have hl := laplacian_add_at (LeviCivita (g t)) (g t)
      (Eventually.of_forall (hus.mdifferentiable (by simp)))
      (Eventually.of_forall (hvs.mdifferentiable (by simp)))
      (gradientFun_mdiffAt (g t) hus y) (gradientFun_mdiffAt (g t) hvs y)
    exact ((hheat_u y).add (hheat_v y)).congr_deriv hl.symm
  have hhm (y : M) : HasDerivAt (fun r => um r y) (sliceLaplacian g t (um t) y) t := by
    have hl := laplacian_sub (LeviCivita (g t)) (g t)
      (hus.mdifferentiable (by simp)) (hvs.mdifferentiable (by simp))
      (gradientFun_mdiffAt (g t) hus y) (gradientFun_mdiffAt (g t) hvs y)
    exact ((hheat_u y).sub (hheat_v y)).congr_deriv hl.symm
  have hep := gradient_sq_evolution S hS hg has hdb hflow up (hu.add hv) ht hhp x
  have hem := gradient_sq_evolution S hS hg has hdb hflow um (hu.sub hv) ht hhm x
  have hpol (r : ℝ) (hr : r ∈ Ioo s d) (y : M) :
      P r y = (1 / 4 : ℝ) * (Gp r y - Gm r y) := by
    have hp := four_mul_inner_gradient_eq_normGradSq_add_sub (g r)
      ((smooth_slice hu hr).mdifferentiableAt (by simp) (x := y))
      ((smooth_slice hv hr).mdifferentiableAt (by simp) (x := y))
    change 4 * P r y = Gp r y - Gm r y at hp
    linarith only [hp]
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
  have hdt := ((hdiff up (hu.add hv)).hasDerivAt.sub
    (hdiff um (hu.sub hv)).hasDerivAt).const_mul (1 / 4 : ℝ)
  have hd : deriv (fun r => P r x) t =
      (1 / 4 : ℝ) * (deriv (fun r => Gp r x) t - deriv (fun r => Gm r x) t) := by
    have heq : (fun r => P r x) =ᶠ[𝓝 t] (fun r => (1 / 4 : ℝ) * (Gp r x - Gm r x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact hpol r hr x
    exact (hdt.congr_of_eventuallyEq heq).deriv
  have hGps : ContMDiff I 𝓘(ℝ) ∞ (Gp t) := normGradSqFun_contMDiff (g t) hups
  have hGms : ContMDiff I 𝓘(ℝ) ∞ (Gm t) := normGradSqFun_contMDiff (g t) hums
  have hDs := hGps.sub hGms
  have hl : sliceLaplacian g t (P t) x =
      (1 / 4 : ℝ) * (sliceLaplacian g t (Gp t) x - sliceLaplacian g t (Gm t) x) := by
    have heq : P t = (1 / 4 : ℝ) • (fun y => Gp t y - Gm t y) := by
      funext y
      exact hpol t ht y
    rw [heq]
    change laplacian (LeviCivita (g t)) (g t)
      ((1 / 4 : ℝ) • (fun y => Gp t y - Gm t y)) x = _
    rw [laplacian_const_smul _ _ _ (hDs.mdifferentiable (by simp))
      (gradientFun_mdiffAt (g t) hDs x),
      laplacian_sub _ _ (hGps.mdifferentiable (by simp)) (hGms.mdifferentiable (by simp))
        (gradientFun_mdiffAt (g t) hGps x) (gradientFun_mdiffAt (g t) hGms x)]
    rfl
  change deriv (fun r => P r x) t - sliceLaplacian g t (P t) x = _
  rw [hd, hl]
  change deriv (fun r => Gp r x) t - sliceLaplacian g t (Gp t) x = _ at hep
  change deriv (fun r => Gm r x) t - sliceLaplacian g t (Gm t) x = _ at hem
  dsimp only [up] at hep
  dsimp only [um] at hem
  rw [hessTensorAt_add (g t) hus hvs, normSq0S_add] at hep
  rw [hessTensorAt_sub (g t) hus hvs, normSq0S_sub] at hem
  linarith only [hep, hem]

/-- The absolute mixed heat-gradient residual is bounded by the sum of the
two actual squared Hessian norms, with no curvature or entropy bound. -/
theorem heat_gradient_pairing_residual_abs_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdb : d ≤ b) (hflow : Ioo s d ⊆ J.regular)
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d)
    (hheat_u : ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x) t)
    (hheat_v : ∀ x, HasDerivAt (fun r => v r x) (sliceLaplacian S.base.metric t (v t) x) t)
    (x : M) :
    |deriv (fun r => (S.base.metric r).inner x
        (gradientFun (S.base.metric r) (u r) x) (gradientFun (S.base.metric r) (v r) x)) t -
      sliceLaplacian S.base.metric t (fun y => (S.base.metric t).inner y
        (gradientFun (S.base.metric t) (u t) y) (gradientFun (S.base.metric t) (v t) y)) x| ≤
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x) +
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (v t) x) := by
  rw [heat_gradient_pairing_evolution S hS hg has hdb hflow u v hu hv ht hheat_u hheat_v x]
  have hp := two_inner0S_le (S.base.metric t) x 2
    (hessTensorAt (S.base.metric t) (u t) x) (hessTensorAt (S.base.metric t) (v t) x)
  have hm := neg_two_inner0S_le (S.base.metric t) x 2
    (hessTensorAt (S.base.metric t) (u t) x) (hessTensorAt (S.base.metric t) (v t) x)
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩

end DifferentialGeometry.PDE.RicciFlow
