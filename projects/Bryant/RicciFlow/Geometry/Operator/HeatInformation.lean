/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatBochner
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-!
# Evolution of the scalar heat information density

For a positive heat solution, the information density is `|grad u|² / u`.
The public identity uses the actual metric derivative, canonical Levi-Civita
Laplacian, Hessian, and Ricci tensor. Its logarithmic representation is derived,
and both the Ricci and super Ricci conclusions retain the full Hessian deficit.

Time regularity is local to an open interval; spatial smoothness is needed only
at the time under consideration. No compactness, completeness, kernel producer,
or regularity at a closed time endpoint is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem heat_log_hasDerivAt
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {t : ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (x : M) (hne : u t x ≠ 0)
    (htime : HasDerivAt (fun r => u r x) (laplacian (metricCov g) g (u t) x) t) :
    HasDerivAt (fun r => Real.log (u r x))
      (laplacian (metricCov g) g (fun y => Real.log (u t y)) x +
        g.inner x (gradientFun g (fun y => Real.log (u t y)) x)
          (gradientFun g (fun y => Real.log (u t y)) x)) t := by
  have hlog : ∀ᶠ z in 𝓝 (u t x), DifferentiableAt ℝ Real.log z := by
    filter_upwards [eventually_ne_nhds hne] with z hz
    exact Real.differentiableAt_log hz
  have hlog' : DifferentiableAt ℝ (deriv Real.log) (u t x) := by
    simpa only [Real.deriv_log'] using (differentiableAt_inv (𝕜 := ℝ) hne)
  have hlap := laplacian_comp_of_eventually_differentiable
    (metricCov g) g hlog hlog' (Eventually.of_forall (hu.mdifferentiable (by simp)))
      ((gradientFun_smooth g hu).mdifferentiable (by simp) x)
  have hgrad := gradientFun_comp g (Real.differentiableAt_log hne)
    (hu.mdifferentiable (by simp) x)
  simp only [Real.deriv_log', deriv_inv] at hlap hgrad
  convert htime.log hne using 1
  rw [hlap, hgrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  ring


/-- Information density evolution under an actual metric variation `gdot = -2 Q`. -/
private theorem heat_log_information_evolution
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y) t) :
    deriv (fun r => u r x * (g r).inner x
      (gradientFun (g r) (fun y => Real.log (u r y)) x)
      (gradientFun (g r) (fun y => Real.log (u r y)) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun z => u t z * (g t).inner z
          (gradientFun (g t) (fun y => Real.log (u t y)) z)
          (gradientFun (g t) (fun y => Real.log (u t y)) z)) x =
      -2 * u t x * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
          (fun y => Real.log (u t y))
          (by
            rw [← contMDiffOn_univ]
            exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')) x) +
      2 * u t x *
        (Q (vec2 (gradientFun (g t) (fun y => Real.log (u t y)) x)
             (gradientFun (g t) (fun y => Real.log (u t y)) x)) -
          metricRicciAt (g t) x
            (vec2 (gradientFun (g t) (fun y => Real.log (u t y)) x)
              (gradientFun (g t) (fun y => Real.log (u t y)) x))) := by
  let ell : ℝ → M → ℝ := fun r y => Real.log (u r y)
  let w : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (ell r) y) (gradientFun (g r) (ell r) y)
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ell t) := by
    rw [← contMDiffOn_univ]
    exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')
  have hlF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => ell p.1 p.2) (U ×ˢ univ) :=
    hF.log (fun p hp => (hpos p.1 hp.1 p.2).ne')
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) :=
    normGradSqFun_contMDiff (g t) hl
  have hlap : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (laplacian (metricCov (g t)) (g t) (ell t)) :=
    contMDiff_laplacian_leviCivita (g t) hl
  let ft : M → ℝ := fun y => laplacian (metricCov (g t)) (g t) (ell t) y + w t y
  have hlogtime (y : M) : HasDerivAt (fun r => ell r y) (ft y) t :=
    heat_log_hasDerivAt (g t) u hu y (hpos t ht y).ne' (hheat y)
  have htime : (fun y => deriv (fun r => ell r y) t) = ft :=
    funext fun y => (hlogtime y).deriv
  have hdf (v : TangentSpace I x) :
      HasDerivAt (fun r => mvfderiv (I := I) (ell r) x v)
        (mvfderiv (I := I) ft x v) t := by
    simpa only [htime] using hasDerivAt_mvfderiv_time_of_contMDiffOn
      hU ht hlF (BoundarylessManifold.isInteriorPoint (I := I)) v
  have hevol := normGradSq_time g ell ft Q hg hdf
  change HasDerivAt (fun r => w r x)
    (2 * Q (vec2 (gradientFun (g t) (ell t) x) (gradientFun (g t) (ell t) x)) +
      2 * (g t).inner x (gradientFun (g t) ft x)
        (gradientFun (g t) (ell t) x)) t at hevol
  have hprod := (hheat x).mul hevol
  change HasDerivAt (fun r => u r x * w r x) _ t at hprod
  have hgrad : gradientFun (g t) (u t) x =
      u t x • gradientFun (g t) (ell t) x := by
    rw [show gradientFun (g t) (ell t) x =
        (u t x)⁻¹ • gradientFun (g t) (u t) x from by
      simpa only [Real.deriv_log'] using gradientFun_comp (g t)
        (Real.differentiableAt_log (hpos t ht x).ne') (hu.mdifferentiable (by simp) x)]
    rw [smul_smul, mul_inv_cancel₀ (hpos t ht x).ne', one_smul]
  change deriv (fun r => u r x * w r x) t -
    laplacian (metricCov (g t)) (g t) (fun y => u t y * w t y) x = _
  rw [hprod.deriv, laplacian_mul_at (metricCov (g t)) (g t)
    (Eventually.of_forall (hu.mdifferentiable (by simp)))
    (Eventually.of_forall (hw.mdifferentiable (by simp)))
    ((gradientFun_smooth (g t) hu).mdifferentiable (by simp) x)
    ((gradientFun_smooth (g t) hw).mdifferentiable (by simp) x)]
  have hboch := laplacian_gradient_norm_sq_eq (g t) hl x
  change laplacian (metricCov (g t)) (g t) (w t) x = _ at hboch
  rw [hboch]
  have hgradft : gradientFun (g t) ft x =
      gradientFun (g t) (laplacian (metricCov (g t)) (g t) (ell t)) x +
        gradientFun (g t) (w t) x :=
    gradientFun_add (g t) (hlap.mdifferentiable (by simp) x)
      (hw.mdifferentiable (by simp) x)
  rw [hgradft, hgrad]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [(g t).symm x (gradientFun (g t) (w t) x) (gradientFun (g t) (ell t) x),
    (g t).symm x
      (gradientFun (g t) (laplacian (metricCov (g t)) (g t) (ell t)) x)
      (gradientFun (g t) (ell t) x)]
  dsimp only [ell]
  ring

omit [I.Boundaryless] [T2Space M] in
/-- The quotient and weighted-logarithmic forms of the scalar information density agree. -/
theorem norm_gradient_sq_div_eq_mul_log
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hne : f x ≠ 0) :
    g.inner x (gradientFun g f x) (gradientFun g f x) / f x =
      f x * g.inner x (gradientFun g (fun y => Real.log (f y)) x)
        (gradientFun g (fun y => Real.log (f y)) x) := by
  rw [gradientFun_comp g (Real.differentiableAt_log hne) hf]
  simp only [Real.deriv_log', map_smul, smul_apply, smul_eq_mul]
  field_simp

/-- Information density evolution under an actual metric variation `gdot = -2 Q`. -/
theorem heat_information_evolution
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) t -
      laplacian (metricCov (g t)) (g t)
        (fun z => (g t).inner z (gradientFun (g t) (u t) z)
          (gradientFun (g t) (u t) z) / u t z) x =
      -2 * u t x * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
          (fun y => Real.log (u t y))
          (by
            rw [← contMDiffOn_univ]
            exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')) x) +
      2 * u t x *
        (Q (vec2 (gradientFun (g t) (fun y => Real.log (u t y)) x)
             (gradientFun (g t) (fun y => Real.log (u t y)) x)) -
          metricRicciAt (g t) x
            (vec2 (gradientFun (g t) (fun y => Real.log (u t y)) x)
              (gradientFun (g t) (fun y => Real.log (u t y)) x))) := by
  have hid (r : ℝ) (hr : r ∈ U) (y : M) :
      (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y) / u r y =
        u r y * (g r).inner y (gradientFun (g r) (fun z => Real.log (u r z)) y)
          (gradientFun (g r) (fun z => Real.log (u r z)) y) := by
    apply norm_gradient_sq_div_eq_mul_log (g r) _ (hpos r hr y).ne'
    exact ((hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hr, mem_univ y⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by norm_num)
  have hd : (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) =ᶠ[𝓝 t]
      (fun r => u r x * (g r).inner x
        (gradientFun (g r) (fun y => Real.log (u r y)) x)
        (gradientFun (g r) (fun y => Real.log (u r y)) x)) := by
    filter_upwards [hU.mem_nhds ht] with r hr
    exact hid r hr x
  rw [hd.deriv_eq, funext (hid t ht)]
  exact heat_log_information_evolution hU ht g hF hu hpos x Q hg hheat

/-- The information density identity on a Ricci flow. -/
theorem heat_information_evolution_ricci
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y) (x : M)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) t -
      laplacian (metricCov (g t)) (g t)
        (fun z => (g t).inner z (gradientFun (g t) (u t) z)
          (gradientFun (g t) (u t) z) / u t z) x =
      -2 * u t x * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
          (fun y => Real.log (u t y))
          (by
            rw [← contMDiffOn_univ]
            exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')) x) := by
  simpa only [sub_self, mul_zero, add_zero] using
    heat_information_evolution hU ht g hF hu hpos x (metricRicciAt (g t) x) hg hheat

/-- A super Ricci variation gives the information density inequality with full Hessian deficit. -/
theorem heat_information_evolution_le
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hQ : ∀ v : TangentSpace I x, Q (vec2 v v) ≤ metricRicciAt (g t) x (vec2 v v))
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) t -
      laplacian (metricCov (g t)) (g t)
        (fun z => (g t).inner z (gradientFun (g t) (u t) z)
          (gradientFun (g t) (u t) z) / u t z) x ≤
      -2 * u t x * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
          (fun y => Real.log (u t y))
          (by
            rw [← contMDiffOn_univ]
            exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')) x) := by
  rw [heat_information_evolution hU ht g hF hu hpos x Q hg hheat]
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos
    (le_of_lt (mul_pos (by norm_num) (hpos t ht x)))
    (sub_nonpos.mpr (hQ (gradientFun (g t) (fun y => Real.log (u t y)) x)))

end DifferentialGeometry.Geometry.Operator
