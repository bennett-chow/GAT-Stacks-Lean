/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatInformation

/-! # Information evolution for an actual heat equation with potential -/
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem potential_log_hasDerivAt
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (q : M → ℝ) {t : ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (x : M) (hne : u t x ≠ 0)
    (htime : HasDerivAt (fun r => u r x)
      (laplacian (metricCov g) g (u t) x - q x * u t x) t) :
    HasDerivAt (fun r => Real.log (u r x))
      (laplacian (metricCov g) g (fun y => Real.log (u t y)) x +
        g.inner x (gradientFun g (fun y => Real.log (u t y)) x)
          (gradientFun g (fun y => Real.log (u t y)) x) - q x) t := by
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
theorem potential_log_information_evolution
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (q : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t) :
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
              (gradientFun (g t) (fun y => Real.log (u t y)) x))) -
      q x * (u t x * (g t).inner x
        (gradientFun (g t) (fun y => Real.log (u t y)) x)
        (gradientFun (g t) (fun y => Real.log (u t y)) x)) -
      2 * u t x * (g t).inner x (gradientFun (g t) q x)
        (gradientFun (g t) (fun y => Real.log (u t y)) x) := by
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
  let ft : M → ℝ := fun y => laplacian (metricCov (g t)) (g t) (ell t) y + w t y - q y
  have hlogtime (y : M) : HasDerivAt (fun r => ell r y) (ft y) t :=
    potential_log_hasDerivAt (g t) u q hu y (hpos t ht y).ne' (hheat y)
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
      (gradientFun (g t) (laplacian (metricCov (g t)) (g t) (ell t)) x +
        gradientFun (g t) (w t) x) - gradientFun (g t) q x := by
    have hh := gradientFun_sub (g t)
      (f := fun y => laplacian (metricCov (g t)) (g t) (ell t) y + w t y)
      ((hlap.add hw).mdifferentiable (by simp) x) (hq.mdifferentiable (by simp) x)
    rw [gradientFun_add (g t) (hlap.mdifferentiable (by simp) x)
      (hw.mdifferentiable (by simp) x)] at hh
    exact hh
  rw [hgradft, hgrad]
  simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  rw [(g t).symm x (gradientFun (g t) (w t) x) (gradientFun (g t) (ell t) x),
    (g t).symm x
      (gradientFun (g t) (laplacian (metricCov (g t)) (g t) (ell t)) x)
      (gradientFun (g t) (ell t) x)]
  dsimp only [ell]
  ring


end RicciFlow.Analysis.Parabolic
