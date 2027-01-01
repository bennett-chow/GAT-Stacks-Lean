/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatAction
import DifferentialGeometry.Geometry.Comparison.Splitting.AffineFlowIsometry
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # The native affine gradient flow gives the translation removing a parallel drift

Use Qin's globally defined affine-gradient geodesics and their metric-preserving
differential. Compact support of the directional derivative follows by restriction
to a neighborhood on which the original test vanishes.
-/
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Analysis.Calculus
open scoped Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
noncomputable section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A scaled unit parallel gradient acts by isometries and commutes with the Laplacian. -/
theorem exists_heatTranslation_of_unit_affine_potential
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hG : IsMetricNorm (I := I) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hU : ∀ x, g.inner x (gradientFun g b x) (gradientFun g b x) = 1)
    (hH : ∀ x, hessFun g b x = 0) (k : ℝ) :
    ∃ A : HeatTranslation (ContMDiff I 𝓘(ℝ, ℝ) ∞) (laplacian (LeviCivita g) g)
      (fun φ x => k * g.inner x (gradientFun g b x) (gradientFun g φ x)),
      ∀ a x y, riemannianEDistOf g (A.map a x) (A.map a y) = riemannianEDistOf g x y := by
  let γ := affineGradientFlow g hG b
  let Φ := fun t => affineGradientFlowDiffeomorph g hG hb hU hH (k * t)
  let T := fun t => (Φ t).toHomeomorph
  let V := fun (φ : M → ℝ) x => k * g.inner x (gradientFun g b x) (gradientFun g φ x)
  have hzero (x : M) : T 0 x = x := by
    change γ x (k * 0) = x
    rw [mul_zero]
    exact affineGradientFlow_zero g hG b x
  have hcont : Continuous (fun p : ℝ × M => T p.1 p.2) :=
    (affineGradientFlow_contMDiff g hG hb hU hH).continuous.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hdir (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (t : ℝ) (x : M) :
      HasDerivAt (fun a => φ (T a x)) (V φ (T t x)) t := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ x) :=
      intrinsicGeodesic_contMDiff g hG x (gradientFun g b x)
    have hraw (s : ℝ) : HasDerivAt (fun z => φ (γ x z))
        (g.inner (γ x s) (gradientFun g b (γ x s)) (gradientFun g φ (γ x s))) s := by
      have hd := deriv_comp_mfderiv_along I φ (γ x) s (hφ.mdifferentiable (by simp) _)
        (hc.mdifferentiable (by simp) s)
      change deriv (fun z => φ (γ x z)) s = mvfderiv I φ (γ x s) (mfderiv 𝓘(ℝ, ℝ) I (γ x) s 1)
        at hd
      rw [show mfderiv 𝓘(ℝ, ℝ) I (γ x) s 1 = _ from affineGradientFlow_velocity g hG hb hU hH x s,
        ← inner_gradientFun g φ, g.symm] at hd
      rw [← hd]
      exact ((contMDiff_iff_contDiff.mp (hφ.comp hc)).differentiable (by simp) s).hasDerivAt
    have hh := (hraw (k * t)).comp t (hasDerivAt_const_mul k)
    let m := g.inner (γ x (k * t)) (gradientFun g b (γ x (k * t)))
      (gradientFun g φ (γ x (k * t)))
    change HasDerivAt (fun a => φ (γ x (k * a))) (k * m) t
    rw [mul_comm k m]
    exact hh
  have hdirC (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (V φ) := by
    exact contMDiff_const.mul (contMDiff_g_inner_of_smooth_sections g
      (gradG g ⟨b, hb⟩) (gradG g ⟨φ, hφ⟩))
  have hK (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφK : HasCompactSupport φ) :
      HasCompactSupport (V φ) := by
    apply HasCompactSupport.intro' hφK (isClosed_tsupport φ)
    intro x hx
    have hh := hdir φ hφ 0 x
    rw [hzero] at hh
    have he : (fun a => φ (T a x)) =ᶠ[𝓝 0] fun _ => 0 := by
      have hc : Continuous (fun a => T a x) := hcont.comp (continuous_id.prodMk continuous_const)
      have hct : Tendsto (fun a => T a x) (𝓝 0) (𝓝 x) := by
        simpa only [hzero] using (hc.continuousAt (x := 0)).tendsto
      exact (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto hct
    exact hh.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  have hmet (a : ℝ) : Diffeomorph.pullbackMetricCross g (Φ a) = g := by
    apply SmoothRiemannianMetric.ext_inner
    exact fun x v w => (Diffeomorph.pullbackMetricCross_inner g (Φ a) x v w).trans
      (affineGradientFlow_preserves_metric g hG hb hU hH x v w _)
  refine ⟨⟨T, hcont, hzero, ?_, ?_, fun a φ hφ => hφ.comp (Φ a).contMDiff_toFun,
    hdir, hdirC, hK, ?_⟩, ?_⟩
  · intro a b' x
    change γ (γ x (k * b')) (k * a) = γ x (k * (a + b'))
    rw [mul_add]
    exact (affineGradientFlow_add g hG hb hU hH _ _ _).symm
  · intro a
    ext x
    change γ x (-(k * a)) = γ x (k * -a)
    rw [mul_neg]
  · intro a φ hφ x
    have H := laplacian_pullbackCross g (Φ a) ((hφ ((Φ a) x)).of_le (by simp : 2 ≤ ∞))
    rw [hmet] at H
    exact H
  intro a x y
  have hd (p q : M) : riemannianEDistOf g p q = edist p q :=
    (riemannianEDistOf_eq_riemannianEDist (I := I) g hG p q).trans
      (IsRiemannianManifold.out (I := I) p q).symm
  rw [hd, hd]
  exact affineGradientFlow_isometry g hG hb hU hH (k * a) x y

end
end BryantBlueprint.SphericalEnd
