/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceProductBall
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Product

/-! # Intrinsic zero-section distances for the actual smooth product metric -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
section Contracting
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem edist_le_of_differential_contracting
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hmetric : ∀ x v, h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      g.inner x v v) (x y : M) :
    riemannianEDistOf (I := J) h (f x) (f y) ≤ riemannianEDistOf (I := I) g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) J 1 (γ.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) J 1 (f ∘ γ)
    exact (hf.of_le (by simp)).comp hγ
  refine iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hd : mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1 =
      mfderiv I J f (γ t) (mfderiv (𝓡∂ 1) I γ t 1) := by
    change mfderiv (𝓡∂ 1) J (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable one_ne_zero t) 1
  change h.inner (f (γ t)) (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1)
    (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1) ≤ _
  rw [hd]
  exact hmetric (γ t) _

end Contracting
section Product
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The zero section of the genuine product metric preserves intrinsic distance. -/
theorem riemannianEDistOf_prod_same_snd
    (g : SmoothRiemannianMetric I M) (r : ℝ) (x y : M) :
    riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,r) (y,r) =
      riemannianEDistOf g x y := by
  let G := g.prod (euclideanMetric (E := ℝ))
  have hprod (z : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) z) :
      G.inner z v w = g.inner z.1 v.1 w.1 + v.2*w.2 := by
    have he := euclideanMetric_inner (E := ℝ) z.2 (show ℝ from v.2) (show ℝ from w.2)
    have hr : inner ℝ (show ℝ from v.2) (show ℝ from w.2) = v.2*w.2 := by
      simpa only [mul_comm] using Real.inner_apply (show ℝ from v.2) (show ℝ from w.2)
    exact (SmoothRiemannianMetric.prod_inner g (euclideanMetric (E := ℝ)) z v w).trans
      (congrArg (fun a : ℝ => g.inner z.1 (show E from v.1) (show E from w.1)+a) (he.trans hr))
  apply le_antisymm
  · apply edist_le_of_differential_contracting g G (fun z => (z,r))
      (contMDiff_id.prodMk contMDiff_const)
    intro z v
    have hd : mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun z : M => (z,r)) z v = (v,0) := by
      rw [mfderiv_prod_left]
      rfl
    rw [hd]
    exact le_of_eq ((hprod (z,r) (v,0) (v,0)).trans (by simp))
  · exact surfaceProduct_fst_edist_le g G hprod (x,r) (y,r)
end Product

section Identification
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The actual initial smooth product identifies its zero section isometrically
with its intrinsic factor, without assuming any distance identity for it. -/
theorem isometry_zero_section_of_pullback_product
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (hprod : Diffeomorph.pullbackMetricCross g Φ = h.prod (euclideanMetric (E := ℝ)))
    (hM : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hN : ∀ x y : N, edist x y = riemannianEDistOf h x y) :
    Isometry (fun x : N => Φ (x,0)) := by
  intro x y
  rw [hM,← edistOf_pullbackMetricCross g Φ,hprod,riemannianEDistOf_prod_same_snd,hN]
end Identification
end RicciFlow.VolumeDichotomy
