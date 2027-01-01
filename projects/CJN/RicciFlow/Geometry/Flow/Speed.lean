/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! A global bound for the actual vector field controls the Riemannian
travel distance of its complete flow and proves buffered ball containment. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A global bound on the actual field speed controls the Riemannian
travel distance of its complete autonomous flow at all times. -/
theorem riemannianEDistOf_curveAt_le
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    (x : M) (s t : ℝ) :
    riemannianEDistOf g (curveAt (fun y => X y) hc x s)
      (curveAt (fun y => X y) hc x t) ≤ ENNReal.ofReal (L * |t - s|) := by
  let γ := fun u => curveAt (fun y => X y) hc x u
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (contMDiff_curveAt (fun y => X y) X.contMDiff hc).comp
      (contMDiff_id.prodMk contMDiff_const)
  have hspeed (u : ℝ) : Real.sqrt (g.inner (γ u)
      (mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ))) ≤ L := by
    have hv := (curveAt_integralCurve (fun y => X y) hc x u).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) I γ u = (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ u)) at hv
    rw [hv]
    change Real.sqrt (g.inner (γ u)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ u))) (1 : ℝ))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ u))) (1 : ℝ))) ≤ L
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      using hbound (γ u)
  have hord (a b : ℝ) (hab : a ≤ b) :
      riemannianEDistOf g (γ a) (γ b) ≤ ENNReal.ofReal (L * (b - a)) := by
    have h := Geometry.riemannianEDistOf_le_of_curve_speed_bound g hab
      (hsmooth.of_le (by simp)).contMDiffOn (fun u _ => hspeed u)
    rwa [← ENNReal.ofReal_mul hL] at h
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hord s t hst
  · rw [riemannianEDistOf_comm]
    simpa only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using hord t s hts

/-- The speed estimate gives a buffered ball containment for the actual
flow; no trajectory-containment hypothesis is assumed. -/
theorem curveAt_mem_riemannianBallOf
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    {o x : M} {r R t : ℝ} (hx : x ∈ riemannianBallOf g o r)
    (ht : L * |t| ≤ R - r) :
    curveAt (fun y => X y) hc x t ∈ riemannianBallOf g o R := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx)
  have hd := riemannianEDistOf_curveAt_le g X hc hL hbound x 0 t
  rw [curveAt_zero, sub_zero] at hd
  have hRr : 0 ≤ R - r := (mul_nonneg hL (abs_nonneg t)).trans ht
  change riemannianEDistOf g o _ < ENNReal.ofReal R
  calc
    _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x
        (curveAt (fun y => X y) hc x t) := riemannianEDistOf_triangle g _ _ _
    _ < ENNReal.ofReal r + ENNReal.ofReal (R - r) :=
      ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hx
        (hd.trans (ENNReal.ofReal_le_ofReal ht))
    _ = _ := by rw [← ENNReal.ofReal_add hr.le hRr, add_sub_cancel]
end DifferentialGeometry.Analysis.ODE
