/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.PotentialHeight
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.CompleteNormalFlow
import DifferentialGeometry.Analysis.ODE.Flow.Complete

/-! # A single end gives connected high potential levels

The normalized gradient transports the exterior onto each high level. If
there is a basis of connected sets at infinity, a connected distant exterior
retracts onto each sufficiently high level. This supplies the connectedness
step of Law's Corollary 2.7.
-/

noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE
namespace BryantBlueprint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- There is one complete smooth field agreeing with the normalized gradient on
the regular exterior. It changes the potential from one prescribed superlevel
height to another in exactly their signed difference in time. -/
theorem exists_normalFlow_on_superlevel
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a : ℝ}
    (hgrad : ∀ x, a < f x → 1 / 2 ≤ normGradSqFun g f x) :
    ∃ (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
      (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X),
      (∀ x, a < f x → X x = Gradient.normalizedGradient g f x) ∧
      ∀ y, a < f y → ∀ b, a < b → f (curveAt X hcomplete y (b - f y)) = b := by
  obtain ⟨X,hXN,_,hcomplete⟩ := exists_complete_normalizedGradient_extension g hg f hf
  have hX (x : M) (hx : a < f x) := hXN x (hgrad x hx)
  refine ⟨X,hcomplete,hX,?_⟩
  have hunit (x : M) (hx : a < f x) : mfderiv I 𝓘(ℝ) f x (X x) = (1 : ℝ) := by
    rw [hX x hx]
    apply Gradient.mfderiv_normalizedGradient
    intro hz
    have hz' : normGradSqFun g f x = 0 := normGradSqFun_eq_zero_iff.mpr hz
    linarith [hgrad x hx]
  intro y hy b hb
  have hγ := curveAt_integralCurve X hcomplete y
  have hz : curveAt X hcomplete y 0 = y := curveAt_zero _ _ _
  have h := integralCurve_height_eq_add (hf.mdifferentiable (by simp)) hunit hγ
    (by rwa [hz]) (t := b - f y) (by rw [hz]; linarith)
  simpa only [hz,add_sub_cancel] using h

/-- Connectedness at infinity and a lower bound for the gradient away from a
sublevel set imply that all sufficiently high potential fibers are preconnected.
Here connectedness at infinity is the existence of a basis of preconnected
sets for the cocompact filter. -/
theorem eventually_isPreconnected_level_of_connected_at_infinity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfEnd : Tendsto f (cocompact M) atTop)
    {a : ℝ} (hgrad : ∀ x, a < f x → 1 / 2 ≤ normGradSqFun g f x)
    (hone : ∀ U ∈ cocompact M, ∃ V ∈ cocompact M, V ⊆ U ∧ IsPreconnected V) :
    ∀ᶠ c : ℝ in atTop, IsPreconnected {x : M | f x = c} := by
  obtain ⟨X,hcomplete,_,hmove⟩ := exists_normalFlow_on_superlevel g hg f hf hgrad
  obtain ⟨V,hV,hsub,hVconn⟩ := hone {x | a < f x} (hfEnd.eventually_gt_atTop a)
  obtain ⟨K,hK,hKV⟩ := mem_cocompact.mp hV
  obtain ⟨b,hb⟩ := hK.bddAbove_image hf.continuous.continuousOn
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b] with c hac hbc
  let B (y : M) := curveAt X hcomplete y (c - f y)
  have hB : Continuous B := (contMDiff_curveAt X X.contMDiff hcomplete).continuous.comp
    ((continuous_const.sub hf.continuous).prodMk continuous_id)
  have hr : B '' V = {x | f x = c} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hmove y (hsub hy) c hac
    · intro hx
      change f x = c at hx
      have hxV : x ∈ V := by
        apply hKV
        intro hxK
        have := hb (mem_image_of_mem f hxK)
        linarith
      refine ⟨x,hxV,?_⟩
      change curveAt X hcomplete x (c - f x) = x
      rw [hx, sub_self, curveAt_zero]
  rw [← hr]
  exact hVconn.image B hB.continuousOn

end BryantBlueprint
