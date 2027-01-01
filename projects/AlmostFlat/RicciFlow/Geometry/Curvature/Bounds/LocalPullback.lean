/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-! # Curvature bounds for a metric agreeing locally with a pullback

The source metric is an actual smooth metric on its ambient manifold. It need
only agree with the pullback on an open set, as happens for a complete extension
of an exponential-chart metric. No global injectivity of the map is required.
-/

noncomputable section
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

set_option backward.isDefEq.respectTransparency false in
/-- The curvature identity on an open local-isometry domain, retaining the
ambient source metric and the actual map differential. -/
theorem metricRm04StandardAt_of_local_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      g.inner y v w = h.inner (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    {x : M} (hx : x ∈ U) (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x a b c d =
      metricRm04StandardAt h (f x) (mfderiv I J f x a) (mfderiv I J f x b)
        (mfderiv I J f x c) (mfderiv I J f x d) := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := hf ⟨x, hx⟩
  let W : Opens M := ⟨U ∩ Φ.source, hU.inter Φ.open_source⟩
  have hd (y : M) (hy : y ∈ Φ.source) : mfderiv I J f y = mfderiv I J Φ y :=
    (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) hΦ).mfderiv_eq
  have hm (y : W) (v w : TangentSpace I y) :
      g.inner y.val v w = h.inner (Φ y.val) (mfderiv I J Φ y.val v) (mfderiv I J Φ y.val w) := by
    rw [hmetric y.val y.property.1, hΦ y.property.2, hd y.val y.property.2]
  have hc := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction Φ W
    (fun _ hy => hy.2) g h hm (⟨x, hx, hxΦ⟩ : W) a b c d
  rw [hd x hxΦ, hΦ hxΦ]
  exact hc

open Riemannian
variable [I.Boundaryless] [J.Boundaryless]
/-- Sectional curvature is preserved on the local pullback domain, including
the convention on dependent two-plane representatives. -/
theorem sectionalCurvature_of_local_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      g.inner y v w = h.inner (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    {x : M} (hx : x ∈ U) (v w : TangentSpace I x) :
    sectionalCurvature g x v w =
      sectionalCurvature h (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_div,
    sectionalCurvature_eq_metricRm04StandardAt_div,
    metricRm04StandardAt_of_local_pullback g h f hU hf hmetric hx]
  simp only [hmetric x hx]

/-- A genuine sectional bound transfers to the ambient source metric wherever
it agrees with the local pullback. -/
theorem abs_sectionalCurvature_le_of_local_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      g.inner y v w = h.inner (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    {x : M} (hx : x ∈ U) {K : ℝ}
    (hsec : ∀ v w : TangentSpace J (f x), LinearIndependent ℝ ![v, w] →
      |sectionalCurvature h (f x) v w| ≤ K)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    |sectionalCurvature g x v w| ≤ K := by
  have hinj : Function.Injective (mfderiv I J f x) := by
    intro z t hzt
    by_contra hne
    have hz : z - t ≠ 0 := sub_ne_zero.mpr hne
    have hp := g.pos x (z - t) hz
    rw [hmetric x hx, map_sub, hzt, sub_self, map_zero] at hp
    exact lt_irrefl 0 hp
  have hi := hvw.map' (mfderiv I J f x).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  rw [sectionalCurvature_of_local_pullback g h f hU hf hmetric hx]
  apply hsec
  convert hi using 1
  ext i
  fin_cases i <;> rfl

end DifferentialGeometry.Geometry.Curvature
