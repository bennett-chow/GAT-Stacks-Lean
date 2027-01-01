/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSliceRadiusLipschitz
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # The original radius at moving comparison points

Convergent coordinates and their fixed limit represent points at vanishing
physical distance on the original rows. Thus replacing a fixed chart
coordinate by convergent ones preserves the radius limsup, even when it
is infinite. This permits changes of chart on a common physical overlap.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Topology Manifold ENNReal ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Converging coordinates on a fixed precompact comparison patch give
vanishing distance between their actual images and the images of the limit. -/
theorem RegularSliceComparison.tendsto_edist_of_moving_coordinate
    {g : SmoothRiemannianMetric (𝓡 d) M} {p : M}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set M → ℝ}
    (c : RegularSliceComparison g p G ν m) (U : Opens c.domain)
    (hc : IsCompact (closure (U : Set c.domain))) (x : U) (z : ℕ → U)
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => riemannianEDistOf (G (c.seq i)) (c.embed i x.val) (c.embed i (z i).val))
      atTop (𝓝 0) := by
  let a := (g.restrictOpen c.domain).restrictOpen U
  have limit : Tendsto (fun i => riemannianEDistOf a x (z i)) atTop (𝓝 0) := by
    have h := (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist a x).tendsto x
    have hd := h.comp hz
    change Tendsto (fun i => riemannianEDistOf a x (z i)) atTop (𝓝 (riemannianEDistOf a x x)) at hd
    simpa only [riemannianEDistOf_self] using hd
  have upper := ENNReal.Tendsto.const_mul limit (Or.inr (by simp : ENNReal.ofReal 2 ≠ ⊤))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds (by simpa only [mul_zero] using upper) (.of_forall fun _ => bot_le)
  filter_upwards [c.eventually_edist_le_on_precompact U hc (by norm_num : (1 : ℝ) < 2)]
    with i hi using hi x (z i)

/-- Two original representatives at the same physical time and at vanishing
slice distance give the same limsup of their physical curvature radii. -/
theorem ClosedNoncollapsedLimitPresentation.original_radius_limsup_eq_of_edist_zero
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space N] [ConnectedSpace N]
    [CompactSpace N] {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (σ : ℕ → ℕ) (t : ℕ → ℝ) (x y : ℕ → N)
    (near : Tendsto (fun i => riemannianEDistOf (P.metric (σ i) (t i)) (x i) (y i)) atTop (𝓝 0)) :
    let S i := toSolutionOn (P.metric (σ i)) (closedPoleSlab (P.depth (σ i)) h hh)
    limsup (fun i => curvatureRadius (S i) (x i) (t i)) atTop =
      limsup (fun i => curvatureRadius (S i) (y i) (t i)) atTop := by
  intro S
  have cmp (a b : ℕ → N)
      (hD : Tendsto (fun i => riemannianEDistOf (P.metric (σ i) (t i)) (a i) (b i))
        atTop (𝓝 0)) :
      limsup (fun i => curvatureRadius (S i) (a i) (t i)) atTop ≤
        limsup (fun i => curvatureRadius (S i) (b i) (t i)) atTop := by
    rw [← ENNReal.limsup_add_of_right_tendsto_zero hD (fun i => curvatureRadius (S i) (b i) (t i))]
    exact limsup_le_limsup (.of_forall fun i =>
      curvatureRadius_le_add_riemannianEDistOf (S i) (a i) (b i) (t i))
  apply le_antisymm (cmp x y near) (cmp y x ?_)
  simpa only [riemannianEDistOf_comm _ (y _) (x _)] using near

/-- The same maps which transfer the compact heat masses may be evaluated
at moving coordinates without changing the limiting original radius. -/
theorem ClosedNoncollapsedLimitPresentation.original_chart_radius_limsup_at_moving_coordinates
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space N] [ConnectedSpace N]
    [CompactSpace N] {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (s : ℝ) {g : SmoothRiemannianMetric (𝓡 d) M} {p : M} {m : Set M → ℝ}
    (c : RegularSliceComparison g p (fun i => P.metric i s) (P.sliceKernel s) m)
    (U : Opens c.domain) (hc : IsCompact (closure (U : Set c.domain)))
    (x : U) (z : ℕ → U) (hz : Tendsto z atTop (𝓝 x)) :
    let S i := toSolutionOn (P.metric (c.seq i)) (closedPoleSlab (P.depth (c.seq i)) h hh)
    limsup (fun i => curvatureRadius (S i) (c.embed i x.val) s) atTop =
      limsup (fun i => curvatureRadius (S i) (c.embed i (z i).val) s) atTop :=
  P.original_radius_limsup_eq_of_edist_zero c.seq (fun _ => s) _ _
    (c.tendsto_edist_of_moving_coordinate U hc x z hz)

end RicciFlow.VolumeDichotomy
