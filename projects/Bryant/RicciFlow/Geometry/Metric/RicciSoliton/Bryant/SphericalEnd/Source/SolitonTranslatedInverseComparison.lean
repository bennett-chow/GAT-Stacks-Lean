/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownStage
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # The inverse physical comparison is controlled on the interior steady ball -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace BryantBlueprint.SteadyTranslation
universe u
variable {E H : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]

/-- A forward comparison, controlled on a compact ambient source ball, gives actual
inverse metric estimates on an entire target ball. In particular no a priori bound
on the distance of the inverse labels from the source mark is needed. -/
theorem inverse_comparison_on_ball (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (F : PartialDiffeomorph I I M N ∞) (O : M)
    {R ε : ℝ} (hR : 0 < R) (hε : ε ≤ 1 / 2) {k : ℕ}
    (hc : IsCompact (riemannianClosedBallOf g O R))
    (hs : riemannianClosedBallOf g O R ⊆ F.source)
    (A : MapMetricApproximationOn (riemannianClosedBallOf g O R) ε k F g h) :
    ∀ y ∈ riemannianBallOf h (F O) (R/2), y ∈ F.target ∧
      F.symm y ∈ riemannianClosedBallOf g O R ∧
      ∀ v : TangentSpace I y,
        let w := mfderiv I I (F.symm : N → M) y v
        (1-ε) * g.inner (F.symm y) w w ≤ h.inner y v v ∧
          h.inner y v v ≤ (1+ε) * g.inner (F.symm y) w w := by
  have hforward (x : M) (hx : x ∈ riemannianClosedBallOf g O R) (v : TangentSpace I x) :
      let w := mfderiv I I (F : M → N) x v
      (1-ε) * g.inner x v v ≤ h.inner (F x) w w ∧
        h.inner (F x) w w ≤ (1+ε) * g.inner x v v := by
    have hh := tensor_apply_bounds_of_metricTensorErrorNorm_le A.pullback g (A.c0_small x hx) v
    simpa only [A.pullback_apply x hx] using hh
  have hcap := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower g h F O hR
    (show 0 < (2 : ℝ) by norm_num) hc hs (fun x hx v => by
      have hh := (hforward x hx v).1
      have hn := metric_inner_self_nonneg g x v
      nlinarith only [hh,hn,mul_nonneg (sub_nonneg.mpr hε) hn])
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hcap hy
  have hyt : y ∈ F.target := hxy ▸ F.map_source' (hs hx)
  have hrev : F.symm y = x := hxy ▸ F.left_inv' (hs hx)
  refine ⟨hyt,hrev ▸ hx,?_⟩
  intro v
  let w := mfderiv I I (F.symm : N → M) y v
  have hev : ((F : M → N) ∘ (F.symm : N → M)) =ᶠ[𝓝 y] id := by
    filter_upwards [F.open_target.mem_nhds hyt] with z hz
    exact F.right_inv' hz
  have hd : mfderiv I I (F : M → N) (F.symm y) w = v := by
    rw [← mfderiv_comp_apply y
      ((F.contMDiffOn_toFun _ (hs (hrev ▸ hx))).contMDiffAt
        (F.open_source.mem_nhds (hs (hrev ▸ hx)))
        |>.mdifferentiableAt (by simp))
      ((F.symm.contMDiffOn_toFun _ hyt).contMDiffAt (F.open_target.mem_nhds hyt)
        |>.mdifferentiableAt (by simp)),hev.mfderiv_eq,mfderiv_id]
    rfl
  have hh := hforward (F.symm y) (hrev ▸ hx) w
  dsimp only at hh ⊢
  have hfy : (F : M → N) ((F.symm : N → M) y) = y := F.right_inv' hyt
  rw [hd,hfy] at hh
  exact hh

end BryantBlueprint.SteadyTranslation
