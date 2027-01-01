/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

/-! # Earlier metric balls captured by a curvature-controlled terminal ball -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

/-- Local curvature control on a compact terminal ball captures the entire
earlier open ball under the explicit exponential radius margin. No global
curvature or connectedness assumption is needed. -/
theorem ball_subset_terminal_closedBall_of_curvature_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s T K R r : ℝ} (hsT : s ≤ T) (hK : 0 < K)
    (hcarrier : Icc s T ⊆ D.carrier) (hregular : Ioo s T ⊆ D.regular) (p : M)
    (hcompact : IsCompact (riemannianClosedBallOf (S.base.metric T) p R))
    (hcurv : ∀ t ∈ Icc s T, ∀ y ∈ riemannianClosedBallOf (S.base.metric T) p R,
      Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K ^ 2)
    (hfit : Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (T - s)) * r < R) :
    riemannianBallOf (S.base.metric s) p r ⊆
      riemannianClosedBallOf (S.base.metric T) p R := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let L := Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (T - s))
  have hL : 0 < L := Real.exp_pos _
  let F := PartialDiffeomorph.refl (I := I) M
  have hquad : ∀ y ∈ riemannianClosedBallOf (S.base.metric T) p R,
      ∀ v : TangentSpace I y,
      (S.base.metric T).inner y v v ≤ L ^ 2 * (S.base.metric s).inner y v v := by
    intro y hy v
    have h := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular y
      (fun t ht => hcurv t ht y hy) (right_mem_Icc.mpr hsT)
      (left_mem_Icc.mpr hsT) v).2
    rw [Real.sqrt_sq hK.le, abs_of_nonneg (sub_nonneg.mpr hsT)] at h
    have heq : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K * (T - s)) = L ^ 2 := by
      dsimp only [L]
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rwa [heq] at h
  have hcapture := PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower
    (S.base.metric T) (S.base.metric s) F (O := p) (x := p)
    (r := (R - L * r) / 2) (R := R) (A := r) hL.le hcompact
    (fun _ _ => mem_univ _) (by
      intro y hy v
      change (S.base.metric T).inner y v v ≤ L ^ 2 *
        (S.base.metric s).inner y (mfderiv I I id y v) (mfderiv I I id y v)
      rw [mfderiv_id]
      exact hquad y hy v)
    (by
      change riemannianEDistOf (S.base.metric T) p p < ENNReal.ofReal ((R - L * r) / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by linarith))
    (by linarith)
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hcapture hy
  have heq : z = y := hzy
  exact heq ▸ hz

end RicciFlow.Geometry.Flow
