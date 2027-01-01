/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.ExteriorCurvature
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness
import RicciFlow.Geometry.RicciFlowSolution

/-! # The actual pointed rescaled canonical metric on an arbitrary clock -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (hc : DifferentialGeometry.RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)

/-- Parabolic dilation of the canonical Ricci flow about steady time zero. -/
def pointedCanonicalMetric (r : ℝ) (hr : 0 < r) (t : ℝ) : SmoothRiemannianMetric I₄ M :=
  scaleMetric r⁻¹ (inv_pos.mpr hr) (canonicalMetricFamily g (-f) 0 hc hs (r*t))

@[simp] theorem pointedCanonicalMetric_zero (r : ℝ) (hr : 0 < r) :
    pointedCanonicalMetric hc hs r hr 0 = scaleMetric r⁻¹ (inv_pos.mpr hr) g := by
  simp only [pointedCanonicalMetric, mul_zero,canonicalMetricFamily_zero]

/-- Every shifted clock on the pointed blow-down is a genuine Ricci flow on the
entire real time axis, including a neighborhood of any initial comparison time. -/
theorem pointedCanonicalMetric_isRicciFlow (r : ℝ) (hr : 0 < r) (d : ℝ) :
    RicciFlow.Geometry.IsRicciFlowOn (fun t => pointedCanonicalMetric hc hs r hr (t+d)) univ := by
  let G := canonicalMetricFamily g (-f) 0 hc hs
  have hG := isRicciFlowOn_steady_canonical_univ g f hc hs
  have hu : RicciFlow.Geometry.Flow.IsRicciFlowOn G univ := by
    refine ⟨?_,hG.equation⟩
    intro p hp
    refine ⟨univ,univ_mem,fun z => (G z.1).inner z.2,?_,fun _ _ _ => rfl⟩
    simpa only [univ_prod_univ] using hG.contMDiffOn_of_isOpen isOpen_univ
  have h := hu.parabolic r⁻¹ (inv_pos.mpr hr) (r*d)
  have he (t : ℝ) : r*d + t/r⁻¹ = r*(t+d) := by rw [div_inv_eq_mul]; ring
  change RicciFlow.Geometry.IsRicciFlowOn
    (fun t => scaleMetric r⁻¹ (inv_pos.mpr hr) (G (r*(t+d)))) univ
  simp only [preimage_univ,he] at h
  exact ⟨fun c _ e _ _ => h.metric_local_extension.mono (subset_univ _),h.equation⟩

end BryantBlueprint.SphericalEnd
