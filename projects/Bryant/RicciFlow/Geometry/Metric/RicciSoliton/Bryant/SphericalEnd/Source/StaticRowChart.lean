/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRowTimeLipschitz
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticLogGradient
import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff.ChartLipschitz

/-! # Joint local space-time Lipschitz regularity in every physical chart

The initial test fixes a uniform Lipschitz bound in the physical length metric
and in the elapsed time. The inverse chart length bound is uniform on a single
neighborhood, so the two estimates give joint local Lipschitz continuity.
-/
open Bundle Set Filter Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open scoped ENNReal NNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
  (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
    (fun φ => ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (fun _ φ => laplacian (LeviCivita g) g φ))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
include hg hric he in
/-- The actual positive-time row in any smooth spatial chart is jointly locally Lipschitz. -/
theorem locallyLipschitzOn_row_in_chart {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (s : Iio (0 : ℝ)) (α : M) :
    LocallyLipschitzOn (Ioo (s : ℝ) 0 ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E => kernelEvolutionIn e s φ z.1 ((extChartAt I α).symm z.2)) := by
  obtain ⟨A, hA⟩ := exists_lipschitz_row_time g hg hric e he hφ hK hn
  obtain ⟨L, hL⟩ := exists_lipschitz_constant_of_smooth_compact_support g hg hφ hK
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  intro p hp
  obtain ⟨C, V, hV, hC⟩ := chart_inv_edist_le (I := I) α hp.2
  refine ⟨A + L * C, Ioo (s : ℝ) 0 ×ˢ V, ?_, ?_⟩
  · rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin hV
  intro z hz w hw
  let x := (extChartAt I α).symm z.2
  let y := (extChartAt I α).symm w.2
  let P := kernelEvolutionIn e s φ
  have ht := hA s x hz.1 hw.1
  have hs := kernelEvolutionIn_edist_le_of_lipschitz e g he.distance hφ.continuous hK hL s
    ⟨w.1, hw.1.2⟩ hw.1.1.le x y
  have hd : riemannianEDistOf g x y ≤ (C : ℝ≥0∞) * edist z.2 w.2 := by
    simpa only [riemannianEDistOf, x, y] using hC z.2 hz.2 w.2 hw.2
  change edist (P z.1 x) (P w.1 y) ≤ _
  apply (edist_triangle _ (P w.1 x) _).trans
  rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, Prod.edist_eq]
  refine add_le_add (ht.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)) ?_
  have hd' := hs.trans (mul_le_mul_of_nonneg_left hd (zero_le : 0 ≤ (L : ℝ≥0∞)))
  rw [← mul_assoc] at hd'
  exact hd'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)

end
end BryantBlueprint.SphericalEnd
