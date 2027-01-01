/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterModelInput
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.PotentialDistance

/-! # Full smooth convergence on one normalized potential end -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The spatial estimates select a minimizer and Hamilton scale. One end chart
then carries smooth convergence to the unit round metric at every derivative
order, all the intrinsic estimates, and the distance comparison at any basepoint. -/
theorem SmoothCylindricalModel.exists_normalized_round_end_of_spatial_limits
    (H : SmoothCylindricalModel g f) (G : SmoothSphericalEndInput g f)
    (hsp : HasSubsequentialScalarCylinderCharts g (cocompact M) id) :
    ∃ (p : M) (c : ℝ) (hc : 0 < c), (∀ x, f p ≤ f x) ∧ (∀ x, hamiltonEnergy g f x = c) ∧
      let h := scaleMetric c hc g
      let F := f - ContMDiffMap.const (f p)
      NormalizedSmoothSoliton h F ∧ ∃ D : NormalEndChart h F, D.IntrinsicRoundLimit ∧
        IntrinsicSphericalEndEstimates D ∧ ∀ o : M,
          let d := fun x => (riemannianEDistOf h o x).toReal
          Tendsto (fun x => F x / d x) (comap d atTop) (𝓝 1) := by
  let := H.connected
  let := H.noncompact
  obtain ⟨hR,hf⟩ := G.raw H
  obtain ⟨p,c,hc,hp,he,hn⟩ := exists_normalized_steady H.complete H.steady
    (positive_scalar_of_positive_end H.steady hR) hf
  let C := (G.normalized H p c hc hp he).val
  have hF := tendsto_atTop_add_const_right _ (-f p) hf
  have hh := (hsp.rescale hc).comp C.tendsto_chart_cocompact
  obtain ⟨hC,hL,hRic⟩ := C.ambient_estimates_of_scalar_cylinder_charts hn.toChart hh
  obtain ⟨D,_,_,_,hround,hsc,hcurv⟩ :=
    C.exists_round_marking_of_cylindrical_curvature hn.toChart hC hL hRic
  have hD := IntrinsicSphericalEndEstimates.of_intrinsic_limits D hF hround hsc hcurv
  exact ⟨p,c,hc,hp,he,hn,D,hround,hD,
    fun o => D.potential_div_intrinsic_distance_tendsto_one hn hD o⟩

end BryantBlueprint
