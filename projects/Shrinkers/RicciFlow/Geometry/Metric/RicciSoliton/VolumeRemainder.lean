/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.SublevelFlux
import RicciFlow.Analysis.Calculus.SublevelVolume
import DifferentialGeometry.Geometry.Metric.RicciSoliton.MunteanuWang

/-! # Linear scalar mass gives a quadratic sublevel-volume remainder

This is the geometric consumer of the scalar-mass estimate in dimension four.
The mass growth estimate remains an explicit hypothesis. Absolute continuity,
flux, properness, and the dimensional scalar integral inequality are derived
from the actual normalized shrinking soliton.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Linear scalar sublevel mass yields an actual quadratic potential-volume
limit and the sharp all-height remainder bound. The scalar-mass growth itself
is the outstanding geometric hypothesis; no AVR identification is asserted. -/
theorem normalizedGradientRicciSoliton_exists_sublevel_quadratic_asymptote_of_scalar_mass
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {b A : ℝ} (hb : 3 < b)
    (hmass : ∀ s ≥ b, (∫ x in {x | f x < s}, metricScalarAt g x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ A * s) :
    let V : ℝ → ℝ := fun s =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s}
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun s => V s / s ^ 2) atTop (𝓝 L) ∧
      ∀ s ≥ b, 0 ≤ V s - L * s ^ 2 ∧ V s - L * s ^ 2 ≤ A * (s + 1) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let V : ℝ → ℝ := fun s => μ.real {x | f x < s}
  let S : ℝ → ℝ := fun s => ∫ x in {x | f x < s}, metricScalarAt g x ∂μ
  apply RicciFlow.Analysis.SublevelVolume.exists_quadratic_asymptote_of_flux
    (V := V) (S := S) hb
  · intro a c hba hac
    apply normalizedGradientRicciSoliton_absolutelyContinuous_sublevelVolume (n := 3) hsol
      (by norm_num; linarith) hac
  · intro a c hba hac
    apply normalizedGradientRicciSoliton_absolutelyContinuous_sublevelScalarMass (n := 3) hsol
      (by norm_num; linarith) hac
  · intro s _
    exact integral_nonneg (normalizedGradientRicciSoliton_scalar_nonneg hsol)
  · intro s _
    have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
      (normalizedGradientRicciSoliton_potential_isProperMap hsol) s
    have hi := normalizedGradientRicciSoliton_integral_scalar_le_rank_half_mul_volume_on_lt_sublevel
      hsol s hc
    norm_num only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hi
    exact hi
  · exact hmass
  · have hf := normalizedGradientRicciSoliton_ae_sublevel_flux (n := 3) hsol
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hf
    filter_upwards [hf] with s hs hbs
    exact hs (by linarith)

end DifferentialGeometry.Geometry
