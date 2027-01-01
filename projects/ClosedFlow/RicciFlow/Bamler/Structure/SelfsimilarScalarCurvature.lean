/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Scalar curvature on an inner selfsimilarity band

Bamler III `Lem_lower_scal` supplies the third almost-selfsimilarity
condition from existence on a sufficiently long earlier slab. The maximum
principle and completeness are discharged by the pinned Ricci-flow theorem
and compactness. No kernel or entropy hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- A long outer slab gives the scalar lower bound in almost selfsimilarity.
The explicit sufficient threshold is `δ ≤ ε/(n+2)`, and the radius is arbitrary. -/
theorem scalar_lower_bound_on_selfsimilar_band
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T δ ε r : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 < r)
    (hsmall : δ * ((Module.finrank ℝ E : ℝ) + 2) ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (x : M) :
    -ε * r⁻¹ ^ 2 ≤ metricScalarAt (S.family.metric t) x := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hratio : n + 2 ≤ ε * δ⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hδ).mpr
    nlinarith only [hsmall]
  have htime : δ⁻¹ * r ^ 2 - ε⁻¹ * r ^ 2 ≤ t - a := by
    dsimp only [splittingStart, splittingEnd] at ha ht
    linarith only [ha, ht.1]
  have hdelay : (n + 1) * r ^ 2 ≤ ε * (t - a) := by
    have h1 := mul_le_mul_of_nonneg_left htime hε.le
    have h2 := mul_le_mul_of_nonneg_right hratio hr2.le
    have he : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith only [h1, h2, he]
  have hat : a < t := by
    have hp := mul_pos (show 0 < n + 1 by linarith only [hn]) hr2
    nlinarith only [hdelay, hp, hε]
  have htT : t < T := by
    have hp := mul_pos hε hr2
    have hu : t ≤ T - ε * r ^ 2 := ht.2
    linarith only [hu, hp]
  have hR := scalar_curvature_ge_neg_dim_div_two_time_of_complete S hS hat
    ((Icc_subset_Icc le_rfl htT.le).trans hcarrier)
    ((Ioo_subset_Ioo le_rfl htT.le).trans hflow)
    (fun s _ ↦ RiemannianMetricComplete.of_compact (S.base.metric s)) x
  change -n / (2 * (t - a)) ≤ metricScalarAt (S.family.metric t) x at hR
  apply le_trans ?_ hR
  have he : -ε * r⁻¹ ^ 2 = -ε / r ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  rw [he]
  apply (div_le_div_iff₀ hr2 (mul_pos two_pos (sub_pos.mpr hat))).mpr
  nlinarith only [hdelay, mul_nonneg hn hr2.le]

end RicciFlow.Bamler.Structure
