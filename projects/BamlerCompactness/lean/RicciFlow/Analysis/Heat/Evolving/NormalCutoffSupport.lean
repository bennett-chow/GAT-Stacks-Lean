/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCutoff

/-!
# Constant germs of the actual normal cutoff

The inner and outer strict inequalities give full joint constant germs.
Consequently differential cutoff errors are supported in the closed annulus;
pointwise values at the transition radii alone would not suffice for this use.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Strictly inside the inner radius, the normal cutoff has a joint one germ. -/
theorem normalCutoff_eventually_one_of_distance_lt
    (g : ℝ → SmoothRiemannianMetric I M) {D : Set (ℝ × (M × M))}
    (hD : IsOpen D) {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ × (M × M)} (hq : q ∈ D)
    (hS : ContinuousAt (fun z : ℝ × (M × M) =>
      (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) q)
    (hd : (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal < ρ) :
    normalCutoff g D ρ =ᶠ[𝓝 q] fun _ => 1 := by
  have hlt := (sq_lt_sq₀ ENNReal.toReal_nonneg hρ.le).mpr hd
  filter_upwards [hD.mem_nhds hq, hS.eventually (gt_mem_nhds hlt)] with z hz hs
  rw [normalCutoff_eq_of_mem g ρ hz]
  exact Real.smoothCutoff_eq_one (by nlinarith [sq_pos_of_pos hρ]) hs.le

/-- Strictly outside the outer radius, continuity of the actual distance
phase gives a joint zero germ. No regularity outside the normal domain is used. -/
theorem normalCutoff_eventually_zero_of_two_mul_lt_distance
    (g : ℝ → SmoothRiemannianMetric I M) (D : Set (ℝ × (M × M)))
    {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ × (M × M)}
    (hS : ContinuousAt (fun z : ℝ × (M × M) =>
      (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) q)
    (hd : 2 * ρ < (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal) :
    normalCutoff g D ρ =ᶠ[𝓝 q] 0 := by
  have hlt : 4 * ρ ^ 2 < (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 := by
    nlinarith [(sq_lt_sq₀ (show 0 ≤ 2 * ρ by positivity) ENNReal.toReal_nonneg).mpr hd]
  filter_upwards [hS.eventually (lt_mem_nhds hlt)] with z hz
  by_cases hzD : z ∈ D
  · rw [normalCutoff_eq_of_mem g ρ hzD]
    exact Real.smoothCutoff_eq_zero (by nlinarith [sq_pos_of_pos hρ]) hz.le
  · exact normalCutoff_eq_zero_of_notMem g ρ hzD

end HeatParametrix
