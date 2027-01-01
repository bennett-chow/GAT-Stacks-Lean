/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling

/-! # Parabolic scaling of the actual classical heat-solution class -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Rescale time by the same positive constant as the metric. The actual
heat solution retains its initial value, closed-slab continuity and finite
spatial regularity. No Ricci flow or kernel hypothesis is required. -/
theorem IsHeatSolution.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsHeatSolution g a b φ u)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    IsHeatSolution (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) φ (fun t => u (t₀ + t / c)) := by
  have htime (r : ℝ) : t₀ + c * (r - t₀) / c = r := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hclosed {t : ℝ} (ht : t ∈ Icc (c * (a - t₀)) (c * (b - t₀))) :
      t₀ + t / c ∈ Icc a b := by
    constructor
    · rw [← htime a]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right ht.1 hc.le)
    · rw [← htime b]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right ht.2 hc.le)
  have hopen {t : ℝ} (ht : t ∈ Ioo (c * (a - t₀)) (c * (b - t₀))) :
      t₀ + t / c ∈ Ioo a b := by
    constructor
    · rw [← htime a]
      exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ht.1 hc)
    · rw [← htime b]
      exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ht.2 hc)
  refine ⟨?_, fun t ht => hu.spatialC2 _ (hopen ht), ?_, ?_⟩
  · exact hu.continuous.comp
      ((continuous_const.add (continuous_fst.div_const c)).prodMk
        continuous_snd).continuousOn (fun _ hz => ⟨hclosed hz.1, hz.2⟩)
  · intro t ht x
    have hgrad := (gradientFun_contMDiffAt_one (g (t₀ + t / c)) (x₀ := x)
      (hu.spatialC2 _ (hopen ht)).contMDiffAt).mdifferentiableAt (by norm_num)
    have hlap : sliceLaplacian (rescaledMetricFamily g c hc t₀) t
        (u (t₀ + t / c)) x = c⁻¹ * sliceLaplacian g (t₀ + t / c)
          (u (t₀ + t / c)) x := by
      simp only [sliceLaplacian, rescaledMetricFamily,
        LeviCivita_eq_leviCivitaConnectionOfMetric, lcConn_scaleMetric]
      exact laplacian_scaleMetric c hc _ _ hgrad
    rw [hlap]
    simpa only [Function.comp_def, id_eq, one_div, mul_comm] using
      (hu.equation _ (hopen ht) x).comp t
        (((hasDerivAt_id t).div_const c).const_add t₀)
  · intro x
    rw [htime]
    exact hu.initial x

end RicciFlow.Analysis.Heat.Evolving
