/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.TimeChangedPotentialInterval
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry

/-! # Actual complete Ricci-flow conjugate comparison -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- The actual reversed metric admits bounded-above potential comparison
on every closed interior backward-time interval. The metric is used in its
correct reversed orientation, without a forward Ricci-flow assumption. -/
theorem complete_backward_potential_nonpos
    (g : ℝ → SmoothRiemannianMetric I M) {a b δ T B Q : ℝ}
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B) (hRm : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (g t) x ≤ B)
    (hδ : 0 ≤ δ) (hδT : δ ≤ T) (hT : T ≤ b - a) (hQ : 0 ≤ Q)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc δ T ×ˢ univ))
    (hut : ∀ t ∈ Ioo δ T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Ioo δ T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (q : ℝ → M → ℝ) (hq : ∀ t ∈ Ioo δ T, ∀ x, -Q ≤ q t x)
    (hPu : ∀ t ∈ Ioo δ T, ∀ x, 0 < u t x →
      deriv (fun s => u s x) t ≤
        laplacian (LeviCivita (g (b - t))) (g (b - t)) (u t) x - q t x * u t x)
    (hbounded : ∃ A : ℝ, ∀ t ∈ Icc δ T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, u δ x ≤ 0) : ∀ t ∈ Icc δ T, ∀ x, u t x ≤ 0 := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have hκ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * B := by
    have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
    exact mul_nonneg (sub_nonneg.mpr hn1) hB
  have hmap (t : ℝ) (ht : t ∈ Icc δ T) : b - t ∈ Icc a b :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hreg (t : ℝ) (ht : t ∈ Ioo δ T) : b - t ∈ Ioo a b :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  apply bounded_potential_subsolution_nonpos_time_change_interval S hS
    (fun t => b - t) (continuous_const.sub continuous_id) hδT hn hκ hQ
    (fun t ht => hmap t ht) (fun t ht => hreg t ht)
    (fun t _ => ((hasDerivAt_id t).const_sub b).differentiableAt) _
    (fun t ht => hcomplete (b - t) (hmap t ht)) _ u hu hut hus q hq hPu hbounded hinit
  · intro t _
    have hd : deriv (fun r => b - r) t = -1 := by
      simpa only [id_eq] using ((hasDerivAt_id t).const_sub b).deriv
    rw [hd]
    norm_num
  · intro t ht x v
    exact abs_ricci_le_of_curvature_bound (g (b - t)) (by omega)
      (hRm (b - t) (hmap t ⟨ht.1.le, ht.2.le⟩)) x v

end RicciFlow.Geometry.Flow
