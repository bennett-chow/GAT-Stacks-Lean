/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.GeometricHamilton
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry

/-! # Complete forward Ricci-flow Hamilton estimate from actual curvature bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Complete forward heat flow has the Hamilton estimate, with all geometric
and preliminary gradient inputs produced from the actual Ricci flow. The
coefficient is independent of the amplitude and the curvature bound. -/
theorem forward_ricci_flow_hamilton
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B A : ℝ}
    (hab : a < b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB : 0 ≤ B)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Icc a b, ∀ x, u t x ≤ A)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g t)) (g t) (u t) x) t) :
    ∀ t ∈ Ioc a b, ∀ x, 0 < u t x →
      (t - a) * ((g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) / u t x) ≤
        Real.exp T * (hamiltonEntropy A (u t x) + u t x) := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
  have hn1 : 1 ≤ Module.finrank ℝ E := by omega
  have hκ : 0 ≤ κ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn1)) hB
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨hRic₀, Λ, hΛ, hlower, hupper⟩ :=
    hamilton_reference_geometry g hab hn1 hB hflow (hc b hbb) hRm
  have hh := hamilton_estimate_from_local_geometry S hS id continuous_id hT hn hκ
    (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl)
    (show (0 : ℝ) ≤ 0 from le_rfl)
    (fun _ ht => ht) (fun _ ht => ht)
    (fun _ _ => differentiableAt_id) (fun _ _ => by simp)
    hc (fun t ht x v => abs_ricci_le_of_curvature_bound (g t) hn1
      (hRm t ⟨ht.1.le, ht.2.le⟩) x v) hflow.metric_local_extension
    u (fun _ _ => 0) (fun t x => metricRicciAt (g t) x) hu
    (fun _ _ => contMDiff_const) hpos hA
    (fun t ht x v w => by
      simpa only [S, id_eq, metricRicciAt_apply_eq_ricciTensor] using
        (hflow.equation t ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ _ _ => by simp only [S, id_eq, sub_self, zero_mul, le_refl])
    (fun t ht x => by simpa using hheat t ht x)
    (fun _ _ _ => by simp) (fun _ _ _ => by rw [gradientFun_const]; simp)
    (g b) (hc b hbb) hΛ hκ (show 0 ≤ (Module.finrank ℝ E : ℝ)^2 * B by positivity)
    hRic₀ hlower hupper (fun _ ht x => abs_volume_rate_le_of_curvature_bound g hflow hRm ht x)
  simpa only [hamiltonPotentialConstant, zero_mul, zero_add, mul_zero, one_mul,
    add_zero, mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), S, id_eq] using hh

end RicciFlow.Analysis.Parabolic
