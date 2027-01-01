/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.InteriorRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.WeakPatchData

/-! # The decaying smooth solution of the inhomogeneous vector drift equation

The proof solves the compact approximating problems in the covariant energy
space, compares with the power barrier, passes to the global local Sobolev
limit, and bootstraps the resulting coupled elliptic system in manifold charts.
-/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A source bounded by `B (a+f)^(-e-1)` admits a global smooth solution
of the actual drift connection equation, bounded everywhere by
`(4B/e) (a+f)^(-e)`. There is no curvature bound in this analytic step. -/
theorem PositiveSolitonChart.exists_smooth_power_solution
    [Nonempty M] (h : PositiveSolitonChart g f) (Q : PowerSource f) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ S : Vec, (∀ x, weightedVectorLaplacian g (-f) S x = Q x) ∧
      ∀ x, Real.sqrt (g.inner x (S x) (S x)) ≤ (4 * B / e) * (a + f x) ^ (-e) := by
  obtain ⟨V, hdec, hm, hV, hloc⟩ := h.exists_sobolev_distributional_field Q he ha hB hQ
  obtain ⟨S, hS⟩ := smooth_distributional_connection_solution g (-f) Q.field V hm
    (fun W hc => by simpa using hV W hc) hloc
  refine ⟨S, pointwise_vector_equation_from_tests S Q.field (fun W hc => ?_), ?_⟩
  · exact (integral_congr_ae (hS.mono fun x hx => by rw [hx])).trans (hV W hc)
  · have hbase (x : M) : 0 < a + f x := by linarith [h.potential_nonneg x]
    apply smooth_norm_bound_of_ae S (continuous_const.mul
      ((continuous_const.add f.contMDiff.continuous).rpow_const (fun x => Or.inl (hbase x).ne')))
    filter_upwards [hS, hdec] with x hx hy
    rw [hx]
    exact hy

/-- On the complete soliton compactness of sublevels permits every smooth forcing. -/
theorem NormalizedSmoothSoliton.exists_smooth_power_solution
    (h : NormalizedSmoothSoliton g f) (Q : Vec) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ S : Vec, (∀ x, weightedVectorLaplacian g (-f) S x = Q x) ∧
      ∀ x, Real.sqrt (g.inner x (S x) (S x)) ≤ (4 * B / e) * (a + f x) ^ (-e) := by
  let _ := h.1
  exact h.toChart.exists_smooth_power_solution (PowerSource.ofNormalized h Q) he ha hB hQ

end BryantBlueprint
