/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ClosedNeighborhood
import RicciFlow.Geometry.Metric.ModelTransportCore
import RicciFlow.Geometry.Metric.ImmersionModelTransport
import RicciFlow.Geometry.Metric.CoreBall

/-! # A closed metric neighborhood with an actual distance-contracting projection -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
universe uM
namespace RicciFlow.Geometry.Metric
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Every compact metric core has a closed smooth metric neighborhood in any
linearly equivalent finite-dimensional model. Its actual product embedding
has a distance-contracting projection, preventing shortcuts through the cap.
No connectedness is required. -/
theorem exists_closed_metric_neighborhood
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    (e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F) :
    ∃ (N : Type uM) (tN : TopologicalSpace N),
      let := tN
      ∃ cN : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N,
        let := cN
        ∃ mN : IsManifold
          (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) ∞ N,
          let := mN
          ∃ hTN : T2Space N,
            let := hTN
            CompactSpace N ∧
            ∃ (G : SmoothRiemannianMetric
                (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) N)
              (j : N → M × ℝ),
              Continuous j ∧ Function.Injective j ∧
              (∀ x y, riemannianEDistOf g (j x).1 (j y).1 ≤ riemannianEDistOf G x y) ∧
              ∃ (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N) (c : ℝ),
                K ⊆ U ∧ ∃ Φ : Diffeomorph I
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) U V ∞,
                  (∀ x : U, j (Φ x).val = (x.val, c)) ∧
                  Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U := by
  let D := RealTimeInterval.closed 0 1 (by norm_num)
  obtain ⟨N, tN, cN, mN, hTN, hCN, j, hj, G, _, hinduced, _,
    U, V, c, hKU, Φ, hgraph, hmetric⟩ :=
    Family.exists_closed_metric_family_of_abs_deriv_le hK (fun _ => g)
      (metricFamilySmoothOn_stationary g D) (C := 0) (by norm_num)
      (fun t _ x v => ⟨0, (hasDerivWithinAt_const t D.carrier _), by simp⟩)
  let := tN
  let := cN
  let := mN
  let := hTN
  let := hCN
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  have hj' := isSmoothEmbedding_transContinuousLinearEquiv_source hj e
  let G' := (G 0).transContinuousLinearEquiv e
  let Φ' : Diffeomorph I J U V ∞ :=
    Φ.trans (ContinuousLinearEquiv.toTransContinuousLinearEquiv _ V e)
  refine ⟨N, tN, cN, inferInstance, hTN, hCN, G', j,
    hj'.contMDiff.continuous, hj'.isEmbedding.injective, ?_, U, V, c, hKU,
    Φ', hgraph, ?_⟩
  · intro x y
    have heq : G' = immersionInducedMetric (g.prod (euclideanMetric (E := ℝ)))
        hj'.isImmersion := by
      dsimp only [G']
      rw [hinduced 0]
      exact immersionInducedMetric_transContinuousLinearEquiv
        (g.prod (euclideanMetric (E := ℝ))) hj e
    rw [heq]
    exact riemannianEDistOf_fst_le_immersionInducedMetric_prod g
      (euclideanMetric (E := ℝ)) hj'.isImmersion x y
  · exact pullback_core_metric_transContinuousLinearEquiv g (G 0) e U V Φ (hmetric 0)

end RicciFlow.Geometry.Metric
