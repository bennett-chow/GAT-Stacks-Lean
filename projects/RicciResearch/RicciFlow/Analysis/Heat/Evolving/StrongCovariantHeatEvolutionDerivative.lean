/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatEvolutionOperator
import RicciFlow.Analysis.Heat.Evolving.SmoothSobolevCovariantHeatEvolution
import RicciFlow.Analysis.Calculus.StrongOperatorDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

/-! Operator-norm differentiation of the actual connection heat evolution
with an independent bundle potential and the natural Sobolev derivative loss. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
  (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
    (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
      (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))

/-- The actual time-dependent connection heat generator is the derivative
of its evolution in operator norm after allowing two additional input
Sobolev derivatives. No Ricci-flow equation is required. -/
theorem strongCovariantHeatEvolutionHs_hasDerivAt (n : ℕ) (q : SmoothRiemannianMetric I M)
    {r : ℝ} (hr : r ∈ Ioo 0 b) :
    HasDerivAt
      (fun a => (strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))))
      ((covariantHeatHs q (g r) rank n (V r)).comp
        (strongCovariantHeatEvolutionHs g rank V hb hg hV (n + 2) q r)) r := by
  let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
      ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))
  let A := fun a => (strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp J
  let D := fun a => (covariantHeatHs q (g a) rank n (V a)).comp
    (strongCovariantHeatEvolutionHs g rank V hb hg hV (n + 2) q a)
  have hD : ContinuousOn D (Icc 0 b) :=
    (covariantHeatHs_continuousOn q g rank V (uniqueDiffOn_Icc hb) hg hV n).clm_comp
      (strongCovariantHeatEvolutionHs_continuousOn g rank V hb hg hV (n + 2) q)
  apply RicciFlow.Analysis.Calculus.hasDerivAt_clm_of_apply_of_denseRange
    (e := ccTensorToHs q rank ((n + 2 + 1 : ℕ) : ℝ))
    (ccToHsLin_dense q rank (by positivity : (0 : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ)))
    (hD.continuousAt (Icc_mem_nhds hr.1 hr.2))
  filter_upwards [isOpen_Ioo.mem_nhds hr] with a ha
  intro S
  obtain ⟨F, hF0, hs, hd⟩ :=
    exists_smooth_sobolev_covariant_heat_evolution g rank V hb hg hV q S
  have hlo (z : ℝ) (hz : z ∈ Icc 0 b) :
      A z (ccTensorToHs q rank ((n + 2 + 1 : ℕ) : ℝ) S) =
        ccTensorToHs q rank (n : ℝ) (F z) := by
    dsimp only [A, ContinuousLinearMap.comp_apply, J]
    rw [tensorHsInclusion_ccTensorToHs, ← hF0]
    exact strongCovariantHeatEvolutionHs_eq_of_smooth g rank V hb hg hV q F hs hd n hz
  have hhi : strongCovariantHeatEvolutionHs g rank V hb hg hV (n + 2) q a
      (ccTensorToHs q rank ((n + 2 + 1 : ℕ) : ℝ) S) =
        ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F a) := by
    rw [← hF0]
    exact strongCovariantHeatEvolutionHs_eq_of_smooth g rank V hb hg hV q F hs hd (n + 2)
      (Ioo_subset_Icc_self ha)
  change HasDerivAt (fun z => A z (ccTensorToHs q rank ((n + 2 + 1 : ℕ) : ℝ) S))
    (covariantHeatHs q (g a) rank n (V a)
      (strongCovariantHeatEvolutionHs g rank V hb hg hV (n + 2) q a
        (ccTensorToHs q rank ((n + 2 + 1 : ℕ) : ℝ) S))) a
  rw [hhi]
  have hder := (hd n a (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  apply hder.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ha.1 ha.2] with z hz
  exact hlo z hz

end RicciFlow.Analysis.Heat
