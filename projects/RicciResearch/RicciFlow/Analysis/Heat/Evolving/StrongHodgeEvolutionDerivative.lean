/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeEvolutionOperator
import RicciFlow.Analysis.Calculus.StrongOperatorDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

/-! The actual Hodge evolution is differentiable in operator norm after
allowing the two spatial Sobolev derivatives required by its generator. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)

/-- On the interior, the actual Hodge evolution has the expected
operator-norm derivative from H^(n+3) to H^n. The derivative is the actual
time-dependent Hodge generator composed with the higher-order evolution. -/
theorem strongHodgeEvolutionHs_hasDerivAt (n : ℕ) (q : SmoothRiemannianMetric I M)
    {r : ℝ} (hr : r ∈ Ioo 0 b) :
    HasDerivAt
      (fun a => (strongHodgeEvolutionHs g hb hg hflow n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))))
      ((hodgeOneFormHs q (g r) n).comp
        (strongHodgeEvolutionHs g hb hg hflow (n + 2) q r)) r := by
  let J := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast (show n + 1 ≤ n + 2 + 1 by omega) :
      ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ))
  let A := fun a => (strongHodgeEvolutionHs g hb hg hflow n q a).comp J
  let D := fun a => (hodgeOneFormHs q (g a) n).comp
    (strongHodgeEvolutionHs g hb hg hflow (n + 2) q a)
  have hD : ContinuousOn D (Icc 0 b) :=
    (hodgeOneFormHs_continuousOn_of_flow q g (uniqueDiffOn_Icc hb) hg hflow n).clm_comp
      (strongHodgeEvolutionHs_continuousOn g hb hg hflow (n + 2) q)
  apply RicciFlow.Analysis.Calculus.hasDerivAt_clm_of_apply_of_denseRange
    (e := ccTensorToHs q 1 ((n + 2 + 1 : ℕ) : ℝ))
    (ccToHsLin_dense q 1 (by positivity : (0 : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ)))
    (hD.continuousAt (Icc_mem_nhds hr.1 hr.2))
  filter_upwards [isOpen_Ioo.mem_nhds hr] with a ha
  intro S
  let η := compactTensorToCovariant q S
  have hlo (z : ℝ) (hz : z ∈ Icc 0 b) :
      A z (ccTensorToHs q 1 ((n + 2 + 1 : ℕ) : ℝ) S) =
        ccTensorToHs q 1 (n : ℝ)
          (compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η z)) := by
    dsimp only [A, ContinuousLinearMap.comp_apply, J]
    rw [tensorHsInclusion_ccTensorToHs]
    have h := strongHodgeEvolutionHs_ccTensorToHs g hb hg hflow n q η hz
    simpa only [η, compactCovariantTensor_compactTensorToCovariant] using h
  have hhi : strongHodgeEvolutionHs g hb hg hflow (n + 2) q a
      (ccTensorToHs q 1 ((n + 2 + 1 : ℕ) : ℝ) S) =
        ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ)
          (compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η a)) := by
    have h := strongHodgeEvolutionHs_ccTensorToHs g hb hg hflow (n + 2) q η
      (Ioo_subset_Icc_self ha)
    simpa only [η, compactCovariantTensor_compactTensorToCovariant] using h
  change HasDerivAt (fun z => A z (ccTensorToHs q 1 ((n + 2 + 1 : ℕ) : ℝ) S))
    (hodgeOneFormHs q (g a) n
      (strongHodgeEvolutionHs g hb hg hflow (n + 2) q a
        (ccTensorToHs q 1 ((n + 2 + 1 : ℕ) : ℝ) S))) a
  rw [hhi]
  have hd := ((oneFormHeatEvolution_sobolev g hb hg hflow q η).2 n a
    (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ha.1 ha.2] with z hz
  exact hlo z hz

end RicciFlow.Analysis.Heat
