/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeEvolutionClosedRegularity
import RicciFlow.Analysis.Sobolev.CovectorEvaluationRegularity

/-! Joint spacetime directional evaluation of the actual Hodge evolution
as a bounded functional on a sufficiently high initial Sobolev space. -/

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

namespace RicciFlow.Analysis.Heat.Evolving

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

/-- The actual evolution followed by directional spatial evaluation.
The index k records the Sobolev order needed for joint C^k regularity. -/
def oneFormHeatEvaluationHs (q : SmoothRiemannianMetric I M) (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (z : ℝ × M) :
    TensorHs q 0 1 ((Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1 : ℕ) : ℝ) →L[ℝ] ℝ :=
  (covectorHsEvaluation q (Module.finrank ℝ E / 2 + 1 + k + 1) (by omega) X z.2).comp
    ((strongHodgeEvolutionHs g hb hg hflow (Module.finrank ℝ E / 2 + 1 + k + 1) q z.1).comp
      (tensorHsInclusion (by exact_mod_cast
        (show Module.finrank ℝ E / 2 + 1 + k + 1 + 1 ≤
          Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1 by omega) :
          ((Module.finrank ℝ E / 2 + 1 + k + 1 + 1 : ℕ) : ℝ) ≤
            ((Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1 : ℕ) : ℝ))))

/-- The functional agrees with evaluation of the actual classical solution
on every smooth initial datum, at every time of the original closed slab. -/
theorem oneFormHeatEvaluationHs_ccTensorToHs (q : SmoothRiemannianMetric I M) (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) {r : ℝ} (hr : r ∈ Icc 0 b) (x : M) :
    oneFormHeatEvaluationHs g hb hg hflow q k X (r, x)
      (ccTensorToHs q 1
        ((Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1 : ℕ) : ℝ)
        (compactCovariantTensor q η)) =
          oneFormHeatEvolution g hb hg hflow η r x (fun _ => X x) := by
  rw [oneFormHeatEvaluationHs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    tensorHsInclusion_ccTensorToHs, strongHodgeEvolutionHs_ccTensorToHs g hb hg hflow _ q η hr,
    covectorHsEvaluation_ccTensorToHs, compactCovariantTensor_apply_unit]
  rfl

/-- Time and spatial location vary jointly in operator norm through the
closed endpoints, with all mixed derivatives through order k. -/
theorem oneFormHeatEvaluationHs_contMDiffOn_Icc (q : SmoothRiemannianMetric I M) (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, TensorHs q 0 1
        ((Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1 : ℕ) : ℝ) →L[ℝ] ℝ) k
      (oneFormHeatEvaluationHs g hb hg hflow q k X) (Icc 0 b ×ˢ univ) := by
  have ht := (strongHodgeEvolutionHs_contDiffOn_Icc g hb hg hflow q k
    (Module.finrank ℝ E / 2 + 1 + k + 1)
    (Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1) le_rfl).contMDiffOn
  exact ((covectorHsEvaluation_contMDiff q k X).comp_contMDiffOn contMDiffOn_snd).clm_comp
    (ht.comp contMDiffOn_fst (fun _ hz => hz.1))

/-- Time and spatial location vary jointly in operator norm, with all mixed
partial derivatives through order k. This is not an inference from separate smoothness. -/
theorem oneFormHeatEvaluationHs_contMDiffOn (q : SmoothRiemannianMetric I M) (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, TensorHs q 0 1
        ((Module.finrank ℝ E / 2 + 1 + k + 1 + 2 * k + 1 : ℕ) : ℝ) →L[ℝ] ℝ) k
      (oneFormHeatEvaluationHs g hb hg hflow q k X) (Ioo 0 b ×ˢ univ) :=
  (oneFormHeatEvaluationHs_contMDiffOn_Icc g hb hg hflow q k X).mono
    (prod_mono Ioo_subset_Icc_self Subset.rfl)

end RicciFlow.Analysis.Heat.Evolving
