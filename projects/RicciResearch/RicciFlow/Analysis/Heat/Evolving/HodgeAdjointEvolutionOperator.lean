/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SmoothSobolevAdjointEvolution
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatEvolutionClosedRegularity
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointUniqueness

/-! Canonical Sobolev operators for the actual backward adjoint equation.
They are the connection heat evolution with reversed metric and Ric# - R Id. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Hodge RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Heat
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

include hg in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem reversedMetric_smooth :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g (t - z.2)).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (t - s)) := by
  apply hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.sub contMDiffOn_snd))
  intro z hz
  exact ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

/-- The actual reversed connection heat operator, expressed in the original
earlier time. Its potential is Ric# - R Id, not the forward Hodge potential. -/
def oneFormHeatAdjointEvolutionHs (n : ℕ) (q : SmoothRiemannianMetric I M) (r : ℝ) :
    TensorHs q 0 1 ((n + 1 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 1 (n : ℝ) :=
  strongCovariantHeatEvolutionHs (fun a => g (t - a)) 1
    (fun a => adjointOneFormPotential (g (t - a))) (sub_pos.mpr hst)
    (reversedMetric_smooth g hg)
    (adjointOneFormPotential_timeReverse_contMDiffOn g hst hg hflow) n q (t - r)

/-- The adjoint operator has the natural terminal trace. -/
theorem oneFormHeatAdjointEvolutionHs_terminal (n : ℕ) (q : SmoothRiemannianMetric I M) :
    oneFormHeatAdjointEvolutionHs g hst hg hflow n q t =
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
        (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) := by
  unfold oneFormHeatAdjointEvolutionHs
  rw [sub_self, strongCovariantHeatEvolutionHs_initial]

/-- Operator-norm continuity includes both endpoints of the adjoint slab. -/
theorem oneFormHeatAdjointEvolutionHs_continuousOn (n : ℕ)
    (q : SmoothRiemannianMetric I M) :
    ContinuousOn (oneFormHeatAdjointEvolutionHs g hst hg hflow n q) (Icc s t) := by
  apply (strongCovariantHeatEvolutionHs_continuousOn (fun a => g (t - a)) 1
    (fun a => adjointOneFormPotential (g (t - a))) (sub_pos.mpr hst)
    (reversedMetric_smooth g hg)
    (adjointOneFormPotential_timeReverse_contMDiffOn g hst hg hflow) n q).comp
      (continuousOn_const.sub continuousOn_id)
  intro r hr
  change t - r ∈ Icc 0 (t - s)
  exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- The canonical operator gives every actual classical adjoint solution
on its smooth terminal datum, in any reference Sobolev metric. -/
theorem oneFormHeatAdjointEvolutionHs_eq_of_solution
    (n : ℕ) (q : SmoothRiemannianMetric I M)
    {β : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (hβ : IsOneFormAdjointHeatSolution g s t β) {r : ℝ} (hr : r ∈ Icc s t) :
    oneFormHeatAdjointEvolutionHs g hst hg hflow n q r
      (ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) (compactCovariantTensor q (β t))) =
        ccTensorToHs q 1 (n : ℝ) (compactCovariantTensor q (β r)) := by
  obtain ⟨F, hF0, hs, hd, hsol⟩ := exists_smooth_sobolev_adjoint_evolution
    g hst hg hflow q (compactCovariantTensor q (β t))
  have he := hsol.eqOn_of_terminal_eq hg hflow hβ (by
    simp only [sub_self, hF0, compactTensorToCovariant_compactCovariantTensor])
  have hFr : F (t - r) = compactCovariantTensor q (β r) := by
    have h := congrArg (compactCovariantTensor q) (he hr)
    simpa only [compactCovariantTensor_compactTensorToCovariant] using h
  unfold oneFormHeatAdjointEvolutionHs
  rw [← hF0, strongCovariantHeatEvolutionHs_eq_of_smooth _ _ _ _ _ _ q F hs hd n
    (show t - r ∈ Icc 0 (t - s) from ⟨by linarith [hr.2], by linarith [hr.1]⟩), hFr]

/-- The adjoint is C^k in operator norm through both closed endpoints, with
the explicit loss of two spatial derivatives per time derivative. -/
theorem oneFormHeatAdjointEvolutionHs_contDiffOn_Icc (q : SmoothRiemannianMetric I M)
    (k n m : ℕ) (hm : n + 2 * k + 1 ≤ m) :
    ContDiffOn ℝ k
      (fun a => (oneFormHeatAdjointEvolutionHs g hst hg hflow n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ m by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ)))) (Icc s t) := by
  apply (strongCovariantHeatEvolutionHs_contDiffOn_Icc (fun a => g (t - a)) 1
    (fun a => adjointOneFormPotential (g (t - a))) (sub_pos.mpr hst)
    (reversedMetric_smooth g hg)
    (adjointOneFormPotential_timeReverse_contMDiffOn g hst hg hflow) q k n m hm).comp
      (contDiffOn_const.sub contDiffOn_id)
  intro r hr
  change t - r ∈ Icc 0 (t - s)
  exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Every finite order of earlier-time differentiability holds in operator
norm with the explicit loss of two spatial derivatives per time derivative. -/
theorem oneFormHeatAdjointEvolutionHs_contDiffOn (q : SmoothRiemannianMetric I M)
    (k n m : ℕ) (hm : n + 2 * k + 1 ≤ m) :
    ContDiffOn ℝ k
      (fun a => (oneFormHeatAdjointEvolutionHs g hst hg hflow n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ m by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ)))) (Ioo s t) :=
  (oneFormHeatAdjointEvolutionHs_contDiffOn_Icc g hst hg hflow q k n m hm).mono
    Ioo_subset_Icc_self

end RicciFlow.Analysis.Heat.Evolving
