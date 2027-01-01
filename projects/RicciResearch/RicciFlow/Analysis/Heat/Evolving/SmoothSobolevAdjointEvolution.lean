/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointExistence

/-! The constructed backward adjoint evolution retains all Sobolev time
regularity and the actual reversed potential equation. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Hodge RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth terminal data yield an all-order Sobolev evolution in reversed
time. Its corresponding actual covector field solves the true backward
adjoint equation on the original closed flow interval. -/
theorem exists_smooth_sobolev_adjoint_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    (q : SmoothRiemannianMetric I M) (η : SmoothCcTensor q 0 1) :
    ∃ F : ℝ → SmoothCcTensor q 0 1, F 0 = η ∧
      (∀ n : ℕ, ContDiffOn ℝ ∞
        (fun r => ccTensorToHs q 1 (n : ℝ) (F r)) (Icc 0 (t - s))) ∧
      (∀ (n : ℕ) r, r ∈ Icc 0 (t - s) →
        HasDerivWithinAt (fun a => ccTensorToHs q 1 (n : ℝ) (F a))
          (covariantHeatHs q (g (t - r)) 1 n (adjointOneFormPotential (g (t - r)))
            (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F r))) (Icc 0 (t - s)) r) ∧
      IsOneFormAdjointHeatSolution g s t
        (fun r => compactTensorToCovariant q (F (t - r))) := by
  let g' := fun r => g (t - r)
  let V' := fun r => adjointOneFormPotential (g' r)
  have hmap : MapsTo (fun r => t - r) (Icc 0 (t - s)) (Icc s t) := by
    intro r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hg' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g' z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (t - s)) :=
    hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.sub contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  have hV' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V' z.2 z.1⟩ : TotalSpace (TensorRSModel 1 1 ℝ E)
        (fun x => TensorRSSpace 1 1 I x))) (univ ×ˢ Icc 0 (t - s)) :=
    adjointOneFormPotential_timeReverse_contMDiffOn g hst hg hflow
  obtain ⟨F, hF0, hs, hd⟩ := exists_smooth_sobolev_covariant_heat_evolution
    g' 1 V' (sub_pos.mpr hst) hg' hV' q η
  exact ⟨F, hF0, hs, hd,
    (isOneFormPotentialHeatSolution_of_sobolev g' V' q F hs hd).reverse_adjoint⟩

end RicciFlow.Analysis.Heat.Evolving
