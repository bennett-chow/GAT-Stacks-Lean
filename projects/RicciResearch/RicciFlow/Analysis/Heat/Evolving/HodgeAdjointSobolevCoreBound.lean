/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SmoothSobolevAdjointEvolution
import RicciFlow.Analysis.Heat.Evolving.CovariantHeatTerminalSobolevEstimate
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointL2Bound

/-! Uniform Sobolev bounds for the actual Hilbert adjoint on smooth terminal
data, retaining its canonical inclusion into the initial geometric L² space. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Hodge RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- At every positive time separation, one constant bounds the Sobolev lift
of the actual Hilbert adjoint for every smooth terminal datum. The lift is
identified in L² with that adjoint, rather than an independent evolution. -/
theorem exists_oneFormHeatL2_adjoint_sobolev_core_bound
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor (g t) 0 1,
      ∃ Y : TensorHs (g s) 0 1 ((k + 1 : ℕ) : ℝ),
        tensorHsToL2 (tensorResolventL2_isCompactOperator (g s) 0 1)
            (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) Y =
          (oneFormHeatL2 g hst hg hflow).adjoint (SmoothCcTensor.toL2 S) ∧
        ‖Y‖ ≤ C * ‖S‖ := by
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
  have hex := exists_covariant_heat_terminal_sobolev_estimate g' 1 V'
    (sub_pos.mpr hst) hg' hV' k
  obtain ⟨C0, hC0, hterminal⟩ := hex
  obtain ⟨D, hD, hbound⟩ := exists_oneFormAdjointSolution_reference_L2_bound
    g hst hg hflow (g' 0)
  let Q := (covariantHsMetricEquiv (g' 0) (g s) 1 (k + 1)).toContinuousLinearMap
  refine ⟨‖Q‖ * (C0 * D), mul_nonneg (norm_nonneg _) (mul_nonneg hC0 hD), fun S => ?_⟩
  obtain ⟨F, hF0, hs, hd, hb⟩ := exists_smooth_sobolev_adjoint_evolution
    g hst hg hflow (g' 0)
      (compactCovariantTensor (g' 0) (compactTensorToCovariant (g t) S))
  let beta := fun r => compactTensorToCovariant (g' 0) (F (t - r))
  have hFbound (r : ℝ) (hr : r ∈ Icc 0 (t - s)) : ‖F r‖ ≤ D * ‖S‖ := by
    have h := hbound beta hb (t - r) (hmap hr)
    simpa only [beta, sub_sub_cancel, sub_self, hF0,
      compactTensorToCovariant_compactCovariantTensor,
      compactCovariantTensor_compactTensorToCovariant] using h
  have hnorm := hterminal F hs hd (D * ‖S‖) hFbound
  let A := compactTensorToCovariant (g' 0) (F (t - s))
  let Y := ccTensorToHs (g s) 1 ((k + 1 : ℕ) : ℝ) (compactCovariantTensor (g s) A)
  have hQ : Q (ccTensorToHs (g' 0) 1 ((k + 1 : ℕ) : ℝ) (F (t - s))) = Y := by
    rw [show Q = (covariantHsMetricEquiv (g' 0) (g s) 1 (k + 1)).toContinuousLinearMap from rfl]
    rw [ContinuousLinearEquiv.coe_coe, covariantHsMetricEquiv_ccTensorToHs]
    congr 1
    exact (compactCovariantTensor_compactTensorToCovariant (g s)
      (tensorCoreMetricEquiv (g' 0) (g s) 0 1 (F (t - s)))).symm
  refine ⟨Y, ?_, ?_⟩
  · rw [tensorHsToL2_ccTensorToHs]
    have h := hb.toL2_initial_eq_adjoint g hst hg hflow
    simpa only [sub_self, hF0, compactTensorToCovariant_compactCovariantTensor,
      compactCovariantTensor_compactTensorToCovariant] using h
  · have hn := Q.le_opNorm (ccTensorToHs (g' 0) 1 ((k + 1 : ℕ) : ℝ) (F (t - s)))
    rw [hQ] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg Q)).trans_eq (by ring))

end RicciFlow.Analysis.Heat.Evolving
