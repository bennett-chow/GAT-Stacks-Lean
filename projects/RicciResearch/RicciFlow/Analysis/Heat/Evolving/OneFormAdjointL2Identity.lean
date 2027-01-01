/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointExistence
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Propagator
import RicciFlow.Analysis.Sobolev.CovariantL2Pairing
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The constructed classical backward equation is the actual Hilbert-space
adjoint of the geometric L² Hodge propagator on smooth terminal data. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- Any classical backward adjoint solution equals the Hilbert adjoint
at the initial time, using the actual changing metric and volume pairings. -/
theorem IsOneFormAdjointHeatSolution.toL2_initial_eq_adjoint
    {beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (hb : IsOneFormAdjointHeatSolution g s t beta) :
    SmoothCcTensor.toL2 (compactCovariantTensor (g s) (beta s)) =
      (oneFormHeatL2 g hst hg hflow).adjoint
        (SmoothCcTensor.toL2 (compactCovariantTensor (g t) (beta t))) := by
  apply ext_inner_left ℝ
  intro U
  refine (SmoothCcTensor.denseRange_toL2 (g := g s) (r := 0) (s := 1)).induction_on U ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · intro T
    rw [ContinuousLinearMap.adjoint_inner_right, oneFormHeatL2_toL2,
      inner_toL2_eq_integral_inner0S, inner_toL2_eq_integral_inner0S,
      compactTensorToCovariant_compactCovariantTensor,
      compactTensorToCovariant_compactCovariantTensor,
      compactTensorToCovariant_compactCovariantTensor]
    let η := compactTensorToCovariant (g s) T
    have hp := integral_oneForm_adjoint_pairing_eq
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩))
      (oneFormHeatEvolution_isSolution g hst hg hflow η) hb
      (fun r hr x v w => (hflow r ⟨hr.1.le, hr.2.le⟩ x v w).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)) (r := t) ⟨hst.le, le_rfl⟩
    rw [oneFormHeatEvolution_initial] at hp
    exact hp.symm

/-- The Hilbert adjoint maps every smooth terminal datum to an actual
smooth initial covector: it is the endpoint of the constructed classical
backward adjoint solution. This does not assert smoothing for arbitrary L² data. -/
theorem oneFormHeatL2_adjoint_toL2_has_smooth_representative
    (T : SmoothCcTensor (g t) 0 1) :
    ∃ A : Tensor0SField (I := I) (M := M) ∞ 1,
      (oneFormHeatL2 g hst hg hflow).adjoint (SmoothCcTensor.toL2 T) =
        SmoothCcTensor.toL2 (compactCovariantTensor (g s) A) := by
  obtain ⟨beta, hbt, hb⟩ := exists_oneForm_adjoint_heat_solution g hst hg hflow
    (compactTensorToCovariant (g t) T)
  refine ⟨beta s, ?_⟩
  have h := hb.toL2_initial_eq_adjoint g hst hg hflow
  rw [hbt, compactCovariantTensor_compactTensorToCovariant] at h
  exact h.symm

end RicciFlow.Analysis.Heat.Evolving
