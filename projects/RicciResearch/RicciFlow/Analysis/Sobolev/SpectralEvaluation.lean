/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralContinuousRealization
import RicciFlow.Analysis.Sobolev.SpectralDirectionalDerivative
import RicciFlow.Analysis.Calculus.ContinuousLinearMapFrechet
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness

/-! Point evaluation on scalar Sobolev spaces, retaining its actual scalar
realization and the operator norm in its dependence on the manifold point. -/

noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Point evaluation of the canonical continuous representative, at any
integer Sobolev order strictly above half the dimension. -/
def scalarHsEvaluation (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (y : M) :
    TensorHs g 0 0 (k : ℝ) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ y).comp ((scalarHsToContinuous g).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0) (by exact_mod_cast hk)))

/-- Evaluation of an embedded smooth function is its original value. -/
theorem scalarHsEvaluation_smoothScalarToHs (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (y : M) (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsEvaluation g k hk y (smoothScalarToHs g (k : ℝ) u) = u y := by
  change scalarHsToContinuous g (tensorHsInclusion _ (smoothScalarToHs g _ u)) y = _
  rw [tensorHsInclusion_smoothScalarToHs, scalarHsToContinuous_smoothScalarToHs]
  rfl

private theorem evaluation_bound (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖scalarHsEvaluation g k hk y‖ ≤ C := by
  let J := (scalarHsToContinuous g).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast hk))
  refine ⟨‖J‖, norm_nonneg _, fun y => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  exact (ContinuousMap.norm_coe_le_norm (J u) y).trans (J.le_opNorm u)

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_chart_frame (p : M) {z : E} (hz : z ∈ (extChartAt I p).target) :
    ∃ X : Fin (Module.finrank ℝ E) →
        ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      ∀ᶠ w in 𝓝 z, w ∈ (extChartAt I p).target ∧
        ∀ i, X i ((extChartAt I p).symm w) =
          tangentConstInChart p (Module.finBasis ℝ E i) ((extChartAt I p).symm w) := by
  classical
  let y := (extChartAt I p).symm z
  have hy : y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target hz
  have hex (i : Fin (Module.finrank ℝ E)) :=
    CheegerGromovCompactness.exists_section_eqOn_compact (I := I) p
      (Module.finBasis ℝ E i) (isCompact_singleton (x := y))
      (show {y} ⊆ (chartAt H p).source by simpa using hy)
  choose X hX using hex
  refine ⟨X, ?_⟩
  have hsymm : ContinuousAt (extChartAt I p).symm z :=
    (continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  have heq : ∀ᶠ q in 𝓝 y, ∀ i, X i q =
      tangentConstInChart p (Module.finBasis ℝ E i) q := by
    rw [Filter.eventually_all]
    intro i
    simpa only [nhdsSet_singleton] using hX i
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz, hsymm.eventually heq]
    with w hw hew
  exact ⟨hw, hew⟩

private def chartEvaluationDerivative (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (z : E) :
    E →L[ℝ] TensorHs g 0 0 ((k + 1 : ℕ) : ℝ) →L[ℝ] ℝ :=
  ∑ i, ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.smulRight
    ((scalarHsEvaluation g k hk ((extChartAt I p).symm z)).comp
      (scalarHsDirectionalDerivative g (X i) k))

private theorem chartEvaluationDerivative_realization (g : SmoothRiemannianMetric I M)
    (k : ℕ) (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {z : E} (hz : z ∈ (extChartAt I p).target)
    (hX : ∀ i, X i ((extChartAt I p).symm z) =
      tangentConstInChart p (Module.finBasis ℝ E i) ((extChartAt I p).symm z))
    (u : C^∞⟮I, M; ℝ⟯) :
    (chartEvaluationDerivative g k hk p X z).flip (smoothScalarToHs g ((k + 1 : ℕ) : ℝ) u) =
      fderiv ℝ (fun w => u ((extChartAt I p).symm w)) z := by
  have hy : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target hz
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) u ((extChartAt I p).symm z) :=
    u.contMDiff.mdifferentiable (by simp) _
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      scalarHsEvaluation g k hk ((extChartAt I p).symm z)
        (scalarHsDirectionalDerivative g (X i) k
          (smoothScalarToHs g ((k + 1 : ℕ) : ℝ) u)) =
        fderiv ℝ (fun w => u ((extChartAt I p).symm w)) z (Module.finBasis ℝ E i) := by
    let d : C^∞⟮I, M; ℝ⟯ :=
      ⟨tangentSectionAction (X i) u, tangentSectionAction_contMDiff (X i) u.contMDiff⟩
    have he : scalarHsDirectionalDerivative g (X i) k
        (smoothScalarToHs g ((k + 1 : ℕ) : ℝ) u) = smoothScalarToHs g (k : ℝ) d :=
      scalarHsDirectionalDerivative_smoothScalarToHs g (X i) k u
    rw [he, scalarHsEvaluation_smoothScalarToHs]
    change mfderiv I 𝓘(ℝ, ℝ) u ((extChartAt I p).symm z)
      (X i ((extChartAt I p).symm z)) = _
    rw [hX i]
    have h := mvfderiv_tangentConstInChart_eq_fderiv hy hd (Module.finBasis ℝ E i)
    change mfderiv I 𝓘(ℝ, ℝ) u ((extChartAt I p).symm z)
      (tangentConstInChart p (Module.finBasis ℝ E i) ((extChartAt I p).symm z)) =
      fderiv ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) p u)
        (extChartAt I p ((extChartAt I p).symm z)) (Module.finBasis ℝ E i) at h
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp, Function.comp_def, id_eq,
      (extChartAt I p).right_inv hz] using h
  ext v
  simp only [chartEvaluationDerivative, ContinuousLinearMap.flip_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul, hcoord]
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem chartEvaluationDerivative_hasFDerivAt (g : SmoothRiemannianMetric I M)
    (k : ℕ) (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {z : E} (hz : z ∈ (extChartAt I p).target)
    (hX : ∀ i, X i ((extChartAt I p).symm z) =
      tangentConstInChart p (Module.finBasis ℝ E i) ((extChartAt I p).symm z))
    (u : C^∞⟮I, M; ℝ⟯) :
    HasFDerivAt (fun w => scalarHsEvaluation g (k + 1) (by omega)
      ((extChartAt I p).symm w) (smoothScalarToHs g ((k + 1 : ℕ) : ℝ) u))
      ((chartEvaluationDerivative g k hk p X z).flip
        (smoothScalarToHs g ((k + 1 : ℕ) : ℝ) u)) z := by
  rw [chartEvaluationDerivative_realization g k hk p X hz hX u]
  simp only [scalarHsEvaluation_smoothScalarToHs]
  have hy : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target hz
  have hd := writtenInExtChartAt_diffAt hy hz rfl
    (u.contMDiff.mdifferentiable (by simp) ((extChartAt I p).symm z))
  have he : writtenInExtChartAt I 𝓘(ℝ, ℝ) p u =
      (fun w => u ((extChartAt I p).symm w)) := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp]
    rfl
  rw [he] at hd
  exact hd.hasFDerivAt

private theorem chartEvaluationDerivative_bound (g : SmoothRiemannianMetric I M)
    (k : ℕ) (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖chartEvaluationDerivative g k hk p X z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := evaluation_bound g k hk
  refine ⟨∑ i, ‖((Module.finBasis ℝ E).coord i).toContinuousLinearMap‖ *
    (C * ‖scalarHsDirectionalDerivative g (X i) k‖),
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg _))), fun z => ?_⟩
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.norm_smulRight_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

private theorem chartEvaluationDerivative_contDiffOn (g : SmoothRiemannianMetric I M)
    (k : ℕ) (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (n : ℕ)
    (hf : ContDiffOn ℝ n (fun z => scalarHsEvaluation g k hk ((extChartAt I p).symm z))
      (extChartAt I p).target) :
    ContDiffOn ℝ n (chartEvaluationDerivative g k hk p X) (extChartAt I p).target := by
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.smulRight (hf.clm_comp contDiffOn_const)

private theorem evaluation_chart_continuous (g : SmoothRiemannianMetric I M)
    (k : ℕ) (hk : Module.finrank ℝ E / 2 + 1 ≤ k) (p : M) :
    ContinuousOn (fun z => scalarHsEvaluation g (k + 1) (by omega)
      ((extChartAt I p).symm z)) (extChartAt I p).target := by
  intro z hz
  obtain ⟨X, hX⟩ := exists_chart_frame p hz
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hX
  obtain ⟨C, hC, hbound⟩ := chartEvaluationDerivative_bound g k hk p X
  apply ContinuousAt.continuousWithinAt
  apply ContinuousLinearMap.continuousAt_of_hasFDerivAt_apply_of_denseRange
    (smoothScalarToHs_denseRange g (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))
    hr hC
  · intro w hw u
    exact chartEvaluationDerivative_hasFDerivAt g k hk p X (hb hw).1 (hb hw).2 u
  · exact fun w _ => hbound w

/-- Point evaluation is Cn in operator norm on H^(floor(dim/2)+n+2).
The spare derivative permits a direct local mean-value proof of the base
continuity statement. No differentiability of a chosen representative is assumed. -/
theorem scalarHsEvaluation_contDiffOn_chart (g : SmoothRiemannianMetric I M)
    (n : ℕ) (p : M) :
    ContDiffOn ℝ n (fun z => scalarHsEvaluation g (Module.finrank ℝ E / 2 + 1 + n + 1)
      (by omega) ((extChartAt I p).symm z)) (extChartAt I p).target := by
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (evaluation_chart_continuous g _ (by omega) p)
  | succ n ih =>
    intro z hz
    obtain ⟨X, hX⟩ := exists_chart_frame p hz
    obtain ⟨U, hUs, hU, hzU⟩ := mem_nhds_iff.mp hX
    let k := Module.finrank ℝ E / 2 + 1 + n + 1
    have hk : Module.finrank ℝ E / 2 + 1 ≤ k := by omega
    let B := chartEvaluationDerivative g k hk p X
    have hB : ContDiffOn ℝ n B (extChartAt I p).target :=
      chartEvaluationDerivative_contDiffOn g k hk p X n ih
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ((n : ℕ∞ω) + 1)
      (fun z => scalarHsEvaluation g (k + 1) (by omega) ((extChartAt I p).symm z)) z
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨B, ⟨U, hU.mem_nhds hzU, ?_⟩,
      hB.contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)⟩
    intro w hw
    apply ContinuousLinearMap.hasFDerivAt_of_hasFDerivAt_apply_of_denseRange
      (smoothScalarToHs_denseRange g (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))
      (hB.continuousOn.continuousAt ((isOpen_extChartAt_target p).mem_nhds (hUs hw).1))
    filter_upwards [hU.mem_nhds hw] with q hq
    intro u
    exact chartEvaluationDerivative_hasFDerivAt g k hk p X (hUs hq).1 (hUs hq).2 u

/-- The same finite regularity is intrinsic on the target manifold and is
measured in the operator norm on the indicated fixed Sobolev space. -/
theorem scalarHsEvaluation_contMDiff (g : SmoothRiemannianMetric I M) (n : ℕ) :
    ContMDiff I 𝓘(ℝ, TensorHs g 0 0
      ((Module.finrank ℝ E / 2 + 1 + n + 1 : ℕ) : ℝ) →L[ℝ] ℝ) n
      (scalarHsEvaluation g (Module.finrank ℝ E / 2 + 1 + n + 1) (by omega)) := by
  intro y
  apply (contMDiffAt_iff_source_of_mem_source (I := I)
    (mem_chart_source H y)).mpr
  have h := (scalarHsEvaluation_contDiffOn_chart g n y).contDiffAt
    ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  exact h.contMDiffAt.contMDiffWithinAt

end RicciFlow.Analysis
