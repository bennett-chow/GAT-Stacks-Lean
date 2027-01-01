/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeResolvent
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Strong approximation by native relative scalar resolvents

The scaled resolvents converge strongly to the orthogonal projection onto their
actual closed scalar image. On that image they approximate the identity. The
original physical energy controls the squared approximation error for native H¹ inputs.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scaling the ambient relative resolvent by its rate gives a contraction. -/
theorem norm_smul_scalarRelativeResolvent_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    ‖r • scalarRelativeResolvent g D r hr‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  calc
    r * ‖scalarRelativeResolvent g D r hr‖ ≤ r * (1 / r) :=
      mul_le_mul_of_nonneg_left (scalarRelativeResolvent_norm_le g D r hr) hr.le
    _ = 1 := by field_simp

/-- Scaling the resolvent on its actual closed image also gives a contraction. -/
theorem norm_smul_scalarRelativeImageResolvent_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    ‖r • scalarRelativeImageResolvent g D r hr‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  calc
    r * ‖scalarRelativeImageResolvent g D r hr‖ ≤ r * (1 / r) :=
      mul_le_mul_of_nonneg_left (scalarRelativeImageResolvent_norm_le g D r hr) hr.le
    _ = 1 := by field_simp

/-- The native approximant's energy and penalized displacement are bounded by the input energy. -/
theorem scalarRelativeVariationalSolution_energy_displacement_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
    scalarMinimalEnergy g u u + r * ‖scalarH1ToL2 g u - scalarH1ToL2 g b‖ ^ 2 ≤
      scalarMinimalEnergy g b b := by
  dsimp only
  have h := scalarRelativeVariationalSolution_minimizes g D r hr
    (r • scalarH1ToL2 g b) b
  simp only [scalarVariationalFunctional, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, real_inner_comm]
  nlinarith

/-- The squared scalar approximation error is bounded by native input energy divided by rate. -/
theorem norm_smul_scalarRelativeResolvent_sub_sq_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    ‖r • scalarRelativeResolvent g D r hr (scalarH1ToL2 g b) - scalarH1ToL2 g b‖ ^ 2 ≤
      scalarMinimalEnergy g b b / r := by
  have h := scalarRelativeVariationalSolution_energy_displacement_le g D r hr b
  dsimp only at h
  have hn := scalarMinimalEnergy_nonneg g
    (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b))
  have hj : scalarH1ToL2 g
      (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)) =
      r • scalarRelativeResolvent g D r hr (scalarH1ToL2 g b) := by
    simp only [map_smul, Submodule.coe_smul, scalarRelativeResolvent,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [hj] at h
  apply (le_div_iff₀ hr).mpr
  nlinarith

private theorem scalarRelativeImageResolvent_tendsto_native
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      (r : ℝ) • scalarRelativeImageResolvent g D r r.property (scalarRelativeToL2 g D b))
      atTop (𝓝 (scalarRelativeToL2 g D b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := scalarMinimalEnergy g b b
  let R : Set.Ioi (0 : ℝ) := ⟨max 1 (C / ε ^ 2 + 1), by
    change (0 : ℝ) < max 1 (C / ε ^ 2 + 1)
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  have hcut : C / ε ^ 2 + 1 ≤ (r : ℝ) := (le_max_right _ _).trans hr
  have heps : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hid : C / ε ^ 2 * ε ^ 2 = C := div_mul_cancel₀ _ (ne_of_gt heps)
  have hdiv : C / (r : ℝ) < ε ^ 2 := by
    apply (div_lt_iff₀ r.property).mpr
    nlinarith
  rw [dist_eq_norm]
  have hbnd : ‖(r : ℝ) • scalarRelativeImageResolvent g D r r.property
      (scalarRelativeToL2 g D b) - scalarRelativeToL2 g D b‖ ^ 2 ≤ C / (r : ℝ) := by
    change ‖(r : ℝ) • scalarRelativeResolvent g D r r.property (scalarH1ToL2 g b) -
      scalarH1ToL2 g b‖ ^ 2 ≤ C / (r : ℝ)
    exact norm_smul_scalarRelativeResolvent_sub_sq_le g D r r.property b
  nlinarith

/-- On the actual closed image, the scaled relative resolvent converges strongly to identity. -/
theorem tendsto_smul_scalarRelativeImageResolvent
    (g : SmoothRiemannianMetric I M) (D : Set M) (f : scalarRelativeL2Domain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      (r : ℝ) • scalarRelativeImageResolvent g D r r.property f) atTop (𝓝 f) := by
  have heq : Equicontinuous (fun (r : Set.Ioi (0 : ℝ)) (f : scalarRelativeL2Domain g D) =>
      (r : ℝ) • scalarRelativeImageResolvent g D r r.property f) := by
    apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
    intro x y r
    rw [dist_eq_norm, ← smul_sub, ← map_sub]
    calc
      ‖(r : ℝ) • scalarRelativeImageResolvent g D r r.property (x - y)‖ ≤
          ‖(r : ℝ) • scalarRelativeImageResolvent g D r r.property‖ * ‖x - y‖ :=
        ((r.val • scalarRelativeImageResolvent g D r r.property).le_opNorm (x - y))
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right
        (norm_smul_scalarRelativeImageResolvent_le g D r r.property) (norm_nonneg (x - y))
      _ = id (dist x y) := by rw [dist_eq_norm, one_mul, id_eq]
  exact (scalarRelativeToL2_denseRange g D).induction_on f
    (heq.isClosed_setOfPred_tendsto continuous_id)
    (scalarRelativeImageResolvent_tendsto_native g D)

/-- Ambient approximants converge to the orthogonal projection onto the actual closed image. -/
theorem tendsto_smul_scalarRelativeResolvent
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      (r : ℝ) • scalarRelativeResolvent g D r r.property f) atTop
      (𝓝 ((scalarRelativeL2Domain g D).subtypeL
        ((scalarRelativeL2Domain g D).orthogonalProjectionOnto f))) := by
  have h := (scalarRelativeL2Domain g D).subtypeL.continuous.continuousAt.tendsto.comp
    (tendsto_smul_scalarRelativeImageResolvent g D
      ((scalarRelativeL2Domain g D).orthogonalProjectionOnto f))
  convert h using 1
  funext r
  rw [scalarRelativeResolvent_projection g D r r.property]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul]

/-- The closed scalar image of the full native domain is all physical L². -/
@[simp] theorem scalarRelativeL2Domain_univ (g : SmoothRiemannianMetric I M) :
    scalarRelativeL2Domain g Set.univ = ⊤ := by
  rw [← scalarRelativeResolvent_range_closure g Set.univ 1 zero_lt_one,
    scalarRelativeResolvent_univ]
  exact (Submodule.dense_iff_topologicalClosure_eq_top
    (s := (scalarResolvent g 1 zero_lt_one).range)).mp
      (scalarResolvent_denseRange g 1 zero_lt_one)

/-- For the full native form, the scaled scalar resolvent converges strongly to identity. -/
theorem tendsto_smul_scalarResolvent (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      (r : ℝ) • scalarResolvent g r r.property f) atTop (𝓝 f) := by
  have h := tendsto_smul_scalarRelativeResolvent g Set.univ f
  have hf : f ∈ scalarRelativeL2Domain g Set.univ := by simp only [scalarRelativeL2Domain_univ,
    Submodule.mem_top]
  have hp : (scalarRelativeL2Domain g Set.univ).subtypeL
      ((scalarRelativeL2Domain g Set.univ).orthogonalProjectionOnto f) = f :=
    congrArg (scalarRelativeL2Domain g Set.univ).subtypeL
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨f, hf⟩ : scalarRelativeL2Domain g Set.univ))
  rw [hp] at h
  convert h using 1
  funext r
  exact congrArg (fun R : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) => (r : ℝ) • R f)
    (scalarRelativeResolvent_univ g r r.property).symm

/-- Every whole positive-rate sequence tending to infinity has the same ambient projection limit. -/
theorem tendsto_smul_scalarRelativeResolvent_sequence
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (r : ℕ → Set.Ioi (0 : ℝ))
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => (r n : ℝ) • scalarRelativeResolvent g D (r n) (r n).property f) atTop
      (𝓝 ((scalarRelativeL2Domain g D).subtypeL
        ((scalarRelativeL2Domain g D).orthogonalProjectionOnto f))) :=
  (tendsto_smul_scalarRelativeResolvent g D f).comp hr

/-- Scaling does not change the zero resolvent of the empty relative domain. -/
theorem smul_scalarRelativeResolvent_empty (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : r • scalarRelativeResolvent g ∅ r hr = 0 := by
  rw [scalarRelativeResolvent_empty, smul_zero]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
