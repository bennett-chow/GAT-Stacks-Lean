/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeResolventApproximation

/-!
# Native H¹ and physical-energy approximation by relative resolvents

The original native solution applied to the scaled scalar realization converges
in the original relative H¹ norm. Its physical energy converges and its residual
energy vanishes, on the same domain and with no supplied convergence assumption.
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

/-- The original energy decreases under native resolvent approximation. -/
theorem scalarRelativeVariationalSolution_smul_energy_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b))
        (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)) ≤
      scalarMinimalEnergy g b b := by
  have h := scalarRelativeVariationalSolution_energy_displacement_le g D r hr b
  dsimp only at h
  have hn := mul_nonneg hr.le (sq_nonneg ‖scalarH1ToL2 g
    (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)) - scalarH1ToL2 g b‖)
  linarith

/-- The native approximation contracts the original relative H¹ norm. -/
theorem scalarRelativeVariationalSolution_smul_norm_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    ‖scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)‖ ≤ ‖b‖ := by
  let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
  have he := scalarRelativeVariationalSolution_smul_energy_le g D r hr b
  have hu := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g u
  have hb := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g b
  rw [Submodule.norm_coe] at hu hb
  have hj : ‖scalarH1ToL2 g u‖ ≤ ‖scalarH1ToL2 g b‖ := by
    have h := (r • scalarRelativeResolvent g D r hr).le_opNorm (scalarH1ToL2 g b)
    have h' := mul_le_mul_of_nonneg_right (norm_smul_scalarRelativeResolvent_le g D r hr)
      (norm_nonneg (scalarH1ToL2 g b))
    have hx : scalarH1ToL2 g u = r • scalarRelativeResolvent g D r hr (scalarH1ToL2 g b) := by
      simp only [u, map_smul, Submodule.coe_smul, scalarRelativeResolvent,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hx]
    exact h.trans (by simpa only [one_mul] using h')
  change scalarMinimalEnergy g u u ≤ scalarMinimalEnergy g b b at he
  nlinarith [norm_nonneg u, norm_nonneg b, norm_nonneg (scalarH1ToL2 g u),
    norm_nonneg (scalarH1ToL2 g b)]

/-- The native approximation has operator norm at most one on the relative H¹ domain. -/
theorem norm_scalarRelativeVariationalSolution_smul_comp_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r) :
    ‖(scalarRelativeVariationalSolution g D r hr).comp
      (r • ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro b
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, Submodule.subtypeL_apply,
    one_mul] using scalarRelativeVariationalSolution_smul_norm_le g D r hr b

/-- At rate one, the relative native solution is the actual scalar inclusion's adjoint. -/
theorem scalarRelativeVariationalSolution_one (g : SmoothRiemannianMetric I M) (D : Set M) :
    scalarRelativeVariationalSolution g D 1 zero_lt_one =
      ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL).adjoint := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := scalarRelativeVariationalSolution_spec g D 1 zero_lt_one f b
  change ⟪scalarRelativeVariationalSolution g D 1 zero_lt_one f, b⟫_ℝ -
    ⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D 1 zero_lt_one f), scalarH1ToL2 g b⟫_ℝ +
      1 * ⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D 1 zero_lt_one f),
        scalarH1ToL2 g b⟫_ℝ = ⟪f, scalarH1ToL2 g b⟫_ℝ at h
  change ⟪scalarRelativeVariationalSolution g D 1 zero_lt_one f, b⟫_ℝ =
    ⟪f, scalarH1ToL2 g b⟫_ℝ
  linarith

/-- The actual rate-one solution has dense range in the original relative H¹ domain. -/
theorem scalarRelativeVariationalSolution_one_denseRange
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    DenseRange (scalarRelativeVariationalSolution g D 1 zero_lt_one) := by
  rw [scalarRelativeVariationalSolution_one]
  let J := (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  have hi : Function.Injective J := scalarRelativeFormDomain_scalarH1ToL2_injective g D
  have h := J.orthogonal_ker
  rw [LinearMap.ker_eq_bot.mpr hi, Submodule.bot_orthogonal_eq_top] at h
  exact (Submodule.dense_iff_topologicalClosure_eq_top (s := J.adjoint.range)).mpr h.symm

/-- On the rate-one range, the approximation error is a native solution with fixed forcing. -/
theorem scalarRelativeVariationalSolution_smul_residual
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    let b := scalarRelativeVariationalSolution g D 1 zero_lt_one f
    b - scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b) =
      scalarRelativeVariationalSolution g D r hr (f - scalarH1ToL2 g b) := by
  dsimp only
  apply (scalarRelativeVariationalSolution_eq_iff g D r hr _ _).mpr
  intro v
  have h1 := scalarRelativeVariationalSolution_spec g D 1 zero_lt_one f v
  have hr' := scalarRelativeVariationalSolution_spec g D r hr
    (r • scalarH1ToL2 g (scalarRelativeVariationalSolution g D 1 zero_lt_one f)) v
  simp only [Submodule.coe_sub, map_sub, sub_apply, inner_sub_left,
    real_inner_smul_left] at hr' ⊢
  nlinarith

/-- For rates at least one, the squared native H¹ solution norm has the inverse-rate bound. -/
theorem scalarRelativeVariationalSolution_norm_sq_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r) (h1 : 1 ≤ r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖scalarRelativeVariationalSolution g D r hr f‖ ^ 2 ≤ ‖f‖ ^ 2 / r := by
  have hc := scalarRelativeFormDomain_coercivity g D r
    (scalarRelativeVariationalSolution g D r hr f)
  rw [min_eq_left h1, one_mul] at hc
  have he := scalarRelativeVariationalSolution_energy g D r hr f
  have hi := real_inner_le_norm f (scalarRelativeResolvent g D r hr f)
  have hj := mul_le_mul_of_nonneg_left (scalarRelativeResolvent_norm_apply_le g D r hr f)
    (norm_nonneg f)
  change ‖scalarRelativeVariationalSolution g D r hr f‖ ^ 2 ≤
    scalarMinimalEnergy g (scalarRelativeVariationalSolution g D r hr f)
      (scalarRelativeVariationalSolution g D r hr f) +
      r * ‖scalarRelativeResolvent g D r hr f‖ ^ 2 at hc
  calc
    ‖scalarRelativeVariationalSolution g D r hr f‖ ^ 2 ≤ ‖f‖ * (‖f‖ / r) := by linarith
    _ = ‖f‖ ^ 2 / r := by ring

private theorem scalarRelativeVariationalSolution_tendsto_zero
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => scalarRelativeVariationalSolution g D r r.property f)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := ‖f‖ ^ 2
  let R : Set.Ioi (0 : ℝ) := ⟨max 1 (C / ε ^ 2 + 1), by
    change (0 : ℝ) < max 1 (C / ε ^ 2 + 1)
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  have h1 : 1 ≤ (r : ℝ) := (le_max_left _ _).trans hr
  have hcut : C / ε ^ 2 + 1 ≤ (r : ℝ) := (le_max_right _ _).trans hr
  have heps : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hid : C / ε ^ 2 * ε ^ 2 = C := div_mul_cancel₀ _ (ne_of_gt heps)
  have hdiv : C / (r : ℝ) < ε ^ 2 := by
    apply (div_lt_iff₀ r.property).mpr
    nlinarith
  rw [dist_zero_right]
  have hbnd := scalarRelativeVariationalSolution_norm_sq_le g D r r.property h1 f
  change ‖scalarRelativeVariationalSolution g D r r.property f‖ ^ 2 ≤ C / (r : ℝ) at hbnd
  nlinarith

/-- The same native relative approximants converge in the original H¹ norm. -/
theorem tendsto_scalarRelativeVariationalSolution_smul
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g b))
      atTop (𝓝 b) := by
  have heq : Equicontinuous (fun (r : Set.Ioi (0 : ℝ)) (b : scalarRelativeFormDomain g D) =>
      scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g b)) := by
    apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
    intro x y r
    rw [dist_eq_norm, ← map_sub, ← smul_sub, ← map_sub, ← Submodule.coe_sub]
    simpa only [id_eq, dist_eq_norm] using
      scalarRelativeVariationalSolution_smul_norm_le g D r r.property (x - y)
  refine (scalarRelativeVariationalSolution_one_denseRange g D).induction_on b
    (heq.isClosed_setOfPred_tendsto continuous_id) ?_
  intro f
  let a := scalarRelativeVariationalSolution g D 1 zero_lt_one f
  have hz := scalarRelativeVariationalSolution_tendsto_zero g D (f - scalarH1ToL2 g a)
  have ht := tendsto_const_nhds.sub hz (a := a)
  rw [sub_zero] at ht
  convert ht using 1
  funext r
  have h := scalarRelativeVariationalSolution_smul_residual g D r r.property f
  dsimp only at h
  change a - scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g a) =
    scalarRelativeVariationalSolution g D r r.property (f - scalarH1ToL2 g a) at h
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using (sub_eq_iff_eq_add.mp h).symm)

/-- The physical energy of the native approximants converges to the input's physical energy. -/
theorem tendsto_scalarRelativeVariationalSolution_smul_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g b))
        (scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g b)))
      atTop (𝓝 (scalarMinimalEnergy g b b)) := by
  have hc : Continuous (fun a : TensorH1Compl g 0 0 => scalarMinimalEnergy g a a) :=
    (scalarMinimalEnergy g).continuous.clm_apply continuous_id
  exact hc.continuousAt.tendsto.comp
    ((scalarRelativeFormDomain g D).subtypeL.continuous.continuousAt.tendsto.comp
      (tendsto_scalarRelativeVariationalSolution_smul g D b))

/-- The original energy of the same native approximation residual tends to zero. -/
theorem tendsto_scalarRelativeVariationalSolution_smul_residual_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g b) - b)
        (scalarRelativeVariationalSolution g D r r.property ((r : ℝ) • scalarH1ToL2 g b) - b))
      atTop (𝓝 0) := by
  have hc : Continuous (fun a : TensorH1Compl g 0 0 => scalarMinimalEnergy g a a) :=
    (scalarMinimalEnergy g).continuous.clm_apply continuous_id
  have ht := (tendsto_scalarRelativeVariationalSolution_smul g D b).sub
    (tendsto_const_nhds (x := b))
  have h := hc.continuousAt.tendsto.comp
    ((scalarRelativeFormDomain g D).subtypeL.continuous.continuousAt.tendsto.comp ht)
  simpa only [Function.comp_def, Submodule.subtypeL_apply, Submodule.coe_sub,
    sub_self, Submodule.coe_zero, map_zero, zero_apply] using h

/-- Every diverging positive-rate sequence gives convergence in the same relative H¹ domain. -/
theorem tendsto_scalarRelativeVariationalSolution_smul_sequence
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D)
    (r : ℕ → Set.Ioi (0 : ℝ)) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => scalarRelativeVariationalSolution g D (r n) (r n).property
      ((r n : ℝ) • scalarH1ToL2 g b)) atTop (𝓝 b) :=
  (tendsto_scalarRelativeVariationalSolution_smul g D b).comp hr

/-- Full-domain native resolvent approximants converge in the original global H¹ completion. -/
theorem tendsto_scalarVariationalSolution_smul (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarVariationalSolution g r r.property ((r : ℝ) • scalarH1ToL2 g b)) atTop (𝓝 b) := by
  let b' : scalarRelativeFormDomain g Set.univ := ⟨b, by simp⟩
  have h := (scalarRelativeFormDomain g Set.univ).subtypeL.continuous.continuousAt.tendsto.comp
    (tendsto_scalarRelativeVariationalSolution_smul g Set.univ b')
  convert h using 1 <;> try rfl
  funext r
  exact (congrArg (fun A : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorH1Compl g 0 0 =>
    A ((r : ℝ) • scalarH1ToL2 g b))
      (scalarRelativeVariationalSolution_univ g r r.property)).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
