/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The native scalar variational resolvent

The original minimal scalar energy and actual-volume L² pairing produce a
coercive form on the native H¹ completion at each positive real rate.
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

/-- The minimal scalar energy shifted by the actual-volume L² pairing. -/
def scalarShiftedEnergy (g : SmoothRiemannianMetric I M) (r : ℝ) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 →L[ℝ] ℝ :=
  scalarMinimalEnergy g + r •
    ((innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] ℝ).bilinearComp
        (scalarH1ToL2 g) (scalarH1ToL2 g) :
      TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 →L[ℝ] ℝ)

/-- The shifted form uses the original energy with coefficient one. -/
theorem scalarShiftedEnergy_apply (g : SmoothRiemannianMetric I M) (r : ℝ)
    (a b : TensorH1Compl g 0 0) :
    scalarShiftedEnergy g r a b = scalarMinimalEnergy g a b +
      r * ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ := rfl

/-- The shifted scalar form is symmetric. -/
theorem scalarShiftedEnergy_symm (g : SmoothRiemannianMetric I M) (r : ℝ)
    (a b : TensorH1Compl g 0 0) :
    scalarShiftedEnergy g r a b = scalarShiftedEnergy g r b a := by
  simp only [scalarShiftedEnergy_apply, scalarMinimalEnergy_symm g a b,
    real_inner_comm (scalarH1ToL2 g a)]

/-- The shifted norm controls the original H¹ norm with an explicit lower factor. -/
theorem scalarShiftedEnergy_coercivity (g : SmoothRiemannianMetric I M) (r : ℝ)
    (a : TensorH1Compl g 0 0) :
    min 1 r * ‖a‖ ^ 2 ≤ scalarShiftedEnergy g r a a := by
  rw [scalarShiftedEnergy_apply, real_inner_self_eq_norm_sq]
  have hnorm := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
  have he := scalarMinimalEnergy_nonneg g a
  rw [← hnorm]
  rcases le_total 1 r with hr | hr
  · rw [min_eq_left hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖scalarH1ToL2 g a‖)]
  · rw [min_eq_right hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) he]

/-- Every positive shift gives a coercive form on the native H¹ completion. -/
theorem scalarShiftedEnergy_isCoercive (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : IsCoercive (scalarShiftedEnergy g r) := by
  refine ⟨min 1 r, lt_min zero_lt_one hr, fun a => ?_⟩
  simpa only [pow_two, mul_assoc] using scalarShiftedEnergy_coercivity g r a

/-- The canonical native H¹ solution of the shifted scalar variational equation. -/
def scalarVariationalSolution (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorH1Compl g 0 0 :=
  let e := (scalarShiftedEnergy_isCoercive g r hr).continuousLinearEquivOfBilin
  e.symm.toContinuousLinearMap.comp (scalarH1ToL2 g).adjoint

/-- The scalar resolvent is the actual L² realization of the produced H¹ solution. -/
def scalarResolvent (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (scalarH1ToL2 g).comp (scalarVariationalSolution g r hr)

/-- The variational solution satisfies the literal original energy equation. -/
theorem scalarVariationalSolution_spec (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (b : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g (scalarVariationalSolution g r hr f) b +
      r * ⟪scalarH1ToL2 g (scalarVariationalSolution g r hr f), scalarH1ToL2 g b⟫_ℝ =
        ⟪f, scalarH1ToL2 g b⟫_ℝ := by
  let hco := scalarShiftedEnergy_isCoercive g r hr
  change scalarShiftedEnergy g r
    (hco.continuousLinearEquivOfBilin.symm ((scalarH1ToL2 g).adjoint f)) b = _
  rw [← hco.continuousLinearEquivOfBilin_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

/-- The original weak equation uniquely determines the native solution. -/
theorem scalarVariationalSolution_eq_iff (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) :
    a = scalarVariationalSolution g r hr f ↔
      ∀ b, scalarMinimalEnergy g a b +
        r * ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = ⟪f, scalarH1ToL2 g b⟫_ℝ := by
  refine ⟨fun h b => h ▸ scalarVariationalSolution_spec g r hr f b, fun h => ?_⟩
  let hco := scalarShiftedEnergy_isCoercive g r hr
  apply hco.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro b
  rw [hco.continuousLinearEquivOfBilin_apply, hco.continuousLinearEquivOfBilin_apply]
  exact (h b).trans (scalarVariationalSolution_spec g r hr f b).symm

/-- Testing the weak equation against its own solution gives the exact energy identity. -/
theorem scalarVariationalSolution_energy (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    scalarMinimalEnergy g (scalarVariationalSolution g r hr f)
        (scalarVariationalSolution g r hr f) + r * ‖scalarResolvent g r hr f‖ ^ 2 =
      ⟪f, scalarResolvent g r hr f⟫_ℝ := by
  simpa only [scalarResolvent, ContinuousLinearMap.comp_apply, real_inner_self_eq_norm_sq] using
    scalarVariationalSolution_spec g r hr f (scalarVariationalSolution g r hr f)

/-- The physical L² norm of the resolvent has the exact reciprocal-rate bound. -/
theorem scalarResolvent_norm_apply_le (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖scalarResolvent g r hr f‖ ≤ ‖f‖ / r := by
  apply (le_div_iff₀ hr).mpr
  by_cases hz : scalarResolvent g r hr f = 0
  · simp only [hz, norm_zero, zero_mul]
    exact norm_nonneg f
  have hp := norm_pos_iff.mpr hz
  have he := scalarVariationalSolution_energy g r hr f
  have hn := scalarMinimalEnergy_nonneg g (scalarVariationalSolution g r hr f)
  have hi := real_inner_le_norm f (scalarResolvent g r hr f)
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith

/-- A safe native H¹ bound follows from the explicit coercivity constant. -/
theorem scalarVariationalSolution_norm_le (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖scalarVariationalSolution g r hr f‖ ≤ ‖f‖ / min 1 r := by
  have hc : 0 < min 1 r := lt_min zero_lt_one hr
  apply (le_div_iff₀ hc).mpr
  by_cases hz : scalarVariationalSolution g r hr f = 0
  · simp only [hz, norm_zero, zero_mul]
    exact norm_nonneg f
  have hp := norm_pos_iff.mpr hz
  have he := scalarVariationalSolution_energy g r hr f
  have hco := scalarShiftedEnergy_coercivity g r (scalarVariationalSolution g r hr f)
  rw [scalarShiftedEnergy_apply, real_inner_self_eq_norm_sq] at hco
  have hj := norm_scalarH1ToL2_apply_le g (scalarVariationalSolution g r hr f)
  have hi := (real_inner_le_norm f (scalarResolvent g r hr f)).trans
    (mul_le_mul_of_nonneg_left hj (norm_nonneg f))
  apply (mul_le_mul_iff_left₀ hp).mp
  change min 1 r * ‖scalarVariationalSolution g r hr f‖ ^ 2 ≤
    scalarMinimalEnergy g (scalarVariationalSolution g r hr f)
      (scalarVariationalSolution g r hr f) + r * ‖scalarResolvent g r hr f‖ ^ 2 at hco
  nlinarith

/-- The scalar resolvent is bounded by the reciprocal of its positive rate. -/
theorem scalarResolvent_norm_le (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : ‖scalarResolvent g r hr‖ ≤ 1 / r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
    scalarResolvent_norm_apply_le g r hr f

/-- The original scalar Dirichlet functional with physical L² forcing. -/
def scalarVariationalFunctional (g : SmoothRiemannianMetric I M) (r : ℝ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (a : TensorH1Compl g 0 0) : ℝ :=
  scalarMinimalEnergy g a a + r * ‖scalarH1ToL2 g a‖ ^ 2 -
    2 * ⟪f, scalarH1ToL2 g a⟫_ℝ

/-- The exact excess functional is the shifted energy of the same native H¹ residual. -/
theorem scalarVariationalFunctional_difference (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) :
    scalarVariationalFunctional g r f a =
      scalarVariationalFunctional g r f (scalarVariationalSolution g r hr f) +
        scalarMinimalEnergy g (a - scalarVariationalSolution g r hr f)
          (a - scalarVariationalSolution g r hr f) +
        r * ‖scalarH1ToL2 g (a - scalarVariationalSolution g r hr f)‖ ^ 2 := by
  have h := scalarVariationalSolution_spec g r hr f a
  have hs := scalarVariationalSolution_spec g r hr f (scalarVariationalSolution g r hr f)
  rw [real_inner_self_eq_norm_sq] at hs
  rw [scalarMinimalEnergy_symm, real_inner_comm] at h
  simp only [scalarVariationalFunctional, map_sub, sub_apply,
    norm_sub_sq_real]
  rw [scalarMinimalEnergy_symm g (scalarVariationalSolution g r hr f) a]
  nlinarith

/-- The produced solution globally minimizes the original variational functional. -/
theorem scalarVariationalSolution_minimizes (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) :
    scalarVariationalFunctional g r f (scalarVariationalSolution g r hr f) ≤
      scalarVariationalFunctional g r f a := by
  rw [scalarVariationalFunctional_difference g r hr f a]
  have hn := scalarMinimalEnergy_nonneg g (a - scalarVariationalSolution g r hr f)
  have hp := mul_nonneg hr.le (sq_nonneg ‖scalarH1ToL2 g
    (a - scalarVariationalSolution g r hr f)‖)
  linarith

/-- Equality in minimization occurs precisely at the produced native solution. -/
theorem scalarVariationalFunctional_eq_min_iff (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) :
    scalarVariationalFunctional g r f a =
      scalarVariationalFunctional g r f (scalarVariationalSolution g r hr f) ↔
        a = scalarVariationalSolution g r hr f := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hd := scalarVariationalFunctional_difference g r hr f a
  have hc := scalarShiftedEnergy_coercivity g r (a - scalarVariationalSolution g r hr f)
  rw [scalarShiftedEnergy_apply, real_inner_self_eq_norm_sq] at hc
  have hm : 0 < min 1 r := lt_min zero_lt_one hr
  have hn : ‖a - scalarVariationalSolution g r hr f‖ ^ 2 = 0 := by
    have : min 1 r * ‖a - scalarVariationalSolution g r hr f‖ ^ 2 ≤ 0 := by linarith
    by_contra hne
    have hp : 0 < ‖a - scalarVariationalSolution g r hr f‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    linarith [mul_pos hm hp]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

/-- The physical scalar resolvent is symmetric for the actual L² inner product. -/
theorem scalarResolvent_inner (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ⟪scalarResolvent g r hr f, h⟫_ℝ = ⟪f, scalarResolvent g r hr h⟫_ℝ := by
  have hf := scalarVariationalSolution_spec g r hr f (scalarVariationalSolution g r hr h)
  have hh := scalarVariationalSolution_spec g r hr h (scalarVariationalSolution g r hr f)
  rw [scalarMinimalEnergy_symm, real_inner_comm] at hh
  change ⟪scalarH1ToL2 g (scalarVariationalSolution g r hr f), h⟫_ℝ =
    ⟪f, scalarH1ToL2 g (scalarVariationalSolution g r hr h)⟫_ℝ
  rw [real_inner_comm]
  exact hh.symm.trans hf

/-- The adjoint of the produced scalar resolvent is itself. -/
theorem scalarResolvent_adjoint (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : (scalarResolvent g r hr).adjoint = scalarResolvent g r hr := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (scalarResolvent_inner g r hr)

/-- The scalar resolvent has nonnegative quadratic pairing. -/
theorem scalarResolvent_nonneg (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    0 ≤ ⟪scalarResolvent g r hr f, f⟫_ℝ := by
  rw [real_inner_comm, ← scalarVariationalSolution_energy g r hr f]
  exact add_nonneg (scalarMinimalEnergy_nonneg g _)
    (mul_nonneg hr.le (sq_nonneg _))

/-- Density of the actual scalar H¹ realization makes the resolvent injective. -/
theorem scalarResolvent_injective (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : Function.Injective (scalarResolvent g r hr) := by
  intro f h heq
  have ha : scalarVariationalSolution g r hr f = scalarVariationalSolution g r hr h :=
    scalarH1ToL2_injective g heq
  apply ext_inner_right ℝ
  intro z
  refine (scalarH1ToL2_denseRange g).induction_on z
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) ?_
  intro b
  rw [← scalarVariationalSolution_spec g r hr f b,
    ← scalarVariationalSolution_spec g r hr h b, ha]

/-- The produced scalar resolvent has dense range in the original physical L² space. -/
theorem scalarResolvent_denseRange (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : DenseRange (scalarResolvent g r hr) := by
  apply (Submodule.dense_iff_topologicalClosure_eq_top
    (s := (scalarResolvent g r hr).range)).mpr
  have h := (scalarResolvent g r hr).orthogonal_ker
  rw [scalarResolvent_adjoint,
    LinearMap.ker_eq_bot.mpr (scalarResolvent_injective g r hr),
    Submodule.bot_orthogonal_eq_top] at h
  exact h.symm

private theorem scalarVariationalSolution_sub (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    scalarVariationalSolution g r hr f - scalarVariationalSolution g s hs f =
      scalarVariationalSolution g r hr ((s - r) • scalarResolvent g s hs f) := by
  apply (scalarVariationalSolution_eq_iff g r hr _ _).mpr
  intro b
  have hrf := scalarVariationalSolution_spec g r hr f b
  have hsf := scalarVariationalSolution_spec g s hs f b
  simp only [map_sub, sub_apply, inner_sub_left, real_inner_smul_left]
  change scalarMinimalEnergy g (scalarVariationalSolution g r hr f) b -
      scalarMinimalEnergy g (scalarVariationalSolution g s hs f) b +
      r * (⟪scalarH1ToL2 g (scalarVariationalSolution g r hr f), scalarH1ToL2 g b⟫_ℝ -
        ⟪scalarH1ToL2 g (scalarVariationalSolution g s hs f), scalarH1ToL2 g b⟫_ℝ) =
    (s - r) * ⟪scalarH1ToL2 g (scalarVariationalSolution g s hs f), scalarH1ToL2 g b⟫_ℝ
  nlinarith

/-- The two positive-rate scalar resolvents satisfy the resolvent identity. -/
theorem scalarResolvent_sub (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scalarResolvent g r hr - scalarResolvent g s hs =
      (s - r) • ((scalarResolvent g r hr).comp (scalarResolvent g s hs)) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg (scalarH1ToL2 g) (scalarVariationalSolution_sub g r s hr hs f)
  simpa only [map_sub, map_smul, scalarResolvent, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply] using h

/-- All positive-rate scalar resolvents commute. -/
theorem scalarResolvent_commute (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (scalarResolvent g r hr).comp (scalarResolvent g s hs) =
      (scalarResolvent g s hs).comp (scalarResolvent g r hr) := by
  by_cases h : r = s
  · subst s
    rfl
  apply smul_right_injective _ (sub_ne_zero.mpr (Ne.symm h))
  change (s - r) • ((scalarResolvent g r hr).comp (scalarResolvent g s hs)) =
    (s - r) • ((scalarResolvent g s hs).comp (scalarResolvent g r hr))
  rw [← scalarResolvent_sub g r s hr hs]
  calc
    scalarResolvent g r hr - scalarResolvent g s hs =
        -(scalarResolvent g s hs - scalarResolvent g r hr) := (neg_sub _ _).symm
    _ = -((r - s) • ((scalarResolvent g s hs).comp (scalarResolvent g r hr))) := by
      rw [scalarResolvent_sub g s r hs hr]
    _ = (s - r) • ((scalarResolvent g s hs).comp (scalarResolvent g r hr)) := by
      rw [← neg_smul, neg_sub]

/-- Resolvent dependence on the positive rate obeys the reciprocal-product estimate. -/
theorem norm_scalarResolvent_sub_le (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ‖scalarResolvent g r hr - scalarResolvent g s hs‖ ≤ |s - r| / (r * s) := by
  rw [scalarResolvent_sub, norm_smul, Real.norm_eq_abs]
  calc
    |s - r| * ‖(scalarResolvent g r hr).comp (scalarResolvent g s hs)‖ ≤
        |s - r| * (‖scalarResolvent g r hr‖ * ‖scalarResolvent g s hs‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
    _ ≤ |s - r| * ((1 / r) * (1 / s)) := by
      gcongr
      · exact scalarResolvent_norm_le g r hr
      · exact scalarResolvent_norm_le g s hs
    _ = |s - r| / (r * s) := by ring

/-- At rate one the native solution is exactly the adjoint of scalar realization. -/
theorem scalarVariationalSolution_one (g : SmoothRiemannianMetric I M) :
    scalarVariationalSolution g 1 zero_lt_one = (scalarH1ToL2 g).adjoint := by
  ext f
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := scalarVariationalSolution_spec g 1 zero_lt_one f b
  change ⟪scalarVariationalSolution g 1 zero_lt_one f, b⟫_ℝ -
    ⟪scalarH1ToL2 g (scalarVariationalSolution g 1 zero_lt_one f), scalarH1ToL2 g b⟫_ℝ +
      1 * ⟪scalarH1ToL2 g (scalarVariationalSolution g 1 zero_lt_one f), scalarH1ToL2 g b⟫_ℝ =
        ⟪f, scalarH1ToL2 g b⟫_ℝ at h
  linarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
