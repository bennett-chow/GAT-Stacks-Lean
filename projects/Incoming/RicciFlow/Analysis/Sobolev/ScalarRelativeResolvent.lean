/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarVariationalResolvent
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm

/-!
# Native relative scalar variational resolvents

The existing closed relative H¹ domain carries the original shifted energy.
Its scalar resolvent acts on ambient L²; the faithful resolvent acts on the
closure of the actual scalar image, which need not be all of ambient L².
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

/-- Closure of the actual scalar image of the existing relative H¹ domain. -/
def scalarRelativeL2Domain (g : SmoothRiemannianMetric I M) (D : Set M) :
    Submodule ℝ (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
  ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL).range.topologicalClosure

/-- The actual closed scalar image is a complete Hilbert space. -/
instance scalarRelativeL2Domain_completeSpace (g : SmoothRiemannianMetric I M)
    (D : Set M) : CompleteSpace (scalarRelativeL2Domain g D) := by
  unfold scalarRelativeL2Domain
  infer_instance

/-- The same scalar realization with codomain its actual closed relative image. -/
def scalarRelativeToL2 (g : SmoothRiemannianMetric I M) (D : Set M) :
    scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D :=
  ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL).codRestrict
    (scalarRelativeL2Domain g D) (fun a =>
      Submodule.le_topologicalClosure _ ⟨a, rfl⟩)

/-- Relative scalar realization remains faithful on the existing native domain. -/
theorem scalarRelativeToL2_injective (g : SmoothRiemannianMetric I M) (D : Set M) :
    Function.Injective (scalarRelativeToL2 g D) := by
  intro a b h
  apply scalarRelativeFormDomain_scalarH1ToL2_injective g D
  exact congrArg Subtype.val h

/-- The relative scalar realization is dense in its actual closed image. -/
theorem scalarRelativeToL2_denseRange (g : SmoothRiemannianMetric I M) (D : Set M) :
    DenseRange (scalarRelativeToL2 g D) := by
  change Dense (Set.range (scalarRelativeToL2 g D))
  rw [Subtype.dense_iff, ← Set.range_comp]
  intro x hx
  exact hx

/-- The original shifted scalar energy retains its explicit lower bound on the relative domain. -/
theorem scalarRelativeFormDomain_coercivity (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (a : scalarRelativeFormDomain g D) :
    min 1 r * ‖a‖ ^ 2 ≤ scalarMinimalEnergy g a a + r * ‖scalarH1ToL2 g a‖ ^ 2 := by
  simpa only [scalarShiftedEnergy_apply, real_inner_self_eq_norm_sq, Submodule.norm_coe] using
    scalarShiftedEnergy_coercivity g r a

private def scalarRelativeShiftedEnergy (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) :
    scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D →L[ℝ] ℝ :=
  (scalarShiftedEnergy g r).bilinearComp
    (scalarRelativeFormDomain g D).subtypeL (scalarRelativeFormDomain g D).subtypeL

private theorem scalarRelativeShiftedEnergy_isCoercive (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) : IsCoercive (scalarRelativeShiftedEnergy g D r) := by
  refine ⟨min 1 r, lt_min zero_lt_one hr, fun a => ?_⟩
  change min 1 r * ‖a‖ * ‖a‖ ≤ scalarShiftedEnergy g r a a
  simpa only [pow_two, mul_assoc, Submodule.norm_coe] using scalarShiftedEnergy_coercivity g r a

/-- The canonical solution in the existing relative H¹ domain for ambient scalar L² forcing. -/
def scalarRelativeVariationalSolution (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] scalarRelativeFormDomain g D :=
  let e := (scalarRelativeShiftedEnergy_isCoercive g D r hr).continuousLinearEquivOfBilin
  e.symm.toContinuousLinearMap.comp
    ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL).adjoint

/-- Ambient scalar realization of the actual relative variational solution. -/
def scalarRelativeResolvent (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL).comp
    (scalarRelativeVariationalSolution g D r hr)

/-- The same relative resolvent restricted to its actual closed scalar image. -/
def scalarRelativeImageResolvent (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D :=
  (scalarRelativeToL2 g D).comp ((scalarRelativeVariationalSolution g D r hr).comp
    (scalarRelativeL2Domain g D).subtypeL)

/-- The relative solution satisfies the original physical energy equation. -/
theorem scalarRelativeVariationalSolution_spec (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (b : scalarRelativeFormDomain g D) :
    scalarMinimalEnergy g (scalarRelativeVariationalSolution g D r hr f) b +
      r * ⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr f),
        scalarH1ToL2 g b⟫_ℝ = ⟪f, scalarH1ToL2 g b⟫_ℝ := by
  let hco := scalarRelativeShiftedEnergy_isCoercive g D r hr
  change scalarRelativeShiftedEnergy g D r
    (hco.continuousLinearEquivOfBilin.symm
      (((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL).adjoint f)) b = _
  rw [← hco.continuousLinearEquivOfBilin_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The native relative weak equation uniquely determines the produced solution. -/
theorem scalarRelativeVariationalSolution_eq_iff (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : scalarRelativeFormDomain g D) :
    a = scalarRelativeVariationalSolution g D r hr f ↔
      ∀ b : scalarRelativeFormDomain g D, scalarMinimalEnergy g a b +
        r * ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = ⟪f, scalarH1ToL2 g b⟫_ℝ := by
  refine ⟨fun h b => h ▸ scalarRelativeVariationalSolution_spec g D r hr f b, fun h => ?_⟩
  let hco := scalarRelativeShiftedEnergy_isCoercive g D r hr
  apply hco.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro b
  rw [hco.continuousLinearEquivOfBilin_apply, hco.continuousLinearEquivOfBilin_apply]
  exact (h b).trans (scalarRelativeVariationalSolution_spec g D r hr f b).symm

/-- Testing the weak equation against its own solution gives the exact energy identity. -/
theorem scalarRelativeVariationalSolution_energy (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    scalarMinimalEnergy g (scalarRelativeVariationalSolution g D r hr f)
        (scalarRelativeVariationalSolution g D r hr f) + r * ‖scalarRelativeResolvent g D r hr
          f‖ ^ 2 =
      ⟪f, scalarRelativeResolvent g D r hr f⟫_ℝ := by
  simpa only [scalarRelativeResolvent, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, real_inner_self_eq_norm_sq] using
    scalarRelativeVariationalSolution_spec g D r hr f (scalarRelativeVariationalSolution g D r hr f)

/-- The physical L² norm of the resolvent has the exact reciprocal-rate bound. -/
theorem scalarRelativeResolvent_norm_apply_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖scalarRelativeResolvent g D r hr f‖ ≤ ‖f‖ / r := by
  apply (le_div_iff₀ hr).mpr
  by_cases hz : scalarRelativeResolvent g D r hr f = 0
  · simp only [hz, norm_zero, zero_mul]
    exact norm_nonneg f
  have hp := norm_pos_iff.mpr hz
  have he := scalarRelativeVariationalSolution_energy g D r hr f
  have hn := scalarMinimalEnergy_nonneg g (scalarRelativeVariationalSolution g D r hr f)
  have hi := real_inner_le_norm f (scalarRelativeResolvent g D r hr f)
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith

/-- A safe native H¹ bound follows from the explicit coercivity constant. -/
theorem scalarRelativeVariationalSolution_norm_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖scalarRelativeVariationalSolution g D r hr f‖ ≤ ‖f‖ / min 1 r := by
  have hc : 0 < min 1 r := lt_min zero_lt_one hr
  apply (le_div_iff₀ hc).mpr
  by_cases hz : scalarRelativeVariationalSolution g D r hr f = 0
  · simp only [hz, norm_zero, zero_mul]
    exact norm_nonneg f
  have hp := norm_pos_iff.mpr hz
  have he := scalarRelativeVariationalSolution_energy g D r hr f
  have hco := scalarRelativeFormDomain_coercivity g D r (scalarRelativeVariationalSolution g D
    r hr f)
  have hj := norm_scalarH1ToL2_apply_le g (scalarRelativeVariationalSolution g D r hr f)
  rw [Submodule.norm_coe] at hj
  have hi := (real_inner_le_norm f (scalarRelativeResolvent g D r hr f)).trans
    (mul_le_mul_of_nonneg_left hj (norm_nonneg f))
  apply (mul_le_mul_iff_left₀ hp).mp
  change min 1 r * ‖scalarRelativeVariationalSolution g D r hr f‖ ^ 2 ≤
    scalarMinimalEnergy g (scalarRelativeVariationalSolution g D r hr f)
      (scalarRelativeVariationalSolution g D r hr f) + r * ‖scalarRelativeResolvent g D r hr f‖
        ^ 2 at hco
  nlinarith

/-- The scalar resolvent is bounded by the reciprocal of its positive rate. -/
theorem scalarRelativeResolvent_norm_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) : ‖scalarRelativeResolvent g D r hr‖ ≤ 1 / r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
    scalarRelativeResolvent_norm_apply_le g D r hr f

/-- The exact excess functional is the shifted energy of the same native H¹ residual. -/
theorem scalarRelativeVariationalFunctional_difference (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : scalarRelativeFormDomain g D) :
    scalarVariationalFunctional g r f a =
      scalarVariationalFunctional g r f (scalarRelativeVariationalSolution g D r hr f) +
        scalarMinimalEnergy g (a - scalarRelativeVariationalSolution g D r hr f)
          (a - scalarRelativeVariationalSolution g D r hr f) +
        r * ‖scalarH1ToL2 g (a - scalarRelativeVariationalSolution g D r hr f)‖ ^ 2 := by
  have h := scalarRelativeVariationalSolution_spec g D r hr f a
  have hs := scalarRelativeVariationalSolution_spec g D r hr f
    (scalarRelativeVariationalSolution g D r hr f)
  rw [real_inner_self_eq_norm_sq] at hs
  rw [scalarMinimalEnergy_symm, real_inner_comm] at h
  simp only [scalarVariationalFunctional, map_sub, sub_apply,
    norm_sub_sq_real]
  rw [scalarMinimalEnergy_symm g (scalarRelativeVariationalSolution g D r hr f) a]
  nlinarith

/-- The produced solution globally minimizes the original variational functional. -/
theorem scalarRelativeVariationalSolution_minimizes (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : scalarRelativeFormDomain g D) :
    scalarVariationalFunctional g r f (scalarRelativeVariationalSolution g D r hr f) ≤
      scalarVariationalFunctional g r f a := by
  rw [scalarRelativeVariationalFunctional_difference g D r hr f a]
  have hn := scalarMinimalEnergy_nonneg g (a - scalarRelativeVariationalSolution g D r hr f)
  have hp := mul_nonneg hr.le (sq_nonneg ‖scalarH1ToL2 g
    (a - scalarRelativeVariationalSolution g D r hr f)‖)
  linarith

/-- Equality in minimization occurs precisely at the produced native solution. -/
theorem scalarRelativeVariationalFunctional_eq_min_iff (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : scalarRelativeFormDomain g D) :
    scalarVariationalFunctional g r f a =
      scalarVariationalFunctional g r f (scalarRelativeVariationalSolution g D r hr f) ↔
        a = scalarRelativeVariationalSolution g D r hr f := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hd := scalarRelativeVariationalFunctional_difference g D r hr f a
  have hc := scalarRelativeFormDomain_coercivity g D r (a - scalarRelativeVariationalSolution g
    D r hr f)
  rw [Submodule.coe_sub] at hc
  have hm : 0 < min 1 r := lt_min zero_lt_one hr
  have hn : ‖a - scalarRelativeVariationalSolution g D r hr f‖ ^ 2 = 0 := by
    have : min 1 r * ‖a - scalarRelativeVariationalSolution g D r hr f‖ ^ 2 ≤ 0 := by linarith
    by_contra hne
    have hp : 0 < ‖a - scalarRelativeVariationalSolution g D r hr f‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    linarith [mul_pos hm hp]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

/-- The physical scalar resolvent is symmetric for the actual L² inner product. -/
theorem scalarRelativeResolvent_inner (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ⟪scalarRelativeResolvent g D r hr f, h⟫_ℝ = ⟪f, scalarRelativeResolvent g D r hr h⟫_ℝ := by
  have hf := scalarRelativeVariationalSolution_spec g D r hr f
    (scalarRelativeVariationalSolution g D r hr h)
  have hh := scalarRelativeVariationalSolution_spec g D r hr h
    (scalarRelativeVariationalSolution g D r hr f)
  rw [scalarMinimalEnergy_symm, real_inner_comm] at hh
  change ⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr f), h⟫_ℝ =
    ⟪f, scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr h)⟫_ℝ
  rw [real_inner_comm]
  exact hh.symm.trans hf

/-- The adjoint of the produced scalar resolvent is itself. -/
theorem scalarRelativeResolvent_adjoint (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) : (scalarRelativeResolvent g D r hr).adjoint =
      scalarRelativeResolvent g D r hr := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (scalarRelativeResolvent_inner g D r hr)

/-- The scalar resolvent has nonnegative quadratic pairing. -/
theorem scalarRelativeResolvent_nonneg (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    0 ≤ ⟪scalarRelativeResolvent g D r hr f, f⟫_ℝ := by
  rw [real_inner_comm, ← scalarRelativeVariationalSolution_energy g D r hr f]
  exact add_nonneg (scalarMinimalEnergy_nonneg g _)
    (mul_nonneg hr.le (sq_nonneg _))

/-- Forgetting the closed-image subtype gives the ambient resolvent on the same input. -/
@[simp] theorem scalarRelativeImageResolvent_coe (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : scalarRelativeL2Domain g D) :
    (scalarRelativeImageResolvent g D r hr f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
      scalarRelativeResolvent g D r hr f := rfl

/-- The resolvent on the actual closed image is symmetric. -/
theorem scalarRelativeImageResolvent_inner (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f h : scalarRelativeL2Domain g D) :
    ⟪scalarRelativeImageResolvent g D r hr f, h⟫_ℝ =
      ⟪f, scalarRelativeImageResolvent g D r hr h⟫_ℝ := by
  simpa only [Submodule.coe_inner, scalarRelativeImageResolvent_coe] using
    scalarRelativeResolvent_inner g D r hr f h

/-- The closed-image resolvent equals its own Hilbert adjoint. -/
theorem scalarRelativeImageResolvent_adjoint (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    (scalarRelativeImageResolvent g D r hr).adjoint = scalarRelativeImageResolvent g D r hr := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    (scalarRelativeImageResolvent_inner g D r hr)

/-- The closed-image resolvent has nonnegative quadratic pairing. -/
theorem scalarRelativeImageResolvent_nonneg (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (f : scalarRelativeL2Domain g D) :
    0 ≤ ⟪scalarRelativeImageResolvent g D r hr f, f⟫_ℝ := by
  simpa only [Submodule.coe_inner, scalarRelativeImageResolvent_coe] using
    scalarRelativeResolvent_nonneg g D r hr f

/-- The reciprocal-rate bound also holds on the actual closed relative image. -/
theorem scalarRelativeImageResolvent_norm_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    ‖scalarRelativeImageResolvent g D r hr‖ ≤ 1 / r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have h := scalarRelativeResolvent_norm_apply_le g D r hr f
  rw [← scalarRelativeImageResolvent_coe, Submodule.norm_coe, Submodule.norm_coe] at h
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h

/-- Density of the relative scalar realization gives injectivity on its actual closed image. -/
theorem scalarRelativeImageResolvent_injective (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    Function.Injective (scalarRelativeImageResolvent g D r hr) := by
  intro f h heq
  have ha : scalarRelativeVariationalSolution g D r hr f =
      scalarRelativeVariationalSolution g D r hr h :=
    scalarRelativeFormDomain_scalarH1ToL2_injective g D (congrArg Subtype.val heq)
  apply ext_inner_right ℝ
  intro z
  refine (scalarRelativeToL2_denseRange g D).induction_on z
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) ?_
  intro b
  change ⟪(f : Lp ℝ 2 (riemannianVolumeMeasure I M g)), scalarH1ToL2 g b⟫_ℝ =
    ⟪(h : Lp ℝ 2 (riemannianVolumeMeasure I M g)), scalarH1ToL2 g b⟫_ℝ
  rw [← scalarRelativeVariationalSolution_spec g D r hr f b,
    ← scalarRelativeVariationalSolution_spec g D r hr h b, ha]

/-- The resolvent is dense in the actual closed relative scalar image. -/
theorem scalarRelativeImageResolvent_denseRange (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    DenseRange (scalarRelativeImageResolvent g D r hr) := by
  apply (Submodule.dense_iff_topologicalClosure_eq_top
    (s := (scalarRelativeImageResolvent g D r hr).range)).mpr
  have h := (scalarRelativeImageResolvent g D r hr).orthogonal_ker
  rw [scalarRelativeImageResolvent_adjoint,
    LinearMap.ker_eq_bot.mpr (scalarRelativeImageResolvent_injective g D r hr),
    Submodule.bot_orthogonal_eq_top] at h
  exact h.symm

/-- The ambient relative resolvent kills precisely the orthogonal forcing. -/
theorem scalarRelativeResolvent_ker (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    (scalarRelativeResolvent g D r hr).ker = (scalarRelativeL2Domain g D)ᗮ := by
  ext f
  rw [LinearMap.mem_ker, scalarRelativeL2Domain, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal]
  constructor
  · intro hf v hv
    obtain ⟨b, rfl⟩ := hv
    have ha : scalarRelativeVariationalSolution g D r hr f = 0 := by
      apply scalarRelativeFormDomain_scalarH1ToL2_injective g D
      change scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr f) = 0 at hf
      simpa only [Submodule.coe_zero, map_zero] using hf
    have h := scalarRelativeVariationalSolution_spec g D r hr f b
    rw [ha] at h
    change ⟪scalarH1ToL2 g b, f⟫_ℝ = 0
    simpa only [Submodule.coe_zero, map_zero, zero_apply, inner_zero_left, mul_zero,
      zero_add, real_inner_comm] using h.symm
  · intro hf
    have ha : (0 : scalarRelativeFormDomain g D) =
        scalarRelativeVariationalSolution g D r hr f := by
      apply (scalarRelativeVariationalSolution_eq_iff g D r hr f 0).mpr
      intro b
      have h := hf (scalarH1ToL2 g b) ⟨b, rfl⟩
      simpa only [Submodule.coe_zero, map_zero, zero_apply, inner_zero_left, mul_zero,
        zero_add, real_inner_comm] using h.symm
    change scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr f) = 0
    rw [← ha, Submodule.coe_zero, map_zero]

/-- The ambient resolvent's range closes to the actual relative scalar image. -/
theorem scalarRelativeResolvent_range_closure (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    (scalarRelativeResolvent g D r hr).range.topologicalClosure = scalarRelativeL2Domain g D := by
  have h := (scalarRelativeResolvent g D r hr).orthogonal_ker
  rw [scalarRelativeResolvent_adjoint, scalarRelativeResolvent_ker,
    Submodule.orthogonal_orthogonal] at h
  exact h.symm

/-- The native solution depends only on the orthogonal projection of its forcing. -/
theorem scalarRelativeVariationalSolution_projection (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    scalarRelativeVariationalSolution g D r hr =
      (scalarRelativeVariationalSolution g D r hr).comp
        ((scalarRelativeL2Domain g D).subtypeL.comp
          (scalarRelativeL2Domain g D).orthogonalProjectionOnto) := by
  apply ContinuousLinearMap.ext
  intro f
  symm
  apply (scalarRelativeVariationalSolution_eq_iff g D r hr f _).mpr
  intro b
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [scalarRelativeVariationalSolution_spec]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (scalarRelativeToL2 g D b) f

/-- The ambient and closed-image resolvents commute with their canonical projection diagram. -/
theorem scalarRelativeResolvent_projection (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    scalarRelativeResolvent g D r hr = (scalarRelativeL2Domain g D).subtypeL.comp
      ((scalarRelativeImageResolvent g D r hr).comp
        (scalarRelativeL2Domain g D).orthogonalProjectionOnto) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg (fun A => A f) (scalarRelativeVariationalSolution_projection g D r hr)
  exact congrArg (fun a : scalarRelativeFormDomain g D => scalarH1ToL2 g a) h

private theorem scalarRelativeVariationalSolution_sub (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    scalarRelativeVariationalSolution g D r hr f - scalarRelativeVariationalSolution g D s hs f =
      scalarRelativeVariationalSolution g D r hr ((s - r) • scalarRelativeResolvent g D s hs f)
        := by
  apply (scalarRelativeVariationalSolution_eq_iff g D r hr _ _).mpr
  intro b
  have hrf := scalarRelativeVariationalSolution_spec g D r hr f b
  have hsf := scalarRelativeVariationalSolution_spec g D s hs f b
  simp only [Submodule.coe_sub, map_sub, sub_apply, inner_sub_left, real_inner_smul_left]
  change scalarMinimalEnergy g (scalarRelativeVariationalSolution g D r hr f) b -
      scalarMinimalEnergy g (scalarRelativeVariationalSolution g D s hs f) b +
      r * (⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr f), scalarH1ToL2 g b⟫_ℝ -
        ⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D s hs f), scalarH1ToL2 g b⟫_ℝ) =
    (s - r) * ⟪scalarH1ToL2 g (scalarRelativeVariationalSolution g D s hs f), scalarH1ToL2 g b⟫_ℝ
  nlinarith

/-- The two positive-rate scalar resolvents satisfy the resolvent identity. -/
theorem scalarRelativeResolvent_sub (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scalarRelativeResolvent g D r hr - scalarRelativeResolvent g D s hs =
      (s - r) • ((scalarRelativeResolvent g D r hr).comp (scalarRelativeResolvent g D s hs)) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg (fun a : scalarRelativeFormDomain g D => scalarH1ToL2 g a)
    (scalarRelativeVariationalSolution_sub g D r s hr hs f)
  simpa only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
    scalarRelativeResolvent, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    sub_apply, smul_apply] using h

/-- All positive-rate scalar resolvents commute. -/
theorem scalarRelativeResolvent_commute (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (scalarRelativeResolvent g D r hr).comp (scalarRelativeResolvent g D s hs) =
      (scalarRelativeResolvent g D s hs).comp (scalarRelativeResolvent g D r hr) := by
  by_cases h : r = s
  · subst s
    rfl
  apply smul_right_injective _ (sub_ne_zero.mpr (Ne.symm h))
  change (s - r) • ((scalarRelativeResolvent g D r hr).comp (scalarRelativeResolvent g D s hs)) =
    (s - r) • ((scalarRelativeResolvent g D s hs).comp (scalarRelativeResolvent g D r hr))
  rw [← scalarRelativeResolvent_sub g D r s hr hs]
  calc
    scalarRelativeResolvent g D r hr - scalarRelativeResolvent g D s hs =
        -(scalarRelativeResolvent g D s hs - scalarRelativeResolvent g D r hr) := (neg_sub _ _).symm
    _ = -((r - s) • ((scalarRelativeResolvent g D s hs).comp (scalarRelativeResolvent g D r
      hr))) := by
      rw [scalarRelativeResolvent_sub g D s r hs hr]
    _ = (s - r) • ((scalarRelativeResolvent g D s hs).comp (scalarRelativeResolvent g D r hr)) := by
      rw [← neg_smul, neg_sub]

/-- Resolvent dependence on the positive rate obeys the reciprocal-product estimate. -/
theorem norm_scalarRelativeResolvent_sub_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ‖scalarRelativeResolvent g D r hr - scalarRelativeResolvent g D s hs‖ ≤ |s - r| / (r * s) := by
  rw [scalarRelativeResolvent_sub, norm_smul, Real.norm_eq_abs]
  calc
    |s - r| * ‖(scalarRelativeResolvent g D r hr).comp (scalarRelativeResolvent g D s hs)‖ ≤
        |s - r| * (‖scalarRelativeResolvent g D r hr‖ * ‖scalarRelativeResolvent g D s hs‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
    _ ≤ |s - r| * ((1 / r) * (1 / s)) := by
      gcongr
      · exact scalarRelativeResolvent_norm_le g D r hr
      · exact scalarRelativeResolvent_norm_le g D s hs
    _ = |s - r| / (r * s) := by ring

/-- The two-rate identity holds on the actual closed relative image. -/
theorem scalarRelativeImageResolvent_sub (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scalarRelativeImageResolvent g D r hr - scalarRelativeImageResolvent g D s hs =
      (s - r) • ((scalarRelativeImageResolvent g D r hr).comp
        (scalarRelativeImageResolvent g D s hs)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  have h := congrArg (fun R => R (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)))
    (scalarRelativeResolvent_sub g D r s hr hs)
  simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Submodule.coe_sub,
    Submodule.coe_smul, scalarRelativeImageResolvent_coe] using h

/-- Positive-rate relative resolvents commute on the actual closed image. -/
theorem scalarRelativeImageResolvent_commute (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (scalarRelativeImageResolvent g D r hr).comp (scalarRelativeImageResolvent g D s hs) =
      (scalarRelativeImageResolvent g D s hs).comp (scalarRelativeImageResolvent g D r hr) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  have h := congrArg (fun R => R (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)))
    (scalarRelativeResolvent_commute g D r s hr hs)
  simpa only [ContinuousLinearMap.comp_apply, scalarRelativeImageResolvent_coe] using h

/-- The closed-image relative resolvent has the reciprocal-product parameter bound. -/
theorem norm_scalarRelativeImageResolvent_sub_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ‖scalarRelativeImageResolvent g D r hr - scalarRelativeImageResolvent g D s hs‖ ≤
      |s - r| / (r * s) := by
  rw [scalarRelativeImageResolvent_sub, norm_smul, Real.norm_eq_abs]
  calc
    |s - r| * ‖(scalarRelativeImageResolvent g D r hr).comp
        (scalarRelativeImageResolvent g D s hs)‖ ≤
        |s - r| * (‖scalarRelativeImageResolvent g D r hr‖ *
          ‖scalarRelativeImageResolvent g D s hs‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
    _ ≤ |s - r| * ((1 / r) * (1 / s)) := by
      gcongr
      · exact scalarRelativeImageResolvent_norm_le g D r hr
      · exact scalarRelativeImageResolvent_norm_le g D s hs
    _ = |s - r| / (r * s) := by ring

/-- On the full domain, the native relative solution is the original global solution. -/
theorem scalarRelativeVariationalSolution_univ (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) :
    (scalarRelativeFormDomain g Set.univ).subtypeL.comp
      (scalarRelativeVariationalSolution g Set.univ r hr) = scalarVariationalSolution g r hr := by
  apply ContinuousLinearMap.ext
  intro f
  apply (scalarVariationalSolution_eq_iff g r hr f _).mpr
  intro b
  let b' : scalarRelativeFormDomain g Set.univ := ⟨b, by simp⟩
  exact scalarRelativeVariationalSolution_spec g Set.univ r hr f b'

/-- The full-domain ambient relative resolvent agrees with the original global resolvent. -/
@[simp] theorem scalarRelativeResolvent_univ (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) :
    scalarRelativeResolvent g Set.univ r hr = scalarResolvent g r hr := by
  unfold scalarRelativeResolvent scalarResolvent
  rw [ContinuousLinearMap.comp_assoc, scalarRelativeVariationalSolution_univ]

/-- Empty relative domains have zero native variational solution for every forcing. -/
@[simp] theorem scalarRelativeVariationalSolution_empty (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : scalarRelativeVariationalSolution g ∅ r hr = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  have h := (scalarRelativeVariationalSolution g ∅ r hr f).property
  simpa only [scalarRelativeFormDomain_empty, Submodule.mem_bot, Submodule.coe_zero,
    zero_apply] using h

/-- The empty-domain ambient relative resolvent is zero. -/
@[simp] theorem scalarRelativeResolvent_empty (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : scalarRelativeResolvent g ∅ r hr = 0 := by
  simp only [scalarRelativeResolvent, scalarRelativeVariationalSolution_empty,
    ContinuousLinearMap.comp_zero]

/-- The actual scalar L² image of the empty relative domain is zero. -/
@[simp] theorem scalarRelativeL2Domain_empty (g : SmoothRiemannianMetric I M) :
    scalarRelativeL2Domain g ∅ = ⊥ := by
  have h := scalarRelativeResolvent_range_closure g ∅ 1 zero_lt_one
  rw [scalarRelativeResolvent_empty] at h
  have hb : (⊥ : Submodule ℝ (Lp ℝ 2 (riemannianVolumeMeasure I M g))).topologicalClosure =
      ⊥ := isClosed_singleton.submodule_topologicalClosure_eq
  simpa only [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, hb] using h.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
