/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeEvolutionLimit
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Evolution on the actual relative L² image

Extend the same native evolution using its original physical mass bound. The
bounded image exponentials and the limit use the original scalar realization.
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

private theorem comp_exp_of_comp_eq
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : X →L[ℝ] Y) (A : X →L[ℝ] X) (B : Y →L[ℝ] Y) (h : F.comp A = B.comp F) :
    F.comp (NormedSpace.exp A) = (NormedSpace.exp B).comp F := by
  have hp (n : ℕ) : F.comp (A ^ n) = (B ^ n).comp F := by
    induction n with
    | zero => simp only [pow_zero, ContinuousLinearMap.one_def,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
    | succ n ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, h,
        ← ContinuousLinearMap.comp_assoc]
  have hA := (ContinuousLinearMap.compL ℝ X X Y F).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hB := ((ContinuousLinearMap.compL ℝ X Y Y).flip F).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  apply hA.unique
  convert hB using 1
  · funext n
    simpa only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] using
        congrArg (fun C : X →L[ℝ] Y => ((Nat.factorial n : ℝ)⁻¹) • C) (hp n)
  · rfl

/-- The actual bounded exponential on the original closed relative scalar image. -/
def scalarRelativeL2BoundedEvolution (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) (t : NNReal) :
    scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D :=
  NormedSpace.exp ((-(t : ℝ)) •
    (r • (ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) -
      r • scalarRelativeImageResolvent g D r hr)))

/-- The same scalar realization intertwines the two actual bounded exponentials. -/
theorem scalarRelativeL2BoundedEvolution_comp (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) (t : NNReal) :
    (scalarRelativeL2BoundedEvolution g D r hr t).comp (scalarRelativeToL2 g D) =
      (scalarRelativeToL2 g D).comp (scalarRelativeBoundedEvolution g D r hr t) := by
  symm
  apply comp_exp_of_comp_eq
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    scalarRelativeToL2_comp_boundedGenerator]

private theorem norm_scalarRelativeToL2_boundedEvolution_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (t : NNReal) (b : scalarRelativeFormDomain g D) :
    ‖scalarRelativeToL2 g D (scalarRelativeBoundedEvolution g D r hr t b)‖ ≤
      ‖scalarRelativeToL2 g D b‖ := by
  have h := antitone_scalarRelativeBoundedEvolution_mass g D r hr b t.property
  dsimp only at h
  rw [scalarRelativeBoundedEvolution_zero, ContinuousLinearMap.id_apply] at h
  change ‖scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr t b)‖ ≤ ‖scalarH1ToL2 g b‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Every actual image bounded exponential is contractive for the physical L² norm. -/
theorem norm_scalarRelativeL2BoundedEvolution_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r) (t : NNReal) :
    ‖scalarRelativeL2BoundedEvolution g D r hr t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  refine (scalarRelativeToL2_denseRange g D).induction_on f
    (isClosed_le (scalarRelativeL2BoundedEvolution g D r hr t).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro b
  have h := congrArg (fun C : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D =>
    C b) (scalarRelativeL2BoundedEvolution_comp g D r hr t)
  change scalarRelativeL2BoundedEvolution g D r hr t (scalarRelativeToL2 g D b) =
    scalarRelativeToL2 g D (scalarRelativeBoundedEvolution g D r hr t b) at h
  rw [h, one_mul]
  exact norm_scalarRelativeToL2_boundedEvolution_le g D r hr t b

private theorem norm_scalarRelativeToL2_evolution_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (t : NNReal)
    (b : scalarRelativeFormDomain g D) :
    ‖scalarRelativeToL2 g D (scalarRelativeEvolution g D t b)‖ ≤ ‖scalarRelativeToL2 g D b‖ := by
  have h := (scalarRelativeEvolution_mass_energy_norm_le g D b 0 t (by simp)).1
  rw [scalarRelativeEvolution_zero, ContinuousLinearMap.id_apply] at h
  change ‖scalarH1ToL2 g (scalarRelativeEvolution g D t b)‖ ≤ ‖scalarH1ToL2 g b‖
  nlinarith [norm_nonneg (scalarH1ToL2 g (scalarRelativeEvolution g D t b)),
    norm_nonneg (scalarH1ToL2 g b)]

/-- The unique bounded extension of the native evolution to its original physical L² image. -/
def scalarRelativeL2Evolution (g : SmoothRiemannianMetric I M) (D : Set M) (t : NNReal) :
    scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D :=
  ((scalarRelativeToL2 g D).comp (scalarRelativeEvolution g D t)).toLinearMap.extendOfNorm
    (scalarRelativeToL2 g D).toLinearMap

/-- The L² evolution realizes exactly the same native H¹ trajectory. -/
theorem scalarRelativeL2Evolution_comp (g : SmoothRiemannianMetric I M) (D : Set M)
    (t : NNReal) : (scalarRelativeL2Evolution g D t).comp (scalarRelativeToL2 g D) =
      (scalarRelativeToL2 g D).comp (scalarRelativeEvolution g D t) := by
  apply ContinuousLinearMap.ext
  intro b
  exact LinearMap.extendOfNorm_eq (scalarRelativeToL2_denseRange g D)
    ⟨1, fun a => by
      change ‖scalarRelativeToL2 g D (scalarRelativeEvolution g D t a)‖ ≤
        1 * ‖scalarRelativeToL2 g D a‖
      simpa only [one_mul] using norm_scalarRelativeToL2_evolution_le g D t a⟩ b

/-- The physical L² evolution is contractive. -/
theorem norm_scalarRelativeL2Evolution_le (g : SmoothRiemannianMetric I M) (D : Set M)
    (t : NNReal) : ‖scalarRelativeL2Evolution g D t‖ ≤ 1 := by
  exact LinearMap.opNorm_extendOfNorm_le (scalarRelativeToL2_denseRange g D) zero_le_one
    (fun b => by
      change ‖scalarRelativeToL2 g D (scalarRelativeEvolution g D t b)‖ ≤
        1 * ‖scalarRelativeToL2 g D b‖
      simpa only [one_mul] using norm_scalarRelativeToL2_evolution_le g D t b)

/-- The bounded image exponential sends an actual native input to its native trajectory. -/
@[simp] theorem scalarRelativeL2BoundedEvolution_apply_scalarRelativeToL2
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r) (t : NNReal)
    (b : scalarRelativeFormDomain g D) :
    scalarRelativeL2BoundedEvolution g D r hr t (scalarRelativeToL2 g D b) =
      scalarRelativeToL2 g D (scalarRelativeBoundedEvolution g D r hr t b) :=
  congrArg (fun C : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D => C b)
    (scalarRelativeL2BoundedEvolution_comp g D r hr t)

/-- The image evolution sends an actual native input to its native limiting trajectory. -/
@[simp] theorem scalarRelativeL2Evolution_apply_scalarRelativeToL2
    (g : SmoothRiemannianMetric I M) (D : Set M) (t : NNReal)
    (b : scalarRelativeFormDomain g D) :
    scalarRelativeL2Evolution g D t (scalarRelativeToL2 g D b) =
      scalarRelativeToL2 g D (scalarRelativeEvolution g D t b) :=
  congrArg (fun C : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D => C b)
    (scalarRelativeL2Evolution_comp g D t)

private theorem scalarRelativeL2_ext (g : SmoothRiemannianMetric I M) (D : Set M)
    (A B : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (h : A.comp (scalarRelativeToL2 g D) = B.comp (scalarRelativeToL2 g D)) : A = B := by
  apply ContinuousLinearMap.ext
  intro f
  exact congrFun ((scalarRelativeToL2_denseRange g D).equalizer A.continuous B.continuous
    (congrArg (fun C : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D =>
      (C : scalarRelativeFormDomain g D → scalarRelativeL2Domain g D)) h)) f

/-- The image evolution is the identity at zero. -/
@[simp] theorem scalarRelativeL2Evolution_zero (g : SmoothRiemannianMetric I M) (D : Set M) :
    scalarRelativeL2Evolution g D 0 = ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) := by
  apply scalarRelativeL2_ext g D
  rw [scalarRelativeL2Evolution_comp, scalarRelativeEvolution_zero,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- The actual L² extension retains the same forward semigroup law. -/
theorem scalarRelativeL2Evolution_add (g : SmoothRiemannianMetric I M) (D : Set M)
    (s t : NNReal) : scalarRelativeL2Evolution g D (s + t) =
      (scalarRelativeL2Evolution g D s).comp (scalarRelativeL2Evolution g D t) := by
  apply scalarRelativeL2_ext g D
  apply ContinuousLinearMap.ext
  intro b
  simp only [ContinuousLinearMap.comp_apply, scalarRelativeL2Evolution_apply_scalarRelativeToL2,
    scalarRelativeEvolution_add]

/-- Whole-rate convergence is uniform on compact time intervals for every L²-image input. -/
theorem tendstoUniformlyOn_scalarRelativeL2BoundedEvolution
    (g : SmoothRiemannianMetric I M) (D : Set M) (f : scalarRelativeL2Domain g D)
    (Tmax : NNReal) : TendstoUniformlyOn
      (fun (r : Set.Ioi (0 : ℝ)) (t : NNReal) =>
        scalarRelativeL2BoundedEvolution g D r r.property t f)
      (fun t : NNReal => scalarRelativeL2Evolution g D t f) atTop (Set.Iic Tmax) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := (scalarRelativeToL2_denseRange g D).exists_dist_lt f
    (show 0 < ε / 4 by positivity)
  have hn := (scalarRelativeToL2 g D).uniformContinuous.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_scalarRelativeBoundedEvolution g D b Tmax)
  have he := (Metric.tendstoUniformlyOn_iff.mp hn) (ε / 4) (by positivity)
  filter_upwards [he] with r hr
  intro t ht
  have hmiddle := hr t ht
  change dist (scalarRelativeToL2 g D (scalarRelativeEvolution g D t b))
    (scalarRelativeToL2 g D (scalarRelativeBoundedEvolution g D r r.property t b)) < ε / 4
    at hmiddle
  have hZ : dist (scalarRelativeL2Evolution g D t f)
      (scalarRelativeL2Evolution g D t (scalarRelativeToL2 g D b)) ≤
      dist f (scalarRelativeToL2 g D b) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (scalarRelativeL2Evolution g D t).le_of_opNorm_le
      (norm_scalarRelativeL2Evolution_le g D t) (f - scalarRelativeToL2 g D b)
  have hQ : dist (scalarRelativeL2BoundedEvolution g D r r.property t
      (scalarRelativeToL2 g D b)) (scalarRelativeL2BoundedEvolution g D r r.property t f) ≤
      dist f (scalarRelativeToL2 g D b) := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (scalarRelativeL2BoundedEvolution g D r r.property t).le_of_opNorm_le
       (norm_scalarRelativeL2BoundedEvolution_le g D r r.property t)
        (f - scalarRelativeToL2 g D b)
  have h1 := dist_triangle (scalarRelativeL2Evolution g D t f)
    (scalarRelativeL2Evolution g D t (scalarRelativeToL2 g D b))
    (scalarRelativeL2BoundedEvolution g D r r.property t f)
  have h2 := dist_triangle (scalarRelativeL2Evolution g D t (scalarRelativeToL2 g D b))
    (scalarRelativeL2BoundedEvolution g D r r.property t (scalarRelativeToL2 g D b))
    (scalarRelativeL2BoundedEvolution g D r r.property t f)
  have hqb := scalarRelativeL2BoundedEvolution_apply_scalarRelativeToL2 g D
    (r : ℝ) (show 0 < (r : ℝ) from r.property) t b
  rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2, hqb] at h2
  rw [hqb] at hQ
  rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2] at hZ h1
  linarith

/-- Every original L²-image trajectory is strongly continuous, including at zero. -/
theorem continuous_scalarRelativeL2Evolution (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : scalarRelativeL2Domain g D) : Continuous (fun t : NNReal =>
      scalarRelativeL2Evolution g D t f) := by
  let : NormedAlgebra ℚ (scalarRelativeL2Domain g D →L[ℝ]
      scalarRelativeL2Domain g D) := .restrictScalars ℚ ℝ _
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc := (tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g D f (t + 1)).continuousOn
    (Eventually.of_forall (fun r : Set.Ioi (0 : ℝ) => by
      have h : Continuous (fun x : NNReal => scalarRelativeL2BoundedEvolution g D r r.property x) :=
        NormedSpace.exp_continuous.comp
          (continuous_subtype_val.neg.smul continuous_const)
      exact (h.clm_apply continuous_const).continuousOn)).frequently
  exact (hc.continuousWithinAt (by simp)).continuousAt (Iic_mem_nhds (by simp))

/-- The physical L² norm decreases along each limiting trajectory. -/
theorem norm_scalarRelativeL2Evolution_le_of_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (f : scalarRelativeL2Domain g D) (s t : NNReal) (hst : s ≤ t) :
    ‖scalarRelativeL2Evolution g D t f‖ ≤ ‖scalarRelativeL2Evolution g D s f‖ := by
  have h := (scalarRelativeL2Evolution g D (t - s)).le_of_opNorm_le
    (norm_scalarRelativeL2Evolution_le g D (t - s)) (scalarRelativeL2Evolution g D s f)
  rw [← ContinuousLinearMap.comp_apply, ← scalarRelativeL2Evolution_add,
    tsub_add_cancel_of_le hst, one_mul] at h
  exact h

/-- Native zero-energy scalars remain fixed in the original physical image. -/
theorem scalarRelativeL2Evolution_eq_of_energy_eq_zero (g : SmoothRiemannianMetric I M)
    (D : Set M) (b : scalarRelativeFormDomain g D) (hb : scalarMinimalEnergy g b b = 0)
    (t : NNReal) : scalarRelativeL2Evolution g D t (scalarRelativeToL2 g D b) =
      scalarRelativeToL2 g D b := by
  rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2,
    scalarRelativeEvolution_eq_of_energy_eq_zero g D b hb]

/-- Any continuous linear family realizing the same native evolution is this L² extension. -/
theorem scalarRelativeL2Evolution_unique (g : SmoothRiemannianMetric I M) (D : Set M)
    (Z : NNReal → scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hZ : ∀ t : NNReal, (Z t).comp (scalarRelativeToL2 g D) =
      (scalarRelativeToL2 g D).comp (scalarRelativeEvolution g D t)) :
    Z = scalarRelativeL2Evolution g D := by
  funext t
  apply scalarRelativeL2_ext g D
  rw [hZ, scalarRelativeL2Evolution_comp]

/-- Every nonzero original L² input has nonzero limiting trajectories near time zero. -/
theorem scalarRelativeL2Evolution_eventually_ne_zero (g : SmoothRiemannianMetric I M)
    (D : Set M) (f : scalarRelativeL2Domain g D) (hf : f ≠ 0) :
    ∀ᶠ t : NNReal in 𝓝 0, scalarRelativeL2Evolution g D t f ≠ 0 := by
  apply (continuous_scalarRelativeL2Evolution g D f).continuousAt.eventually_ne
  simpa only [scalarRelativeL2Evolution_zero, ContinuousLinearMap.id_apply] using hf

/-- The limiting L² evolution vanishes on the empty relative domain. -/
@[simp] theorem scalarRelativeL2Evolution_empty (g : SmoothRiemannianMetric I M)
    (t : NNReal) (f : scalarRelativeL2Domain g ∅) : scalarRelativeL2Evolution g ∅ t f = 0 := by
  apply Subtype.ext
  have h := (scalarRelativeL2Evolution g ∅ t f).property
  simpa only [scalarRelativeL2Domain_empty, Submodule.mem_bot, Submodule.coe_zero] using h

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
