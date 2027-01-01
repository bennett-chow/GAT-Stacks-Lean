/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeEnergyApproximation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bounded evolution on the native relative scalar form domain

The bounded generator is formed from the actual relative variational solution.
Its exponential preserves the native domain and dissipates the original physical
mass and energy. These are fixed-rate trajectories, with no heat-limit assertion.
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

/-- The bounded resolvent generator on the original relative H¹ domain. -/
def scalarRelativeBoundedGenerator (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) :
    scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D :=
  r • (ContinuousLinearMap.id ℝ _ - (scalarRelativeVariationalSolution g D r hr).comp
    (r • ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL)))

/-- The actual exponential of the bounded relative generator. -/
def scalarRelativeBoundedEvolution (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D :=
  NormedSpace.exp ((-t) • scalarRelativeBoundedGenerator g D r hr)

/-- At time zero the native bounded evolution is the identity. -/
@[simp] theorem scalarRelativeBoundedEvolution_zero (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    scalarRelativeBoundedEvolution g D r hr 0 = ContinuousLinearMap.id ℝ _ := by
  simp only [scalarRelativeBoundedEvolution, neg_zero, zero_smul, NormedSpace.exp_zero]
  rfl

/-- The same bounded trajectories obey the semigroup identity at all real times. -/
theorem scalarRelativeBoundedEvolution_add (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (s t : ℝ) :
    scalarRelativeBoundedEvolution g D r hr (s + t) =
      (scalarRelativeBoundedEvolution g D r hr s).comp
        (scalarRelativeBoundedEvolution g D r hr t) := by
  let B := scalarRelativeBoundedGenerator g D r hr
  let : NormedAlgebra ℚ (scalarRelativeFormDomain g D →L[ℝ]
      scalarRelativeFormDomain g D) := .restrictScalars ℚ ℝ _
  change NormedSpace.exp ((-(s + t)) • B) =
    (NormedSpace.exp ((-s) • B)).comp (NormedSpace.exp ((-t) • B))
  rw [neg_add, add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl B).smul_left (-s)).smul_right (-t))]
  rfl

/-- The exponential solves the native bounded differential equation. -/
theorem hasDerivAt_scalarRelativeBoundedEvolution (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (b : scalarRelativeFormDomain g D) (t : ℝ) :
    HasDerivAt (fun s => scalarRelativeBoundedEvolution g D r hr s b)
      (-(scalarRelativeBoundedGenerator g D r hr
        (scalarRelativeBoundedEvolution g D r hr t b))) t := by
  have h := (hasDerivAt_exp_smul_const'
    (-scalarRelativeBoundedGenerator g D r hr) t).clm_apply (hasDerivAt_const t b)
  simpa only [scalarRelativeBoundedEvolution, smul_neg, neg_smul,
    mul_apply_eq_comp, neg_apply, map_zero, add_zero] using h

/-- The actual scalar realization intertwines the native and image generators. -/
theorem scalarRelativeToL2_comp_boundedGenerator (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    (scalarRelativeToL2 g D).comp (scalarRelativeBoundedGenerator g D r hr) =
      (r • (ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) -
        r • scalarRelativeImageResolvent g D r hr)).comp (scalarRelativeToL2 g D) := by
  apply ContinuousLinearMap.ext
  intro b
  apply Subtype.ext
  simp only [scalarRelativeBoundedGenerator, scalarRelativeImageResolvent,
    scalarRelativeToL2, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply,
    Submodule.subtypeL_apply, Submodule.coe_smul, Submodule.coe_sub, map_smul, map_sub]
  rfl

/-- The same trajectories solve the differential equation on the actual closed scalar image. -/
theorem hasDerivAt_scalarRelativeToL2_boundedEvolution (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (b : scalarRelativeFormDomain g D) (t : ℝ) :
    HasDerivAt (fun s => scalarRelativeToL2 g D (scalarRelativeBoundedEvolution g D r hr s b))
      (-((r • (ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) -
        r • scalarRelativeImageResolvent g D r hr))
          (scalarRelativeToL2 g D (scalarRelativeBoundedEvolution g D r hr t b)))) t := by
  have h := (scalarRelativeToL2 g D).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_scalarRelativeBoundedEvolution g D r hr b t)
  rw [map_neg] at h
  have hi := congrArg (fun A : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D =>
    A (scalarRelativeBoundedEvolution g D r hr t b))
      (scalarRelativeToL2_comp_boundedGenerator g D r hr)
  exact hi ▸ h

/-- The original weak equation identifies the generator's physical scalar pairing. -/
theorem scalarRelativeBoundedGenerator_inner (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (b v : scalarRelativeFormDomain g D) :
    ⟪scalarH1ToL2 g (scalarRelativeBoundedGenerator g D r hr b), scalarH1ToL2 g v⟫_ℝ =
      scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)) v := by
  have h := scalarRelativeVariationalSolution_spec g D r hr (r • scalarH1ToL2 g b) v
  simp only [scalarRelativeBoundedGenerator, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_smul, Submodule.coe_sub, map_smul, map_sub,
    real_inner_smul_left, inner_sub_left] at h ⊢
  linarith

/-- The approximant's mixed energy is its energy plus the physical residual mass. -/
theorem scalarRelativeVariationalSolution_smul_energy_residual
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
    scalarMinimalEnergy g u b = scalarMinimalEnergy g u u +
      r * ‖scalarH1ToL2 g (b - u)‖ ^ 2 := by
  dsimp only
  let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
  have h := scalarRelativeVariationalSolution_spec g D r hr
    (r • scalarH1ToL2 g b) (b - u)
  change scalarMinimalEnergy g u (b - u) +
    r * ⟪scalarH1ToL2 g u, scalarH1ToL2 g (b - u)⟫_ℝ =
      ⟪r • scalarH1ToL2 g b, scalarH1ToL2 g (b - u)⟫_ℝ at h
  change scalarMinimalEnergy g u b = scalarMinimalEnergy g u u +
    r * ‖scalarH1ToL2 g (b - u)‖ ^ 2
  simp only [map_sub, inner_sub_right, real_inner_smul_left] at h ⊢
  rw [norm_sub_sq_real]
  simp only [real_inner_comm (scalarH1ToL2 g u) (scalarH1ToL2 g b)] at h ⊢
  simp only [real_inner_self_eq_norm_sq] at h
  linarith

/-- The bounded trajectory has the exact original physical mass derivative. -/
theorem hasDerivAt_scalarRelativeBoundedEvolution_mass
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) (t : ℝ) :
    let u := scalarRelativeBoundedEvolution g D r hr t b
    HasDerivAt (fun s => ‖scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr s b)‖ ^ 2)
      (-2 * scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g u)) u) t := by
  dsimp only
  have hu := (scalarRelativeFormDomain g D).subtypeL.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_scalarRelativeBoundedEvolution g D r hr b t)
  have h := ((scalarH1ToL2 g).hasFDerivAt.comp_hasDerivAt t hu).norm_sq
  simp only [Function.comp_def, Submodule.subtypeL_apply,
    map_neg, inner_neg_right] at h
  rw [real_inner_comm (scalarH1ToL2 g (scalarRelativeBoundedGenerator g D r hr
    (scalarRelativeBoundedEvolution g D r hr t b))) _,
    scalarRelativeBoundedGenerator_inner] at h
  convert h using 1
  ring

private theorem scalarRelativeBoundedGenerator_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
    scalarMinimalEnergy g (scalarRelativeBoundedGenerator g D r hr b) b =
      r * (scalarMinimalEnergy g (b - u) (b - u) +
        r * ‖scalarH1ToL2 g (b - u)‖ ^ 2) := by
  dsimp only
  let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
  have h := scalarRelativeVariationalSolution_smul_energy_residual g D r hr b
  change scalarMinimalEnergy g u b = scalarMinimalEnergy g u u +
    r * ‖scalarH1ToL2 g (b - u)‖ ^ 2 at h
  have hB : scalarRelativeBoundedGenerator g D r hr b = r • (b - u) := rfl
  rw [hB]
  change scalarMinimalEnergy g (r • (b - u) : scalarRelativeFormDomain g D) b =
    r * (scalarMinimalEnergy g (b - u) (b - u) + r * ‖scalarH1ToL2 g (b - u)‖ ^ 2)
  rw [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul]
  congr 1
  simp only [Submodule.coe_sub, map_sub, sub_apply] at h ⊢
  rw [scalarMinimalEnergy_symm g b u]
  linarith

/-- The bounded trajectory dissipates the original physical energy with its exact coefficient. -/
theorem hasDerivAt_scalarRelativeBoundedEvolution_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) (t : ℝ) :
    let u := scalarRelativeBoundedEvolution g D r hr t b
    let v := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g u)
    HasDerivAt (fun s => scalarMinimalEnergy g
      (scalarRelativeBoundedEvolution g D r hr s b) (scalarRelativeBoundedEvolution g D r hr s b))
      (-2 * r * (scalarMinimalEnergy g (u - v) (u - v) +
        r * ‖scalarH1ToL2 g (u - v)‖ ^ 2)) t := by
  dsimp only
  have hu := (scalarRelativeFormDomain g D).subtypeL.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_scalarRelativeBoundedEvolution g D r hr b t)
  have h := ((scalarMinimalEnergy g).hasFDerivAt.comp_hasDerivAt t hu).clm_apply hu
  simp only [Function.comp_def, Submodule.subtypeL_apply,
    map_neg, neg_apply] at h
  rw [scalarMinimalEnergy_symm g (scalarRelativeBoundedEvolution g D r hr t b)
    (scalarRelativeBoundedGenerator g D r hr (scalarRelativeBoundedEvolution g D r hr t b)),
    scalarRelativeBoundedGenerator_energy] at h
  convert h using 1
  ring

/-- Physical scalar mass is nonincreasing along the same bounded trajectory. -/
theorem antitone_scalarRelativeBoundedEvolution_mass
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    Antitone (fun t => ‖scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr t b)‖ ^ 2) := by
  apply antitone_of_hasDerivAt_nonpos
    (fun t => hasDerivAt_scalarRelativeBoundedEvolution_mass g D r hr b t)
  intro t
  dsimp only [Pi.zero_apply]
  rw [scalarRelativeVariationalSolution_smul_energy_residual]
  have he := scalarMinimalEnergy_nonneg g
    (scalarRelativeVariationalSolution g D r hr
      (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr t b)))
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
  exact add_nonneg he (mul_nonneg hr.le (sq_nonneg _))

/-- The original physical energy is nonincreasing along the same bounded trajectory. -/
theorem antitone_scalarRelativeBoundedEvolution_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    Antitone (fun t => scalarMinimalEnergy g
      (scalarRelativeBoundedEvolution g D r hr t b)
      (scalarRelativeBoundedEvolution g D r hr t b)) := by
  apply antitone_of_hasDerivAt_nonpos
    (fun t => hasDerivAt_scalarRelativeBoundedEvolution_energy g D r hr b t)
  intro t
  dsimp only [Pi.zero_apply]
  have he := scalarMinimalEnergy_nonneg g
    (scalarRelativeBoundedEvolution g D r hr t b -
      scalarRelativeVariationalSolution g D r hr
        (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr t b)))
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
  exact add_nonneg he (mul_nonneg hr.le (sq_nonneg _))

/-- The original native H¹ norm is nonincreasing along the bounded trajectory. -/
theorem antitone_scalarRelativeBoundedEvolution_norm
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    Antitone (fun t => ‖scalarRelativeBoundedEvolution g D r hr t b‖) := by
  intro s t hst
  have hm := antitone_scalarRelativeBoundedEvolution_mass g D r hr b hst
  have he := antitone_scalarRelativeBoundedEvolution_energy g D r hr b hst
  have hs := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g
    (scalarRelativeBoundedEvolution g D r hr s b)
  have ht := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g
    (scalarRelativeBoundedEvolution g D r hr t b)
  rw [Submodule.norm_coe] at hs ht
  nlinarith [norm_nonneg (scalarRelativeBoundedEvolution g D r hr t b),
    norm_nonneg (scalarRelativeBoundedEvolution g D r hr s b)]

/-- At nonnegative times the actual native evolution is an operator contraction. -/
theorem norm_scalarRelativeBoundedEvolution_le (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    ‖scalarRelativeBoundedEvolution g D r hr t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro b
  simpa only [scalarRelativeBoundedEvolution_zero, ContinuousLinearMap.id_apply, one_mul] using
    antitone_scalarRelativeBoundedEvolution_norm g D r hr b ht

/-- Zero original energy forces the actual bounded generator to vanish. -/
theorem scalarRelativeBoundedGenerator_eq_zero_of_energy_eq_zero
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) (hb : scalarMinimalEnergy g b b = 0) :
    scalarRelativeBoundedGenerator g D r hr b = 0 := by
  let u := scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g b)
  have h := scalarRelativeVariationalSolution_energy_displacement_le g D r hr b
  change scalarMinimalEnergy g u u +
    r * ‖scalarH1ToL2 g u - scalarH1ToL2 g b‖ ^ 2 ≤ scalarMinimalEnergy g b b at h
  have he := scalarMinimalEnergy_nonneg g u
  rw [hb] at h
  have hz : ‖scalarH1ToL2 g u - scalarH1ToL2 g b‖ = 0 := by
    have hq : ‖scalarH1ToL2 g u - scalarH1ToL2 g b‖ ^ 2 ≤ 0 :=
      (mul_le_mul_iff_right₀ hr).mp (by nlinarith)
    nlinarith [norm_nonneg (scalarH1ToL2 g u - scalarH1ToL2 g b)]
  have hu : u = b := scalarRelativeFormDomain_scalarH1ToL2_injective g D
    (sub_eq_zero.mp (norm_eq_zero.mp hz))
  change r • (b - u) = 0
  rw [hu, sub_self, smul_zero]

/-- An input in the bounded generator's kernel is fixed by its actual exponential. -/
theorem scalarRelativeBoundedEvolution_eq_of_generator_eq_zero
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) (hb : scalarRelativeBoundedGenerator g D r hr b = 0)
    (t : ℝ) : scalarRelativeBoundedEvolution g D r hr t b = b := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun v => scalarRelativeBoundedEvolution g D r hr v b) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const
      (-scalarRelativeBoundedGenerator g D r hr) s).clm_apply (hasDerivAt_const s b)
    simpa only [scalarRelativeBoundedEvolution, smul_neg, neg_smul,
      mul_apply_eq_comp, neg_apply, hb, neg_zero, map_zero, add_zero] using h
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [scalarRelativeBoundedEvolution_zero, ContinuousLinearMap.id_apply] using h

/-- The zero relative domain has the identity evolution, including at negative times. -/
@[simp] theorem scalarRelativeBoundedEvolution_empty (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    scalarRelativeBoundedEvolution g ∅ r hr t = ContinuousLinearMap.id ℝ _ := by
  let : Subsingleton (scalarRelativeFormDomain g ∅) := by
    rw [scalarRelativeFormDomain_empty]
    infer_instance
  exact Subsingleton.elim _ _

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
