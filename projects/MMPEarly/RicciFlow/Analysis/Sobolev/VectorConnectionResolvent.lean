/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorWeakConnectionLaplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive-shift resolvents of the native weak vector connection Laplacian

The resolvents are produced by the actual coercive covariant energy on native H¹.
Their true L² realizations invert the same variational connection Laplacian.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual shifted mass plus covariant energy, as a continuous bilinear form. -/
def vectorShiftedEnergy (g : SmoothRiemannianMetric I M) (r : ℝ) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 →L[ℝ] ℝ :=
  r • (innerSL ℝ).bilinearComp (TensorH1ComplToTensorL2 g 1 0)
    (TensorH1ComplToTensorL2 g 1 0) +
  (innerSL ℝ).bilinearComp (tensorCovGradL2Compl g 1 0) (tensorCovGradL2Compl g 1 0)

/-- The bilinear form uses the exact physical mass and completed covariant-gradient pairing. -/
theorem vectorShiftedEnergy_apply (g : SmoothRiemannianMetric I M) (r : ℝ)
    (a b : TensorH1Compl g 1 0) :
    vectorShiftedEnergy g r a b =
      r * ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ +
      ⟪tensorCovGradL2Compl g 1 0 a, tensorCovGradL2Compl g 1 0 b⟫_ℝ := rfl

private lemma coercive_bound (g : SmoothRiemannianMetric I M) (r : ℝ)
    (a : TensorH1Compl g 1 0) :
    min r 1 * ‖a‖ * ‖a‖ ≤ vectorShiftedEnergy g r a a := by
  rw [vectorShiftedEnergy_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [show min r 1 * ‖a‖ * ‖a‖ = min r 1 * ‖a‖ ^ 2 by ring,
    vectorH1_norm_sq_eq_mass_add_covGrad, mul_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left r 1))
      (sq_nonneg ‖TensorH1ComplToTensorL2 g 1 0 a‖),
    mul_nonneg (sub_nonneg.mpr (min_le_right r 1))
      (sq_nonneg ‖tensorCovGradL2Compl g 1 0 a‖)]

/-- Every positive shift gives a coercive form on the existing native H¹ Hilbert space. -/
theorem vectorShiftedEnergy_coercive (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : IsCoercive (vectorShiftedEnergy g r) :=
  ⟨min r 1, lt_min hr zero_lt_one, coercive_bound g r⟩

/-- The produced native H¹ solution operator for a positive shift. -/
def vectorConnectionResolventH1 (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    TensorL2 1 0 g →L[ℝ] TensorH1Compl g 1 0 :=
  (vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (TensorH1ComplToTensorL2 g 1 0).adjoint

/-- The actual true-L² resolvent is the native inclusion of the produced H¹ solution. -/
def vectorConnectionResolvent (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g :=
  (TensorH1ComplToTensorL2 g 1 0).comp (vectorConnectionResolventH1 g r hr)

/-- The produced solution satisfies the shifted weak identity against every native H¹ vector. -/
theorem vectorConnectionResolventH1_weak (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0) :
    r * ⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionResolventH1 g r hr f),
      TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ +
      ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ = ⟪f, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ := by
  rw [← vectorShiftedEnergy_apply]
  rw [← (vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin_apply]
  change ⟪(vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin
    ((vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin.symm
      ((TensorH1ComplToTensorL2 g 1 0).adjoint f)), b⟫_ℝ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (TensorH1ComplToTensorL2 g 1 0).adjoint_inner_left b f

/-- The full shifted weak identity uniquely determines the native H¹ solution. -/
theorem vectorConnectionResolventH1_unique (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (a : TensorH1Compl g 1 0)
    (ha : ∀ b : TensorH1Compl g 1 0,
      r * ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ +
        ⟪tensorCovGradL2Compl g 1 0 a, tensorCovGradL2Compl g 1 0 b⟫_ℝ =
          ⟪f, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) :
    a = vectorConnectionResolventH1 g r hr f := by
  apply (vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro b
  rw [(vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin_apply,
    (vectorShiftedEnergy_coercive g r hr).continuousLinearEquivOfBilin_apply,
    vectorShiftedEnergy_apply, vectorShiftedEnergy_apply, ha,
    vectorConnectionResolventH1_weak]

/-- The exact shifted energy and coefficient-one native norm are preserved. -/
theorem vectorConnectionResolvent_energy (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    r * ‖vectorConnectionResolvent g r hr f‖ ^ 2 +
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f)‖ ^ 2 =
        ⟪f, vectorConnectionResolvent g r hr f⟫_ℝ ∧
    ‖vectorConnectionResolventH1 g r hr f‖ ^ 2 = ‖vectorConnectionResolvent g r hr f‖ ^ 2 +
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f)‖ ^ 2 := by
  constructor
  · simpa only [real_inner_self_eq_norm_sq, vectorConnectionResolvent,
      ContinuousLinearMap.comp_apply] using
      vectorConnectionResolventH1_weak g r hr f (vectorConnectionResolventH1 g r hr f)
  · exact vectorH1_norm_sq_eq_mass_add_covGrad g _

/-- The sharp mass bound and safe native H¹ bound use only the positive shift. -/
theorem vectorConnectionResolvent_bounds (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    ‖vectorConnectionResolvent g r hr f‖ ≤ r⁻¹ * ‖f‖ ∧
    ‖vectorConnectionResolventH1 g r hr f‖ ≤ (min r 1)⁻¹ * ‖f‖ := by
  have he := (vectorConnectionResolvent_energy g r hr f).1
  have hn := (vectorConnectionResolvent_energy g r hr f).2
  have hcs := real_inner_le_norm f (vectorConnectionResolvent g r hr f)
  have hf := norm_nonneg f
  have hm := norm_nonneg (vectorConnectionResolvent g r hr f)
  have hh := norm_nonneg (vectorConnectionResolventH1 g r hr f)
  have hj : ‖vectorConnectionResolvent g r hr f‖ ≤
      ‖vectorConnectionResolventH1 g r hr f‖ := by
    nlinarith [sq_nonneg ‖tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f)‖]
  have h₁ : r * ‖vectorConnectionResolvent g r hr f‖ ≤ ‖f‖ := by
    nlinarith [sq_nonneg ‖tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f)‖]
  have hc : min r 1 * ‖vectorConnectionResolventH1 g r hr f‖ *
      ‖vectorConnectionResolventH1 g r hr f‖ ≤ ⟪f, vectorConnectionResolvent g r hr f⟫_ℝ := by
    have hc := coercive_bound g r (vectorConnectionResolventH1 g r hr f)
    rw [vectorShiftedEnergy_apply, vectorConnectionResolventH1_weak] at hc
    exact hc
  have h₂ : min r 1 * ‖vectorConnectionResolventH1 g r hr f‖ ≤ ‖f‖ := by
    by_cases hz : ‖vectorConnectionResolventH1 g r hr f‖ = 0
    · simpa only [hz, mul_zero] using hf
    apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne hh (Ne.symm hz))).mp
    exact (hc.trans hcs).trans (mul_le_mul_of_nonneg_left hj hf)
  constructor
  · calc
      _ = r⁻¹ * (r * ‖vectorConnectionResolvent g r hr f‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      _ ≤ r⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left h₁ (le_of_lt (inv_pos.mpr hr))
  · calc
      _ = (min r 1)⁻¹ * (min r 1 * ‖vectorConnectionResolventH1 g r hr f‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ (lt_min hr zero_lt_one).ne', one_mul]
      _ ≤ (min r 1)⁻¹ * ‖f‖ :=
        mul_le_mul_of_nonneg_left h₂ (le_of_lt (inv_pos.mpr (lt_min hr zero_lt_one)))

/-- The resolvent supplies actual graph membership and the exact shifted operator output. -/
theorem vectorConnectionResolvent_graph (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    (vectorConnectionResolvent g r hr f, f-r • vectorConnectionResolvent g r hr f) ∈
      (vectorWeakConnectionLaplacian g).graph := by
  apply (vectorWeakConnectionLaplacian_graph g _ _).mpr
  refine ⟨vectorConnectionResolventH1 g r hr f, rfl, fun b => ?_⟩
  rw [inner_sub_left, real_inner_smul_left]
  have h := vectorConnectionResolventH1_weak g r hr f b
  change r * ⟪vectorConnectionResolvent g r hr f, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ + _ = _ at h
  linarith

/-- Applying the resolvent after the actual shifted operator recovers every domain element. -/
theorem vectorConnectionResolvent_inverse (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (z : (vectorWeakConnectionLaplacian g).domain) :
    vectorConnectionResolvent g r hr
      (vectorWeakConnectionLaplacian g z+r • (z : TensorL2 1 0 g)) = (z : TensorL2 1 0 g) := by
  obtain ⟨a, ha, _⟩ := vectorWeakConnectionLaplacian_unique_lift g z
  have hu : a = vectorConnectionResolventH1 g r hr
      (vectorWeakConnectionLaplacian g z+r • (z : TensorL2 1 0 g)) := by
    apply vectorConnectionResolventH1_unique
    intro b
    rw [inner_add_left, real_inner_smul_left, ha.1, ha.2.1 b]
    ring
  exact (congrArg (TensorH1ComplToTensorL2 g 1 0) hu).symm.trans ha.1

/-- The range is exactly the domain of the same weak connection Laplacian. -/
theorem range_vectorConnectionResolvent (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) :
    Set.range (vectorConnectionResolvent g r hr) =
      ((vectorWeakConnectionLaplacian g).domain : Set (TensorL2 1 0 g)) := by
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (vectorConnectionResolvent_graph g r hr f)
  · intro hu
    exact ⟨vectorWeakConnectionLaplacian g ⟨u, hu⟩+r • u,
      vectorConnectionResolvent_inverse g r hr ⟨u, hu⟩⟩

/-- The actual true-L² resolvent is injective. -/
theorem vectorConnectionResolvent_injective (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : Function.Injective (vectorConnectionResolvent g r hr) := by
  intro f h he
  have ho := (vectorWeakConnectionLaplacian g).mem_graph_snd_inj
    (vectorConnectionResolvent_graph g r hr f) (vectorConnectionResolvent_graph g r hr h) he
  rw [he] at ho
  have hc := congrArg (fun x => x+r • vectorConnectionResolvent g r hr h) ho
  simpa only [sub_add_cancel] using hc

/-- Its dense range follows from the actual dense operator domain, without a surjectivity claim. -/
theorem denseRange_vectorConnectionResolvent (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : DenseRange (vectorConnectionResolvent g r hr) := by
  change Dense (Set.range (vectorConnectionResolvent g r hr))
  rw [range_vectorConnectionResolvent]
  exact dense_vectorWeakConnectionLaplacian_domain g

/-- The bounded true-L² resolvent has the actual symmetric pairing law. -/
theorem vectorConnectionResolvent_symmetric (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f h : TensorL2 1 0 g) :
    ⟪vectorConnectionResolvent g r hr f, h⟫_ℝ =
      ⟪f, vectorConnectionResolvent g r hr h⟫_ℝ := by
  have hf := vectorConnectionResolventH1_weak g r hr f (vectorConnectionResolventH1 g r hr h)
  have hh := vectorConnectionResolventH1_weak g r hr h (vectorConnectionResolventH1 g r hr f)
  change r * ⟪vectorConnectionResolvent g r hr f, vectorConnectionResolvent g r hr h⟫_ℝ +
    _ = ⟪f, vectorConnectionResolvent g r hr h⟫_ℝ at hf
  change r * ⟪vectorConnectionResolvent g r hr h, vectorConnectionResolvent g r hr f⟫_ℝ +
    _ = ⟪h, vectorConnectionResolvent g r hr f⟫_ℝ at hh
  rw [real_inner_comm (vectorConnectionResolvent g r hr f) (vectorConnectionResolvent g r hr h),
    real_inner_comm (tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr f))
      (tensorCovGradL2Compl g 1 0 (vectorConnectionResolventH1 g r hr h)),
    real_inner_comm (vectorConnectionResolvent g r hr f) h] at hh
  linarith

/-- Positive shift yields a nonnegative bounded resolvent pairing. -/
theorem vectorConnectionResolvent_nonneg (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    0 ≤ ⟪vectorConnectionResolvent g r hr f, f⟫_ℝ := by
  rw [real_inner_comm, ← (vectorConnectionResolvent_energy g r hr f).1]
  positivity

/-- The compact inverse uses the literal signed rough-Laplacian output from the same operator. -/
theorem vectorConnectionResolvent_core (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (T : SmoothCcTensor g 1 0) :
    vectorConnectionResolvent g r hr
      ((vectorWeakConnectionCoreOutput g T : TensorL2 1 0 g)+r • (T : TensorL2 1 0 g)) =
        (T : TensorL2 1 0 g) := by
  obtain ⟨h, hT⟩ := vectorWeakConnectionLaplacian_core g T
  simpa only [hT] using vectorConnectionResolvent_inverse g r hr ⟨(T : TensorL2 1 0 g), h⟩

/-- The two-rate identity has the actual positive-shift sign and the same produced family. -/
theorem vectorConnectionResolvent_identity (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    vectorConnectionResolvent g r hr - vectorConnectionResolvent g s hs =
      (s-r) • ((vectorConnectionResolvent g r hr).comp (vectorConnectionResolvent g s hs)) := by
  ext f
  have hu : vectorConnectionResolventH1 g r hr f-vectorConnectionResolventH1 g s hs f =
      vectorConnectionResolventH1 g r hr ((s-r) • vectorConnectionResolvent g s hs f) := by
    apply vectorConnectionResolventH1_unique
    intro b
    simp only [map_sub, inner_sub_left, real_inner_smul_left]
    have h₁ := vectorConnectionResolventH1_weak g r hr f b
    have h₂ := vectorConnectionResolventH1_weak g s hs f b
    change r * ⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionResolventH1 g r hr f), _⟫_ℝ +
      _ = _ at h₁
    change s * ⟪vectorConnectionResolvent g s hs f, _⟫_ℝ + _ = _ at h₂
    change r * (⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionResolventH1 g r hr f), _⟫_ℝ -
      ⟪vectorConnectionResolvent g s hs f, _⟫_ℝ) + _ = _
    nlinarith
  have hj := congrArg (TensorH1ComplToTensorL2 g 1 0) hu
  simpa only [map_sub, map_smul, vectorConnectionResolvent, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply] using hj

/-- Resolvents at two positive shifts commute as actual continuous linear maps. -/
theorem vectorConnectionResolvent_commute (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (vectorConnectionResolvent g r hr).comp (vectorConnectionResolvent g s hs) =
      (vectorConnectionResolvent g s hs).comp (vectorConnectionResolvent g r hr) := by
  by_cases h : s = r
  · subst s
    rfl
  have ht := vectorConnectionResolvent_identity g s r hs hr
  have hn := congrArg Neg.neg ht
  have he : (s-r) • ((vectorConnectionResolvent g r hr).comp
      (vectorConnectionResolvent g s hs)) =
      (s-r) • ((vectorConnectionResolvent g s hs).comp (vectorConnectionResolvent g r hr)) := by
    rw [← vectorConnectionResolvent_identity]
    simpa only [neg_sub, ← neg_smul] using hn
  have hi := congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => (s-r)⁻¹ • F) he
  simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h), one_smul] using hi

/-- The full weak identity uniquely determines the entire produced native solution family. -/
theorem vectorConnectionResolventH1_family_unique (g : SmoothRiemannianMetric I M)
    (RH : (r : ℝ) → 0 < r → TensorL2 1 0 g →L[ℝ] TensorH1Compl g 1 0)
    (hRH : ∀ (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (b : TensorH1Compl g 1 0),
      r * ⟪TensorH1ComplToTensorL2 g 1 0 (RH r hr f), TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ +
        ⟪tensorCovGradL2Compl g 1 0 (RH r hr f), tensorCovGradL2Compl g 1 0 b⟫_ℝ =
          ⟪f, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) :
    RH = vectorConnectionResolventH1 g := by
  funext r hr
  ext f
  exact vectorConnectionResolventH1_unique g r hr f (RH r hr f) (hRH r hr f)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
