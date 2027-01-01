/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.MeasureTheory.TranslatedWeightedIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Translation equality from a zero weak directional derivative

The actual locally Sobolev map is invariant almost everywhere under each fixed
translation with zero weak derivative. The exceptional set may depend on the
translation; no simultaneously invariant representative is asserted.

The proof uses signed translated-test differentiation, coordinate weak integration
by parts, and the fundamental lemma for smooth compactly supported tests.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem integral_directional_test_eq_zero
    (hu : MemW1pWitness 2 u Ω) (a : E)
    (hdir : ∀ᵐ x ∂volume.restrict Ω, inner ℝ (hu.weakGrad x) a = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * fderiv ℝ φ x a) = 0 := by
  have hL (j : Fin d) : IntegrableOn
      (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) Ω :=
    (hu.memLp.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have hR (j : Fin d) : IntegrableOn (fun x => hu.weakGrad x j * φ x) Ω :=
    ((hu.weakGrad_component_memLp j).locallyIntegrable (by norm_num))
      |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have heq (j : Fin d) := hu.isWeakGrad j φ hφ hφc hφs
  have hsum (x : E) :
      ∑ j : Fin d, a j * fderiv ℝ φ x (EuclideanSpace.single j 1) = fderiv ℝ φ x a := by
    have ha : (∑ j : Fin d, a j • EuclideanSpace.single j 1) = a := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr a
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ φ x) ha
  calc
    _ = ∫ x in Ω, ∑ j : Fin d, a j *
        (u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [mul_left_comm (a _) (u x), ← Finset.mul_sum, hsum]
    _ = ∑ j : Fin d, a j *
        ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      rw [integral_finsetSum _ fun j _ => (hL j).const_mul (a j)]
      simp only [integral_const_mul]
    _ = -∫ x in Ω, ∑ j : Fin d, a j * (hu.weakGrad x j * φ x) := by
      simp_rw [heq, mul_neg]
      rw [Finset.sum_neg_distrib,
        integral_finsetSum _ fun j _ => (hR j).const_mul (a j)]
      simp only [integral_const_mul]
    _ = 0 := by
      have hz : (∫ x in Ω, ∑ j : Fin d, a j * (hu.weakGrad x j * φ x)) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hdir] with x hx
        have hs : (∑ j : Fin d, a j * (hu.weakGrad x j * φ x)) =
            inner ℝ (hu.weakGrad x) a * φ x := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Pi.star_apply, star_trivial, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        simp only [hs, hx, zero_mul, Pi.zero_apply]
      rw [hz, neg_zero]

private theorem integral_translated_test_eq_of_directional_eq_zero
    {R : ℝ} (hu : MemW1pWitness 2 u (Metric.ball 0 R)) (a : E)
    (hdir : ∀ᵐ x ∂volume.restrict (Metric.ball 0 R),
      inner ℝ (hu.weakGrad x) a = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      tsupport (fun x => φ (x - t • a)) ⊆ Metric.ball 0 R) :
    (∫ x in Metric.ball 0 R, u x * φ (x - a)) =
      ∫ x in Metric.ball 0 R, u x * φ x := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := R))⟩
  have hi : IntegrableOn u (Metric.ball 0 R) := hu.memLp.integrable (by norm_num)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  let f (t : ℝ) := ∫ x in Metric.ball 0 R, u x * φ (x - t • a)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hh := hasFDerivAt_integral_mul_comp_sub_of_lipschitz hi
      measurableSet_ball Metric.isBounded_ball hC (t • a)
    have hline : HasDerivAt (fun s : ℝ => s • a) a t := by
      simpa using (hasDerivAt_id t).smul_const a
    have hd := hh.2.comp_hasDerivAt t hline
    let ψ : E → ℝ := fun x => φ (x - t • a)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by dsimp only [ψ]; fun_prop
    have hψc : HasCompactSupport ψ := by
      have hc := hφc.comp_homeomorph (Homeomorph.addRight (-(t • a)))
      change HasCompactSupport (fun x => φ (x + -(t • a))) at hc
      simpa only [ψ, sub_eq_add_neg] using hc
    have hz := integral_directional_test_eq_zero hu a hdir hψ hψc (hpath t ht)
    have hvalue : (∫ x in Metric.ball 0 R, -u x • fderiv ℝ φ (x - t • a)) a = 0 := by
      rw [ContinuousLinearMap.integral_apply hh.1]
      simp only [smul_apply, smul_eq_mul, neg_mul, integral_neg]
      simpa only [ψ, fderiv_comp_sub, neg_zero] using congrArg Neg.neg hz
    simpa only [f, Function.comp_def, hvalue] using hd
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)
  simpa only [f, one_smul, zero_smul, sub_zero] using hc

private theorem locallyIntegrable_of_ball_witnesses
    (hu : ∀ j : ℕ, MemW1pWitness 2 u (Metric.ball 0 ((j : ℝ) + 1))) :
    LocallyIntegrable u volume := by
  intro x
  obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.ball (0 : E) ((j : ℝ) + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) ((j : ℝ) + 1))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := (j : ℝ) + 1))⟩
  exact ⟨_, Metric.isOpen_ball.mem_nhds hx, (hu j).memLp.integrable (by norm_num)⟩

private theorem locallyIntegrable_comp_add
    (hu : LocallyIntegrable u volume) (a : E) :
    LocallyIntegrable (fun x => u (x + a)) volume := by
  let τ : E ≃ₜ E := Homeomorph.addRight a
  have hτ : MeasurePreserving τ volume volume := measurePreserving_add_right volume a
  intro x
  obtain ⟨V, hV, huV⟩ := hu (τ x)
  refine ⟨τ ⁻¹' V, τ.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  exact (hτ.integrableOn_comp_preimage τ.measurableEmbedding (f := u) (s := V)).mpr huV

private theorem comp_add_ae_eq_of_scalar_locally_directional_eq_zero
    (hu : ∀ j : ℕ, MemW1pWitness 2 u (Metric.ball 0 ((j : ℝ) + 1))) (a : E)
    (hdir : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (Metric.ball 0 ((j : ℝ) + 1)),
      inner ℝ ((hu j).weakGrad x) a = 0) :
    (fun x => u (x + a)) =ᵐ[volume] u := by
  have huL := locallyIntegrable_of_ball_witnesses hu
  apply ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_comp_add huL a) huL
  intro φ hφ hφc
  obtain ⟨S, _, hS⟩ := hφc.isBounded.exists_pos_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt (S + ‖a‖)
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      tsupport (fun x => φ (x - t • a)) ⊆ Metric.ball (0 : E) ((j : ℝ) + 1) := by
    intro x hx
    have hs := hS _ (tsupport_comp_subset_preimage φ
      (by fun_prop : Continuous (fun x : E => x - t • a)) hx)
    have hn : ‖t • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hx' : ‖x‖ ≤ S + ‖a‖ :=
      (norm_le_norm_sub_add x (t • a)).trans (add_le_add hs hn)
    simpa only [Metric.mem_ball, dist_zero_right] using hx'.trans_lt (hj.trans (lt_add_one _))
  have h0 : tsupport φ ⊆ Metric.ball (0 : E) ((j : ℝ) + 1) := by
    simpa only [zero_smul, sub_zero] using hpath 0 (left_mem_Icc.mpr zero_le_one)
  have h1 : tsupport (fun x => φ (x - a)) ⊆
      Metric.ball (0 : E) ((j : ℝ) + 1) := by
    simpa only [one_smul] using hpath 1 (right_mem_Icc.mpr zero_le_one)
  have hz (x : E) (hx : x ∉ Metric.ball (0 : E) ((j : ℝ) + 1)) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hxs => hx (h0 hxs))
  have hz' (x : E) (hx : x ∉ Metric.ball (0 : E) ((j : ℝ) + 1)) : φ (x - a) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => φ (y - a))
      (fun hxs => hx (h1 hxs))
  have heq := integral_translated_test_eq_of_directional_eq_zero
    (hu j) a (hdir j) hφ hφc hpath
  have hpair : (∫ x, u x * φ (x - a)) = ∫ x, u x * φ x := by
    calc
      _ = ∫ x in Metric.ball (0 : E) ((j : ℝ) + 1), u x * φ (x - a) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by rw [hz' x hx, mul_zero])).symm
      _ = ∫ x in Metric.ball (0 : E) ((j : ℝ) + 1), u x * φ x := heq
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hz x hx, mul_zero])
  calc
    _ = ∫ x, u (x + a) * φ x := by simp only [smul_eq_mul, mul_comm]
    _ = ∫ x, u x * φ (x - a) := by
      have ht := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun x => u x * φ (x - a)) a
      simpa only [add_sub_cancel_right] using ht
    _ = ∫ x, u x * φ x := hpair
    _ = _ := by simp only [smul_eq_mul, mul_comm]

/-- A locally Sobolev map whose actual weak differential vanishes in a fixed direction
is invariant under that translation almost everywhere. The exceptional set may depend on `a`.
No global Sobolev norm or simultaneously invariant representative is required. -/
theorem comp_add_ae_eq_of_locally_directional_eq_zero
    {n : ℕ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : ℕ, ∀ b, MemW1pWitness 2 (fun x => v x b)
      (Metric.ball 0 ((j : ℝ) + 1))) (a : E)
    (hdir : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (Metric.ball 0 ((j : ℝ) + 1)),
      weakDifferential (hv j) x a = 0) :
    (fun x => v (x + a)) =ᵐ[volume] v := by
  have ha (b : Fin n) := comp_add_ae_eq_of_scalar_locally_directional_eq_zero
    (fun j => hv j b) a (fun j => by
      filter_upwards [hdir j] with x hx
      simp only [← weakDifferential_apply_component, hx, PiLp.zero_apply])
  filter_upwards [ae_all_iff.mpr ha] with x hx
  ext b
  exact hx b
end DeGiorgi
