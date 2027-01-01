/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.MeasureTheory.SpatialWeightedIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import HarmonicMaps.Analysis.Calculus.SpatialWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radial weak derivatives and dilation

The distributional generator of dilations is obtained by testing each coordinate
weak derivative against the corresponding coordinate times a smooth test.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Integration by parts for the infinitesimal dilation vector field. -/
theorem MemW1pWitness.integral_radial_test_eq
    (hu : MemW1pWitness 2 u Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * ((d : ℝ) * φ x + fderiv ℝ φ x x)) =
      -∫ x in Ω, inner ℝ (hu.weakGrad x) x * φ x := by
  let ψ (j : Fin d) (x : E) := x j * φ x
  have hψ (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := by dsimp only [ψ]; fun_prop
  have hψc (j : Fin d) : HasCompactSupport (ψ j) := hφc.mul_left
  have hψs (j : Fin d) : tsupport (ψ j) ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hD (j : Fin d) (x : E) :
      fderiv ℝ (ψ j) x (EuclideanSpace.single j 1) =
        φ x + x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    have hh := (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.mul
      (hφ.differentiable (by simp) x).hasFDerivAt
    change HasFDerivAt (ψ j) _ x at hh
    rw [hh.fderiv]
    simp [add_comm]
  have hL (j : Fin d) : IntegrableOn
      (fun x => u x * fderiv ℝ (ψ j) x (EuclideanSpace.single j 1)) Ω :=
    (hu.memLp.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      (((hψ j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψc j).fderiv_apply (𝕜 := ℝ) _)
  have hR (j : Fin d) : IntegrableOn (fun x => hu.weakGrad x j * ψ j x) Ω :=
    ((hu.weakGrad_component_memLp j).locallyIntegrable (by norm_num))
      |>.integrable_smul_right_of_hasCompactSupport (hψ j).continuous (hψc j)
  have heq (j : Fin d) := hu.isWeakGrad j (ψ j) (hψ j) (hψc j) (hψs j)
  have hsum (x : E) : ∑ j : Fin d, fderiv ℝ (ψ j) x (EuclideanSpace.single j 1) =
      (d : ℝ) * φ x + fderiv ℝ φ x x := by
    simp_rw [hD]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    have hx : (∑ j : Fin d, x j • EuclideanSpace.single j 1) = x := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ φ x) hx
  calc
    _ = ∫ x in Ω, ∑ j : Fin d, u x * fderiv ℝ (ψ j) x (EuclideanSpace.single j 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [← Finset.mul_sum, hsum]
    _ = ∑ j : Fin d, ∫ x in Ω, u x * fderiv ℝ (ψ j) x (EuclideanSpace.single j 1) :=
      integral_finsetSum _ fun j _ => hL j
    _ = -∫ x in Ω, ∑ j : Fin d, hu.weakGrad x j * ψ j x := by
      simp_rw [heq]
      rw [Finset.sum_neg_distrib, integral_finsetSum _ fun j _ => hR j]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [ψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          star_trivial, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- Zero radial weak derivative gives the distributional dilation identity. -/
theorem MemW1pWitness.integral_radial_test_eq_zero
    (hu : MemW1pWitness 2 u Ω)
    (hrad : ∀ᵐ x ∂volume.restrict Ω, inner ℝ (hu.weakGrad x) x = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * ((d : ℝ) * φ x + fderiv ℝ φ x x)) = 0 := by
  rw [hu.integral_radial_test_eq hφ hφc hφs]
  have hz : (∫ x in Ω, inner ℝ (hu.weakGrad x) x * φ x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hrad] with x hx
    simp only [hx, zero_mul, Pi.zero_apply]
  rw [hz, neg_zero]

private theorem radial_test_hasDerivAt_zero
    {R : ℝ} (hu : MemW1pWitness 2 u (Metric.ball 0 R))
    (hrad : ∀ᵐ x ∂volume.restrict (Metric.ball 0 R), inner ℝ (hu.weakGrad x) x = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball 0 R)
    {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun s : ℝ => s ^ (d : ℝ) * ∫ x in Metric.ball 0 R, u x * φ (s • x)) 0 t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := R))⟩
  have hi : IntegrableOn u (Metric.ball 0 R) := hu.memLp.integrable (by norm_num)
  have hbound : ∀ᵐ x : E ∂volume.restrict (Metric.ball 0 R), ‖x‖ ≤ R := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hI := hasDerivAt_integral_mul_comp_smul_of_contDiff hi
    (q := fun x : E => x) (by fun_prop) hbound (hφ.of_le (by simp)) t
  let ψ : E → ℝ := fun x => φ (t • x)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by dsimp only [ψ]; fun_prop
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.smulOfNeZero t ht0.ne')
  have hψs : tsupport ψ ⊆ Metric.ball 0 R := by
    intro x hx
    have htx := hφs (tsupport_comp_subset_preimage φ
      (by fun_prop : Continuous (fun x : E => t • x)) hx)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le] at htx
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg x) ht).trans_lt htx
  have hD (x : E) : fderiv ℝ ψ x x = t * fderiv ℝ φ (t • x) x := by
    simp only [ψ, fderiv_comp_smul, smul_apply, smul_eq_mul]
  have heq := hu.integral_radial_test_eq_zero hrad hψ hψc hψs
  have hJ : IntegrableOn (fun x => u x * fderiv ℝ φ (t • x) x) (Metric.ball 0 R) := by
    apply hi.mul_continuousOn_of_subset _ measurableSet_ball
      Metric.isBounded_ball.isCompact_closure subset_closure
    exact (((hφ.continuous_fderiv (by simp)).comp
      (by fun_prop)).clm_apply continuous_id).continuousOn
  have hIp : IntegrableOn (fun x => u x * φ (t • x)) (Metric.ball 0 R) :=
    hi.mul_continuousOn_of_subset (hφ.continuous.comp (by fun_prop)).continuousOn
      measurableSet_ball
      Metric.isBounded_ball.isCompact_closure subset_closure
  have heq' : (d : ℝ) * (∫ x in Metric.ball 0 R, u x * φ (t • x)) +
      t * (∫ x in Metric.ball 0 R, u x * fderiv ℝ φ (t • x) x) = 0 := by
    simpa only [hD, ψ, mul_add, mul_left_comm (u _) (d : ℝ), mul_left_comm (u _) t,
      integral_add (hIp.const_mul (d : ℝ)) (hJ.const_mul t), integral_const_mul] using heq
  have hp := (Real.hasDerivAt_rpow_const (p := (d : ℝ)) (Or.inl ht0.ne')).mul hI
  convert! hp using 1
  rw [Real.rpow_sub ht0 (d : ℝ) 1, Real.rpow_one]
  field_simp [ht0.ne']
  rw [heq']
  ring

/-- On a ball, the dilation-invariant test pairing is constant for all contracting scales. -/
theorem MemW1pWitness.integral_dilated_test_eq_of_radial_eq_zero
    {R : ℝ} (hu : MemW1pWitness 2 u (Metric.ball 0 R))
    (hrad : ∀ᵐ x ∂volume.restrict (Metric.ball 0 R), inner ℝ (hu.weakGrad x) x = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball 0 R)
    {t : ℝ} (ht : 1 ≤ t) :
    t ^ (d : ℝ) * (∫ x in Metric.ball 0 R, u x * φ (t • x)) =
      ∫ x in Metric.ball 0 R, u x * φ x := by
  let f (s : ℝ) := s ^ (d : ℝ) * ∫ x in Metric.ball 0 R, u x * φ (s • x)
  have hd (s : ℝ) (hs : s ∈ Icc 1 t) : HasDerivAt f 0 s :=
    radial_test_hasDerivAt_zero hu hrad hφ hφc hφs hs.1
  have hc := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
    t (right_mem_Icc.mpr ht)
  simpa only [f, Real.one_rpow, one_mul, one_smul] using hc

/-- A zero radial weak derivative implies invariance under each contraction, almost everywhere. -/
theorem MemW1pWitness.comp_smul_ae_eq_of_radial_eq_zero
    {R : ℝ} (hu : MemW1pWitness 2 u (Metric.ball 0 R))
    (hrad : ∀ᵐ x ∂volume.restrict (Metric.ball 0 R), inner ℝ (hu.weakGrad x) x = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (fun x => u (r • x)) =ᵐ[volume.restrict (Metric.ball 0 R)] u := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := R))⟩
  have hpre : Metric.ball (0 : E) R ⊆
      (fun x => (0 : E) + r • x) ⁻¹' Metric.ball 0 R := by
    intro x hx
    simp only [mem_preimage, zero_add, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg x) hr1).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  let hur : MemW1pWitness 2 (fun x => u (r • x)) (Metric.ball 0 R) :=
    ((hu.compAddSmul 0 hr.ne').restrict Metric.isOpen_ball hpre).congr
      (Eventually.of_forall fun x => by simp)
  have huL := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hu.memLp.locallyIntegrable (by norm_num))
  have hurL := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hur.memLp.locallyIntegrable (by norm_num))
  have hz := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hurL.sub huL) ?_
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr hz] with x hx
    exact sub_eq_zero.mp hx
  intro φ hφ hφc hφs
  have hiu : IntegrableOn u (Metric.ball 0 R) := hu.memLp.integrable (by norm_num)
  have hiru : IntegrableOn (fun x => u (r • x)) (Metric.ball 0 R) :=
    hur.memLp.integrable (by norm_num)
  have hi : IntegrableOn (fun x => u x * φ x) (Metric.ball 0 R) :=
    hiu.mul_continuousOn_of_subset hφ.continuous.continuousOn
      measurableSet_ball Metric.isBounded_ball.isCompact_closure subset_closure
  have hir : IntegrableOn (fun x => u (r • x) * φ x) (Metric.ball 0 R) :=
    hiru.mul_continuousOn_of_subset hφ.continuous.continuousOn
      measurableSet_ball Metric.isBounded_ball.isCompact_closure subset_closure
  have hzero (x : E) (hx : x ∉ Metric.ball 0 R) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hxs => hx (hφs hxs))
  have hzero' (x : E) (hx : x ∉ Metric.ball 0 R) : φ (r⁻¹ • x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    apply hx
    have hnorm : ‖r⁻¹ • x‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hφs hxs
    have hnormle : ‖x‖ ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact le_mul_of_one_le_left (norm_nonneg x) ((one_le_inv₀ hr).mpr hr1)
    simpa only [Metric.mem_ball, dist_zero_right] using hnormle.trans_lt hnorm
  have hfull : (∫ x, u (r • x) * φ x) =
      r⁻¹ ^ (d : ℝ) * ∫ x in Metric.ball 0 R, u x * φ (r⁻¹ • x) := by
    have heq := Measure.integral_comp_smul volume
      (fun x : E => u x * φ (r⁻¹ • x)) r
    simp only [inv_smul_smul₀ hr.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hr d)), smul_eq_mul] at heq
    rw [heq, Real.rpow_natCast, inv_pow]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hzero' x hx, mul_zero])).symm
  have heq := hu.integral_dilated_test_eq_of_radial_eq_zero hrad hφ hφc hφs
    ((one_le_inv₀ hr).mpr hr1)
  have hpair : (∫ x in Metric.ball 0 R, u (r • x) * φ x) =
      ∫ x in Metric.ball 0 R, u x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hzero x hx, mul_zero]), hfull, heq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.ball (0 : E) R) (fun x hx => by simp [hzero x hx])]
  change (∫ x in Metric.ball 0 R, φ x * (u (r • x) - u x)) = 0
  have he (x : E) : φ x * (u (r • x) - u x) = u (r • x) * φ x - u x * φ x := by ring
  simp_rw [he]
  rw [integral_sub hir hi, hpair, sub_self]

/-- A locally Sobolev map with zero radial weak derivative is dilation invariant a.e.
The exceptional set is allowed to depend on the dilation at this stage. -/
theorem comp_smul_ae_eq_of_locally_radial_eq_zero
    {n : ℕ} {v : E → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : ℕ, ∀ a, MemW1pWitness 2 (fun x => v x a)
      (Metric.ball 0 ((j : ℝ) + 1)))
    (hrad : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (Metric.ball 0 ((j : ℝ) + 1)),
      weakDifferential (hv j) x x = 0)
    {r : ℝ} (hr : 0 < r) : (fun x => v (r • x)) =ᵐ[volume] v := by
  have hcontract (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
      (fun x => v (s • x)) =ᵐ[volume] v := by
    have hlocal (j : ℕ) : (fun x => v (s • x)) =ᵐ[
        volume.restrict (Metric.ball 0 ((j : ℝ) + 1))] v := by
      have ha (a : Fin n) := (hv j a).comp_smul_ae_eq_of_radial_eq_zero
        (by
          filter_upwards [hrad j] with x hx
          simp only [← weakDifferential_apply_component, hx, PiLp.zero_apply]) hs hs1
      filter_upwards [ae_all_iff.mpr ha] with x hx
      ext a
      exact hx a
    have hcover : (⋃ j : ℕ, Metric.ball (0 : E) ((j : ℝ) + 1)) = univ := by
      apply iUnion_eq_univ_iff.mpr
      intro x
      obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
      refine ⟨j, ?_⟩
      simpa only [Metric.mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcover]
    exact (ae_restrict_iUnion_iff _ _).mpr hlocal
  by_cases hr1 : r ≤ 1
  · exact hcontract r hr hr1
  have hinv := hcontract r⁻¹ (inv_pos.mpr hr) ((inv_le_one₀ hr).mpr (le_of_not_ge hr1))
  have hc := (Measure.quasiMeasurePreserving_smul (volume : Measure E) hr.ne').ae hinv
  filter_upwards [hc] with x hx
  simpa only [inv_smul_smul₀ hr.ne'] using hx.symm
end DeGiorgi
