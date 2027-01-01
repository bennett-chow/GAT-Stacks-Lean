import RicciFlow.CheegerNaber2015.CodimensionTwo.CoordinateDirichlet.CoordinateBound
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension

/-! Energy convergence of harmonic corrections under uniform conductivity perturbations. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace
namespace DeGiorgi
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ}
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem half_coercive_of_flux_close {A : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : ∀ ξ : Euc d, ‖matMulE A ξ - ξ‖ ≤ ε * ‖ξ‖) (ξ : Euc d) :
    (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE A ξ⟫ := by
  have H := neg_le_of_abs_le (abs_real_inner_le_norm ξ (matMulE A ξ - ξ))
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at H
  have hh := mul_le_mul_of_nonneg_left (h ξ) (norm_nonneg ξ)
  nlinarith [mul_le_mul_of_nonneg_right hε (sq_nonneg ‖ξ‖)]

/-- A single disk constant bounds the L² error in both the solutions and their actual
gradients, uniformly over smooth positive definite local conductivities. -/
theorem exists_coordinate_dirichlet_perturbation_constant (hd : 2 ≤ d) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ C ≥ (0 : ℝ), ∀ (A : Euc d → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) (ball 0 R)) →
      (∀ x ∈ ball (0 : Euc d) R, (A x).PosDef) → ∀ ε ≥ (0 : ℝ), ε ≤ 1 / 2 →
      (∀ x ∈ ball (0 : Euc d) r, ∀ ξ, ‖matMulE (A x) ξ - ξ‖ ≤ ε * ‖ξ‖) →
      ∀ j : Fin d, ∃ v : Euc d → ℝ, ContDiffOn ℝ ∞ v (ball 0 r) ∧
      ContinuousOn v (closedBall 0 r) ∧ (∀ x ∈ sphere 0 r, v x = x j) ∧
      (∀ x ∈ closedBall 0 r, |v x| ≤ r) ∧
      (∀ x ∈ ball (0 : Euc d) r, (∑ i, fderiv ℝ
        (fun z => matMulE (A z) (smoothGradField v z) i) x (EuclideanSpace.single i 1)) = 0) ∧
      (∫ x in ball (0 : Euc d) r, ‖smoothGradField v x - EuclideanSpace.single j 1‖ ^ (2 : ℝ))
        ^ (1 / (2 : ℝ)) ≤ C * ε ∧
      (eLpNorm (fun x => v x - x j) 2 (volume.restrict (ball 0 r))).toReal ≤ C * ε := by
  let : NeZero d := ⟨by omega⟩
  let Ω := ball (0 : Euc d) r
  let S := Real.sqrt (volume.real Ω)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨C,hC,HC⟩ := exists_harmonic_coordinates_with_affine_energy_bound hd hr
  refine ⟨(max C 1) * 2 * S, by positivity, fun A hA hpos ε hε hsmall happ j => ?_⟩
  obtain ⟨B,hBA,hposB,_⟩ := exists_smoothEllipticBilinearForm_extension isOpen_ball
    (isCompact_closedBall (0 : Euc d) r) (closedBall_subset_ball hrR) A hA hpos
  have hflux (x : Euc d) (hx : x ∈ Ω) (ξ : Euc d) :
      ‖matMulE (B.a x) ξ - ξ‖ ≤ ε * ‖ξ‖ := by
    rw [hBA x (ball_subset_closedBall hx)]
    exact happ x hx ξ
  obtain ⟨v,hv,hcont,hbd,hdiv,hE,hF⟩ := HC B hposB (1/2) (by norm_num)
    (fun x hx => half_coercive_of_flux_close hsmall (hflux x hx)) j
  let e := EuclideanSpace.single j (1 : ℝ)
  have herr : (∫ x in Ω, ‖matMulE (B.a x) e - e‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ S * ε := by
    rw [← Real.sqrt_eq_rpow]
    have hi : Continuous (fun x : Euc d => matMulE (B.a x) e - e) := by
      apply Continuous.sub _ continuous_const
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      change Continuous (fun x => ∑ b, B.a x i b * e b)
      exact continuous_finsetSum _ (fun b _ => (B.smooth_a i b).continuous.mul continuous_const)
    have hc := (hi.norm.rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2))).continuousOn
      (s := closedBall (0 : Euc d) r)
    have hI : IntegrableOn (fun x => ‖matMulE (B.a x) e - e‖ ^ (2 : ℝ)) Ω volume :=
      (hc.integrableOn_compact (isCompact_closedBall (0 : Euc d) r)).mono_set ball_subset_closedBall
    have hInt : (∫ x in Ω, ‖matMulE (B.a x) e - e‖ ^ (2 : ℝ)) ≤ volume.real Ω * ε ^ 2 := by
      calc
        _ ≤ ∫ _ in Ω, ε ^ 2 := by
          apply setIntegral_mono_on hI (integrableOn_const (measure_ball_lt_top.ne))
            isOpen_ball.measurableSet
          intro x hx
          rw [Real.rpow_two]
          have h := hflux x hx e
          have he : ‖e‖ = 1 := by simp [e]
          rw [he, mul_one] at h
          exact sq_le_sq' (by linarith [norm_nonneg (matMulE (B.a x) e - e)]) h
        _ = _ := by simp [Ω, Measure.real, smul_eq_mul]
    exact (Real.sqrt_le_sqrt hInt).trans_eq (by rw [Real.sqrt_mul (measureReal_nonneg),
      Real.sqrt_sq hε])
  have hbound : (1 / 2 : ℝ)⁻¹ * (∫ x in Ω, ‖matMulE (B.a x) e - e‖ ^ (2 : ℝ))
        ^ (1 / (2 : ℝ)) ≤ 2 * S * ε := by
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left herr (by norm_num)
  refine ⟨v,hv,hcont,hbd,abs_le_of_coordinate_dirichlet_boundary B hr j hv hcont hbd hdiv,
    fun x hx => ?_, ?_, ?_⟩
  · have heq (i : Fin d) : (fun z => matMulE (A z) (smoothGradField v z) i) =ᶠ[𝓝 x]
        fun z => matMulE (B.a z) (smoothGradField v z) i := by
      filter_upwards [isOpen_ball.eventually_mem hx] with z hz
      rw [hBA z (ball_subset_closedBall hz)]
    calc
      _ = ∑ i, fderiv ℝ (fun z => matMulE (B.a z) (smoothGradField v z) i) x
          (EuclideanSpace.single i 1) := by
        apply Finset.sum_congr rfl
        intro i _; rw [(heq i).fderiv_eq]
      _ = 0 := hdiv x hx
  · apply hE.trans (hbound.trans _)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right C 1) (mul_nonneg hS hε)]
  · apply hF.trans ((mul_le_mul_of_nonneg_left hbound hC).trans _)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 1) (mul_nonneg hS hε)]

end DeGiorgi
