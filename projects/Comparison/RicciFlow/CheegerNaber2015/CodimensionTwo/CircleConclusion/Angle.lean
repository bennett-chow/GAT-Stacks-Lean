import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Round
import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.ShortLink

/-! Euclidean split circle cones have angle exactly 2π, for every positive circumference. -/
noncomputable section
open Set Metric WithLp
open scoped Real
namespace Metric.SplitCone
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem antipode_unique {n : ℕ} {x y : Euc n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hd : dist x y = 2) : y = -x := by
  have hs := norm_sub_sq_real x y
  rw [← dist_eq_norm, hd, hx, hy] at hs
  have ht := norm_add_sq_real x y
  rw [hx, hy] at ht
  have hzero : ‖x + y‖ = 0 := by nlinarith [norm_nonneg (x + y)]
  have he := norm_eq_zero.mp hzero
  exact eq_neg_of_add_eq_zero_right he

private theorem transverse_dist_two {k : ℕ} {Z : Type*} [MetricSpace Z] {a b : Z}
    (hab : Real.pi ≤ dist a b) :
    dist (transverseRay (k := k) ⟨1, by norm_num⟩ a) (transverseRay ⟨1, by norm_num⟩ b) = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [prod_dist_sq_eq_of_L2]
  simp only [transverseRay, toLp_fst, toLp_snd, dist_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, EuclideanCone.dist_ray_ray]
  rw [coneDistance_sq (x := (1, a)) (y := (1, b)) zero_le_one zero_le_one]
  norm_num [min_eq_left hab]

/-- Short periods lack an antipode in a transverse direction. Long periods give
two different antipodes to the same direction, whereas a Euclidean sphere has exactly one. -/
theorem period_eq_two_pi_of_euclidean_isometry {k n : ℕ} {β : ℝ} [Fact (0 < β)]
    (J : SplitCone k (AddCircle β) ≃ᵢ Euc n) : β = 2 * Real.pi := by
  let e := J.trans (IsometryEquiv.addRight (-(J vertex)))
  have h0 : e vertex = 0 := by simp [e]
  let ray (a : AddCircle β) : SplitCone k (AddCircle β) := transverseRay ⟨1, by norm_num⟩ a
  have hunit (a : AddCircle β) : ‖e (ray a)‖ = 1 := by
    rw [← dist_zero_right, ← h0, e.dist_eq]
    exact dist_transverseRay_vertex ..
  rcases lt_trichotomy β (2 * Real.pi) with hβ | hβ | hβ
  · have hp : 0 < β := Fact.out
    obtain ⟨ε, hε, _, hgap⟩ := exists_transverse_antipode_gap (k := k) (a := (0 : AddCircle β))
      (θ := β / 2) (by linarith) (fun b => by
        rw [dist_zero_left]
        simpa [abs_of_pos hp] using AddCircle.norm_le_half_period β hp.ne' (x := b))
    let z := e.symm (-e (ray 0))
    have hz : dist vertex z = 1 := by
      rw [← e.dist_eq, h0, show e z = -e (ray 0) from e.apply_symm_apply _, dist_zero_left,
        norm_neg, hunit]
    have hdist : dist (ray 0) z = 2 := by
      rw [← e.dist_eq, show e z = -e (ray 0) from e.apply_symm_apply _, dist_eq_norm,
        sub_neg_eq_add, ← two_smul ℝ, norm_smul, hunit]
      norm_num
    have hh := hgap ⟨1, by norm_num⟩ z (by rw [hz]; dsimp; linarith)
    change dist (ray 0) z ≤ (2 - ε) * 1 at hh
    linarith
  · exact hβ
  · have hp : 0 < β := Fact.out
    let a : AddCircle β := (Real.pi : ℝ)
    have hnorm : ‖a‖ = Real.pi := by
      calc
        _ = |Real.pi| := (AddCircle.norm_coe_eq_abs_iff β hp.ne').mpr (by
          rw [abs_of_pos Real.pi_pos, abs_of_pos hp]; linarith)
        _ = _ := abs_of_pos Real.pi_pos
    have hab : a ≠ -a := by
      intro he
      have hh : ((2 * Real.pi : ℝ) : AddCircle β) = 0 := by
        rw [two_mul, AddCircle.coe_add]
        change a + a = 0
        exact (eq_neg_iff_add_eq_zero.mp he)
      have hn := (AddCircle.coe_eq_zero_iff_of_mem_Ico
        (show 2 * Real.pi ∈ Ico 0 β from ⟨Real.two_pi_pos.le, hβ⟩)).mp hh
      exact Real.two_pi_pos.ne' hn
    have ht (b : AddCircle β) (h : ‖b‖ = Real.pi) : e (ray b) = -e (ray 0) := by
      apply antipode_unique (hunit 0) (hunit b)
      rw [e.dist_eq]
      exact transverse_dist_two (by rw [dist_zero_left, h])
    have he := e.injective ((ht a hnorm).trans (ht (-a) (by rw [norm_neg, hnorm])).symm)
    have hlink := congrArg (fun p : SplitCone k (AddCircle β) => p.snd) he
    change EuclideanCone.ray ⟨1, by norm_num⟩ a = EuclideanCone.ray ⟨1, by norm_num⟩ (-a) at hlink
    exact (hab (EuclideanCone.ray.inj hlink).2).elim

end Metric.SplitCone
