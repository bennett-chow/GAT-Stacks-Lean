import IndexTheory.Index.FourthMatrixProduct
import IndexTheory.Index.EuclideanH4Upper
noncomputable section
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.EuclideanH5Upper
open MeasureTheory FirstOrderGraphMollification FourthMatrixProduct
open scoped ContDiff ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem dir_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : E → Z} (hu : ContDiff ℝ ∞ u) (v : E) : ContDiff ℝ ∞ (directional v u) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem dir_sum {J : Type*} [Fintype J] (u : J → E → W)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (v : E) :
    directional v (fun x => ∑ j, u j x) = fun x => ∑ j, directional v (u j) x := by
  funext x
  rw [directional, fderiv_fun_sum (u := Finset.univ)
    (fun j _ => (hu j).differentiable (by simp) x)]
  simp only [sum_apply]

private theorem fourth_sum {J : Type*} [Fintype J] (u : J → E → W)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (v w t r : E) :
    directional r (directional t (directional w (directional v (fun x => ∑ j, u j x)))) =
      fun x => ∑ j, directional r (directional t (directional w (directional v (u j)))) x := by
  rw [dir_sum u hu v, dir_sum _ (fun j => dir_smooth (hu j) v) w,
    dir_sum _ (fun j => dir_smooth (dir_smooth (hu j) v) w) t,
    dir_sum _ (fun j => dir_smooth (dir_smooth (dir_smooth (hu j) v) w) t) r]

/-- The actual value and first directional inputs of a first-order operator. -/
def inputFamily (dirs : Fin d → E) (u : E → V) : Option (Fin d) → E → V :=
  fun j => j.elim u (fun k => directional (dirs k) u)

private theorem input_smooth (dirs : Fin d → E) {u : E → V} (hu : ContDiff ℝ ∞ u)
    (j : Option (Fin d)) : ContDiff ℝ ∞ (inputFamily dirs u j) := by
  cases j with
  | none => exact hu
  | some j => exact dir_smooth hu (dirs j)
private theorem input_compact (dirs : Fin d → E) {u : E → V} (hu : HasCompactSupport u)
    (j : Option (Fin d)) : HasCompactSupport (inputFamily dirs u j) := by
  cases j with
  | none => exact hu
  | some j => exact hu.fderiv_apply ℝ (dirs j)

/-- One coefficient constant bounds a genuine fourth output derivative from the
sixteen ordered input jets of the value and each first directional derivative.
Thus the highest input order is five. All coefficients are genuinely smooth and
compact; every output L2 class and coefficient bound is constructed internally. -/
theorem exists_firstOrder_fourth_output_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (dirs : Fin d → E) (v w t r : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → V) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
      (R : ℝ),
      (∀ j n, ‖(orderedJets_memLp (μ := volume) (input_smooth dirs hu j)
        (input_compact dirs hc j) v w t r n).toLp _‖ ≤ R) →
      ∃ hp : MemLp (directional r (directional t (directional w
        (directional v (firstOrder a b dirs u))))) 2 volume,
        ‖hp.toLp _‖ ≤ K * R := by
  classical
  let B : Option (Fin d) → E → V →L[ℝ] W := fun j => j.elim b a
  have hB j : ContDiff ℝ ∞ (B j) := by cases j <;> simp only [B, Option.elim]; exact hb; exact ha _
  have hBc j : HasCompactSupport (B j) := by cases j <;> simp only [B, Option.elim]; exact hbc; exact hac _
  have hfinite := exists_uniform_finite_fourth_product_bound (μ := volume) B hB hBc
    (fun _ => v) (fun _ => w) (fun _ => t) (fun _ => r)
  obtain ⟨C,hC,hCb⟩ := hfinite
  let N : ℝ := Fintype.card (Option (Fin d)) * 16
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  refine ⟨C*N,mul_nonneg hC hN,?_⟩
  intro u hu hc R hRj
  let U := inputFamily dirs u
  have hU j := input_smooth dirs hu j
  have hUc j := input_compact dirs hc j
  have hj j n := orderedJets_memLp (μ := volume) (hU j) (hUc j) v w t r n
  have hpj j := fourth_product_memLp (μ := volume) (hB j) (hBc j) (hU j) v w t r
  have he : firstOrder a b dirs u = fun x => ∑ j, B j x (U j x) := by
    funext x
    simp only [firstOrder, Fintype.sum_option, B, Option.elim, U, inputFamily, directional]
    exact add_comm _ _
  have hdiff := fourth_sum (fun j x => B j x (U j x)) (fun j => (hB j).clm_apply (hU j)) v w t r
  have hp : MemLp (directional r (directional t (directional w
      (directional v (firstOrder a b dirs u))))) 2 volume := by
    rw [he, hdiff]
    exact memLp_finsetSum Finset.univ (fun j _ => hpj j)
  have hn := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum (B := 1)
    zero_le_one hp (show MemLp (0 : E → W) 2 volume from MemLp.zero) hpj (fun x => by
      rw [he, hdiff]
      simpa only [one_mul, Pi.zero_apply, MemLp.toLp_zero, norm_zero, zero_add, U] using
        (norm_sum_le Finset.univ (fun j => directional r (directional t (directional w
          (directional v (fun y => B j y (U j y))))) x)))
  have hsum : (∑ j, ∑ n : Fin 16, ‖(hj j n).toLp _‖) ≤ N*R := by
    calc
      _ ≤ ∑ _j : Option (Fin d), ∑ _n : Fin 16, R :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun n _ => hRj j n
      _ = _ := by simp [N, mul_assoc]
  refine ⟨hp, ?_⟩
  have hbound := (hCb U hU hj).trans (mul_le_mul_of_nonneg_left hsum hC)
  have hn' : ‖hp.toLp _‖ ≤ ∑ j, ‖(hpj j).toLp _‖ := by
    simpa only [one_mul, MemLp.toLp_zero, norm_zero, zero_add] using hn
  exact hn'.trans (hbound.trans_eq (mul_assoc C N R).symm)
end IndexTheory.Index.EuclideanH5Upper
