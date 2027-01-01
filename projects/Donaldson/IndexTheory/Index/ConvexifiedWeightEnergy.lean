import IndexTheory.Index.MultiplicationTransport
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.ConvexifiedWeightEnergy
open ExponentialPrincipal WeightedDivergence MultiplicationTransport
open scoped ContDiff Topology BigOperators
variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Negative exponential for the established positive-conjugation convention.
The physical weight on an original test is exp(-tau * negativeExponential). -/
def negativeExponential (f : E → ℝ) (lam : ℝ) (x : E) : ℝ := -Real.exp (lam * f x)

theorem derivative_negativeExponential {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (lam : ℝ) (v : E) :
    fderiv ℝ (negativeExponential f lam) x v =
      (-lam * Real.exp (lam * f x)) * fderiv ℝ f x v := by
  change fderiv ℝ (fun y => -Real.exp (lam * f y)) x v = _
  rw [fderiv_fun_neg]
  simp only [neg_apply,first_exp hf]
  ring

theorem field_negativeExponential (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (lam : ℝ) (i : ι) :
    weightField G e (negativeExponential f lam) i x =
      (-lam * Real.exp (lam * f x)) * weightField G e f i x := by
  simp only [weightField,derivative_negativeExponential hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem energy_negativeExponential (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (lam : ℝ) :
    energy G e (negativeExponential f lam) x =
      lam^2 * Real.exp (lam * f x)^2 * energy G e f x := by
  simp only [energy,derivative_negativeExponential hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem energy_differentiableAt (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (energy G e f) x := by
  have hd (i : ι) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (e i)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((hG i j).mul (hd i)).mul (hd j)

theorem derivative_energy_negativeExponential (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hf : ContDiffAt ℝ 2 f x) (lam : ℝ) (v : E) :
    fderiv ℝ (energy G e (negativeExponential f lam)) x v =
      lam^2 * Real.exp (lam * f x)^2 *
        (2 * lam * fderiv ℝ f x v * energy G e f x + fderiv ℝ (energy G e f) x v) := by
  have hd := hf.differentiableAt (by norm_num)
  have he := energy_differentiableAt G e hG hf
  have hlocal : energy G e (negativeExponential f lam) =ᶠ[𝓝 x]
      fun y => lam^2 * Real.exp (lam * f y)^2 * energy G e f y := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact energy_negativeExponential G e (hy.differentiableAt (by norm_num)) lam
  rw [hlocal.fderiv_eq,fderiv_fun_mul (((hd.const_mul lam).exp.fun_pow 2).const_mul (lam^2)) he,
    fderiv_const_mul ((hd.const_mul lam).exp.fun_pow 2),fderiv_fun_pow 2 ((hd.const_mul lam).exp)]
  simp only [add_apply,smul_apply,smul_eq_mul,first_exp hd]
  ring

theorem field_pairing_self (G : E → ι → ι → ℝ) (e : ι → E)
    (f : E → ℝ) (x : E) :
    (∑ i, weightField G e f i x * fderiv ℝ f x (e i)) = energy G e f x := by
  simp only [weightField,energy,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The variable-Gram error is the actual directional derivative of its
original energy. No Gram derivative or weight sign is discarded. -/
theorem directional_energy_negativeExponential (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hf : ContDiffAt ℝ 2 f x) (lam : ℝ) :
    directional (weightField G e (negativeExponential f lam)) e
        (energy G e (negativeExponential f lam)) x =
      -lam^3 * Real.exp (lam * f x)^3 *
        (2 * lam * (energy G e f x)^2 + directional (weightField G e f) e (energy G e f) x) := by
  simp only [directional,field_negativeExponential G e (hf.differentiableAt (by norm_num)),
    derivative_energy_negativeExponential G e hG hf]
  have he := field_pairing_self G e f x
  calc
    _ = -lam^3 * Real.exp (lam * f x)^3 *
        (2 * lam * energy G e f x * (∑ i, weightField G e f i x * fderiv ℝ f x (e i)) +
          ∑ i, weightField G e f i x * fderiv ℝ (energy G e f) x (e i)) := by
      simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    _ = _ := by rw [he]; ring

/-- A concrete lower bound for the multiplication coefficient after
convexification. The original variable-Gram error remains explicitly bounded. -/
theorem leading_coefficient_lower_bound (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hf : ContDiffAt ℝ 2 f x) (lam m K : ℝ)
    (hlam : 0 ≤ lam) (hm : 0 ≤ m) (henergy : m ≤ energy G e f x)
    (herror : |directional (weightField G e f) e (energy G e f) x| ≤ K)
    (hlarge : K ≤ lam * m^2) :
    2 * lam^4 * Real.exp (lam * f x)^3 * m^2 ≤
      -2 * directional (weightField G e (negativeExponential f lam)) e
        (energy G e (negativeExponential f lam)) x := by
  have hs : m^2 ≤ (energy G e f x)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self hm henergy
  have hs' := mul_le_mul_of_nonneg_left hs hlam
  have he := (abs_le.mp herror).1
  have hb : lam * m^2 ≤ 2 * lam * (energy G e f x)^2 +
      directional (weightField G e f) e (energy G e f) x := by nlinarith
  have hp : 0 ≤ 2 * lam^3 * Real.exp (lam * f x)^3 := by positivity
  have hh := mul_le_mul_of_nonneg_left hb hp
  rw [directional_energy_negativeExponential G e hG hf]
  nlinarith only [hh]

/-- The finite parameter threshold is constructed from the actual pointwise
energy and error. It is independent of tau and of every vector-valued test. -/
theorem exists_leading_threshold (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hf : ContDiffAt ℝ 2 f x) (henergy : 0 < energy G e f x) :
    ∃ L : ℝ, 0 < L ∧ ∀ lam : ℝ, L ≤ lam →
      2 * lam^4 * Real.exp (lam * f x)^3 * (energy G e f x)^2 ≤
        -2 * directional (weightField G e (negativeExponential f lam)) e
          (energy G e (negativeExponential f lam)) x := by
  let K := |directional (weightField G e f) e (energy G e f) x|
  let L := max 1 (K / (energy G e f x)^2)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro lam hlam
  have hs : 0 < (energy G e f x)^2 := sq_pos_of_pos henergy
  have hlarge : K ≤ lam * (energy G e f x)^2 :=
    (div_le_iff₀ hs).mp ((le_max_right _ _).trans hlam)
  exact leading_coefficient_lower_bound G e hG hf lam (energy G e f x) K
    (hL.le.trans hlam) henergy.le le_rfl le_rfl hlarge

/-- Smoothness is used only for the fixed geometric coefficient and weight;
no smoothness bootstrap for the rough kernel is introduced. -/
theorem energy_smoothAt (G : E → ι → ι → ℝ) (e : ι → E)
    {f : E → ℝ} {x : E}
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (energy G e f) x := by
  have hd (i : ι) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (e i)) x :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((hG i j).mul (hd i)).mul (hd j)

/-- One compact-set threshold precedes every parameter, point and test.
Its error bound is constructed by compactness from the actual coefficients. -/
theorem exists_uniform_leading_threshold {Ω S : Set E} (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (m : ℝ) (hm : 0 < m)
    (henergy : ∀ x ∈ S, m ≤ energy G e f x) :
    ∃ L : ℝ, 0 < L ∧ ∀ lam : ℝ, L ≤ lam → ∀ x ∈ S,
      2 * lam^4 * Real.exp (lam * f x)^3 * m^2 ≤
        -2 * directional (weightField G e (negativeExponential f lam)) e
          (energy G e (negativeExponential f lam)) x := by
  have hc : ContinuousOn (directional (weightField G e f) e (energy G e f)) S := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.mul
    · exact WeightedDivergenceEnergy.weightField_smooth G e hG f hf x (hSΩ hx) i
    · exact ((energy_smoothAt G e (hG x (hSΩ hx)) hf.contDiffAt).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiffAt_const
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn hc
  let L := max 1 (K / m^2)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro lam hlam x hx
  have hlarge : K ≤ lam * m^2 := (div_le_iff₀ (sq_pos_of_pos hm)).mp
    ((le_max_right _ _).trans hlam)
  exact leading_coefficient_lower_bound G e
    (fun i j => (hG x (hSΩ hx) i j).differentiableAt (by simp))
    (hf.contDiffAt.of_le (by simp)) lam m K (hL.le.trans hlam) hm.le (henergy x hx)
    (by simpa only [Real.norm_eq_abs] using hK x hx) hlarge

end IndexTheory.Index.ConvexifiedWeightEnergy
#lint- only unusedArguments simpNF synTaut
