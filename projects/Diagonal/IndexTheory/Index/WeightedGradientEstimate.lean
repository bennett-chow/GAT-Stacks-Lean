import IndexTheory.Index.WeightedMultiplierEnergy
import IndexTheory.Index.ConvexifiedWeightEnergy
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.WeightedGradientEstimate
open Set Filter MeasureTheory WeightedMultiplierEnergy ConvexifiedWeightEnergy ExponentialPrincipal WeightedDivergence
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "D" => EuclideanSpace ℝ (Fin d)

def columnField (G : D → Fin d → Fin d → ℝ) (e : Fin d → D) (f : D → ℝ) (j : Fin d) (x : D) : ℝ :=
  ∑ i, G x i j * fderiv ℝ f x (e i)

theorem cross_eq_column (G : D → Fin d → Fin d → ℝ) (e : Fin d → D)
    (f : D → ℝ) (w : D → F) (x : D) :
    crossTerm G e f w x = ∑ j, columnField G e f j x * ⟪w x,fderiv ℝ w x (e j)⟫_ℝ := by
  simp only [crossTerm,columnField,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem young_inner (ell lam q : ℝ) (hell : 0 < ell) (u v : F) :
    (-lam * q) * ⟪u,v⟫_ℝ ≤ (ell / 2) * ‖v‖^2 +
      (lam^2 * q^2 / (2 * ell)) * ‖u‖^2 := by
  have hy := two_mul_le_add_mul_sq (a := ‖v‖) (b := ‖(-lam * q) • u‖) hell
  have hn : ‖(-lam * q) • u‖^2 = lam^2 * q^2 * ‖u‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  calc
    (-lam * q) * ⟪u,v⟫_ℝ = ⟪(-lam * q) • u,v⟫_ℝ := (real_inner_smul_left _ _ _).symm
    _ ≤ ‖(-lam * q) • u‖ * ‖v‖ := real_inner_le_norm _ _
    _ = (2 * ‖v‖ * ‖(-lam * q) • u‖) / 2 := by ring
    _ ≤ (ell * ‖v‖^2 + ell⁻¹ * ‖(-lam * q) • u‖^2) / 2 :=
      div_le_div_of_nonneg_right hy (by norm_num)
    _ = _ := by rw [hn]; field_simp [ne_of_gt hell]

/-- One-sided Young control of the actual weighted cross term, without
symmetry identification of the column field with a different row field. -/
theorem cross_young (G : D → Fin d → Fin d → ℝ) (e : Fin d → D)
    (f : D → ℝ) (w : D → F) (x : D) (ell lam : ℝ) (hell : 0 < ell) :
    -lam * crossTerm G e f w x ≤ (ell/2) * (∑ j, ‖fderiv ℝ w x (e j)‖^2) +
      (lam^2 / (2*ell)) * (∑ j, (columnField G e f j x)^2) * ‖w x‖^2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    young_inner ell lam (columnField G e f j x) hell (w x) (fderiv ℝ w x (e j)))
  calc
    -lam * crossTerm G e f w x = ∑ j, (-lam * columnField G e f j x) * ⟪w x,fderiv ℝ w x (e j)⟫_ℝ := by
      rw [cross_eq_column]
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ ∑ j, ((ell/2)*‖fderiv ℝ w x (e j)‖^2 +
      (lam^2 * (columnField G e f j x)^2 / (2*ell))*‖w x‖^2) := hs
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

omit [InnerProductSpace ℝ F] in
private theorem mass_integrable (f : D → ℝ) (hf : Continuous f) (lam : ℝ) (n : ℕ)
    (w : D → F) (hw : Continuous w) (hwc : HasCompactSupport w) :
    Integrable (fun x => Real.exp (lam * f x)^n * ‖w x‖^2) volume := by
  have hc : Continuous (fun x => Real.exp (lam * f x)^n * ‖w x‖^2) := by fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply hwc.mono
  intro x hx he
  apply hx
  simp only [he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]


/-- Uniform weighted gradient control for the exact symmetric part. The
compact coefficient constants precede every lambda, tau, and test function. -/
theorem exists_weighted_gradient_bound [FiniteDimensional ℝ F]
    {Ω K : Set D} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : D → Fin d → Fin d → ℝ) (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (e : Fin d → D) (f : D → ℝ) (hf : ContDiff ℝ 2 f)
    (ell : ℝ) (hell : 0 < ell) (hEll : ∀ x ∈ K, ∀ ξ : D,
      ell * ‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j * ξ i * ξ j) :
    ∃ H ≥ 0, ∃ C ≥ 0, ∀ lam τ : ℝ, ∀ w : D → F,
      ContDiff ℝ 2 w → tsupport w ⊆ K →
      Integrable (fun x => Real.exp (lam*f x) * (∑ i, ‖fderiv ℝ w x (e i)‖^2)) volume ∧
      Integrable (fun x => Real.exp (lam*f x) * ⟪w x,
        symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ) volume ∧
      Integrable (fun x => Real.exp (lam*f x)^3 * ‖w x‖^2) volume ∧
      Integrable (fun x => Real.exp (lam*f x) * ‖w x‖^2) volume ∧
      (ell/2) * (∫ x, Real.exp (lam*f x) * (∑ i, ‖fderiv ℝ w x (e i)‖^2)) ≤
        |∫ x, Real.exp (lam*f x) * ⟪w x,symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ| +
        τ^2 * lam^2 * H * (∫ x, Real.exp (lam*f x)^3 * ‖w x‖^2) +
        C * lam^2 * (∫ x, Real.exp (lam*f x) * ‖w x‖^2) := by
  have hg (i j : Fin d) := (hG i j).continuousOn.mono hKΩ
  have hdf (i : Fin d) : Continuous (fun x => fderiv ℝ f x (e i)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hq : ContinuousOn (fun x => ∑ j, (columnField G e f j x)^2) K := by
    unfold columnField
    fun_prop
  have hh : ContinuousOn (energy G e f) K := by
    unfold energy
    fun_prop
  obtain ⟨Q0,hQ0⟩ := hK.bddAbove_image hq
  obtain ⟨H0,hH0⟩ := hK.bddAbove_image hh
  let Q := max Q0 0
  let H := max H0 0
  have hQ : 0 ≤ Q := le_max_right _ _
  have hH : 0 ≤ H := le_max_right _ _
  have hQbound (x : D) (hx : x ∈ K) : (∑ j, (columnField G e f j x)^2) ≤ Q :=
    (hQ0 (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hHbound (x : D) (hx : x ∈ K) : energy G e f x ≤ H :=
    (hH0 (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  refine ⟨H,hH,Q/(2*ell),by positivity,?_⟩
  intro lam τ w hw hws
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hws
  have hwΩ := hws.trans hKΩ
  have hi := exponential_identity hΩ G hG e f hf lam w hw hwc hwΩ
  have hc := exponential_coercivity hΩ G hG e f hf lam w hw hwc hwΩ ell
    (fun x hx => hEll x (hws hx))
  have hm1 : Integrable (fun x => Real.exp (lam*f x) * ‖w x‖^2) volume := by
    simpa only [pow_one] using mass_integrable f hf.continuous lam 1 w hw.continuous hwc
  have hm3 := mass_integrable f hf.continuous lam 3 w hw.continuous hwc
  have hp : Integrable (fun x => Real.exp (lam*f x)^3 * energy G e f x * ‖w x‖^2) volume := by
    have hcont : ContinuousOn (fun x => Real.exp (lam*f x)^3 * energy G e f x * ‖w x‖^2) K :=
      (((Real.continuous_exp.comp (continuous_const.mul hf.continuous)).pow 3).continuousOn.mul hh).mul
        (hw.continuous.norm.pow 2).continuousOn
    apply (hcont.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    intro x hx
    have hwx : w x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hws h))
    simp only [hwx,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
  have hSp (x : D) : Real.exp (lam*f x) *
      ⟪w x,symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ =
      Real.exp (lam*f x) * ⟪w x,DivergencePrincipal.divergence G e w x⟫_ℝ +
        τ^2 * lam^2 * (Real.exp (lam*f x)^3 * energy G e f x * ‖w x‖^2) := by
    rw [symmetricPart,energy_negativeExponential G e (hf.differentiable (by norm_num) x)]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have hSi : Integrable (fun x => Real.exp (lam*f x) *
      ⟪w x,symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ) volume := by
    rw [funext hSp]
    exact hi.2.1.add (hp.const_mul (τ^2 * lam^2))
  have hSint : (∫ x, Real.exp (lam*f x) *
      ⟪w x,symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ) =
      (∫ x, Real.exp (lam*f x) * ⟪w x,DivergencePrincipal.divergence G e w x⟫_ℝ) +
        τ^2 * lam^2 * (∫ x, Real.exp (lam*f x)^3 * energy G e f x * ‖w x‖^2) := by
    rw [funext hSp,integral_add hi.2.1 (hp.const_mul (τ^2 * lam^2)),integral_const_mul]
  have hpot : (∫ x, Real.exp (lam*f x)^3 * energy G e f x * ‖w x‖^2) ≤
      H * (∫ x, Real.exp (lam*f x)^3 * ‖w x‖^2) := by
    rw [← integral_const_mul]
    apply integral_mono hp (hm3.const_mul H)
    intro x
    by_cases hx : x ∈ K
    · have hb := mul_le_mul_of_nonneg_right (hHbound x hx)
        (mul_nonneg (by positivity : 0 ≤ Real.exp (lam*f x)^3) (sq_nonneg ‖w x‖))
      nlinarith only [hb]
    · have hwx : w x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hws h))
      simp only [hwx,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,le_refl]
  have hcross (x : D) : -(lam * Real.exp (lam*f x) * crossTerm G e f w x) ≤
      (ell/2) * (Real.exp (lam*f x) * (∑ i, ‖fderiv ℝ w x (e i)‖^2)) +
        (Q/(2*ell)) * lam^2 * (Real.exp (lam*f x) * ‖w x‖^2) := by
    by_cases hx : x ∈ K
    · have hy := mul_le_mul_of_nonneg_left (cross_young G e f w x ell lam hell)
        (Real.exp_pos (lam*f x)).le
      have hb := mul_le_mul_of_nonneg_right (hQbound x hx)
        (show 0 ≤ Real.exp (lam*f x) * (lam^2/(2*ell)) * ‖w x‖^2 by positivity)
      simp only [div_eq_mul_inv] at hy hb ⊢
      nlinarith only [hy,hb]
    · have hn : x ∉ tsupport w := fun h => hx (hws h)
      have hwx := image_eq_zero_of_notMem_tsupport hn
      simp only [crossTerm,hwx,fderiv_of_notMem_tsupport ℝ hn,zero_apply,inner_zero_left,
        norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,Finset.sum_const_zero,
        neg_zero,add_zero,le_refl]
  have hci := integral_mono hi.2.2.1.neg
    ((hc.1.const_mul (ell/2)).add (hm1.const_mul ((Q/(2*ell))*lam^2))) hcross
  simp only [Pi.neg_apply,Pi.add_apply] at hci
  rw [integral_neg,integral_add (hc.1.const_mul (ell/2)) (hm1.const_mul ((Q/(2*ell))*lam^2)),
    integral_const_mul,integral_const_mul] at hci
  have hpot' := mul_le_mul_of_nonneg_left hpot (mul_nonneg (sq_nonneg τ) (sq_nonneg lam))
  have habs := neg_le_abs (∫ x, Real.exp (lam*f x) *
    ⟪w x,symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ)
  refine ⟨hc.1,hSi,hm3,hm1,?_⟩
  nlinarith only [hc.2.2,hi.2.2.2,hSint,hci,hpot',habs]

end IndexTheory.Index.WeightedGradientEstimate
#lint- only unusedArguments simpNF synTaut
