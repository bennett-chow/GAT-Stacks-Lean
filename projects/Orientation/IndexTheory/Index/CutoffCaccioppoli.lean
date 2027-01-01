import IndexTheory.Index.ScalarSystemEnergy
import IndexTheory.Index.SpinorH1ChartL4Four
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.CutoffCaccioppoli
open Set Filter MeasureTheory ScalarPrincipalCutoff DivergencePrincipal ScalarSystemEnergy
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A compact cutoff constructs the global C2 extension from local C2 input. -/
theorem cutoff_contDiff {Ω : Set E} (hΩ : IsOpen Ω) {χ : E → ℝ} {w : E → F}
    (hχ : ContDiff ℝ 2 χ) (hw : ContDiffOn ℝ 2 w Ω)
    (hs : tsupport χ ⊆ Ω) : ContDiff ℝ 2 (fun x => χ x • w x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hw x (hs hx)).contDiffAt (hΩ.mem_nhds (hs hx)))
  · have he : (fun y => χ y • w y) =ᶠ[𝓝 x] fun _ => (0:F) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hx] with y hy
      simp only [hy,Pi.zero_apply,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- No reciprocal cutoff occurs: χDw is controlled by D(χw) and Dχ·w. -/
theorem weighted_derivative_bound {χ : E → ℝ} {w : E → F} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hw : DifferentiableAt ℝ w x) :
    ‖χ x‖ * ‖fderiv ℝ w x‖ ≤
      ‖fderiv ℝ (fun y => χ y • w y) x‖ + ‖fderiv ℝ χ x‖ * ‖w x‖ := by
  have he : χ x • fderiv ℝ w x = fderiv ℝ (fun y => χ y • w y) x -
      (fderiv ℝ χ x).smulRight (w x) := by
    rw [fderiv_fun_smul hχ hw,add_sub_cancel_right]
  calc
    ‖χ x‖ * ‖fderiv ℝ w x‖ = ‖χ x • fderiv ℝ w x‖ := (norm_smul _ _).symm
    _ ≤ ‖fderiv ℝ (fun y => χ y • w y) x‖ + ‖(fderiv ℝ χ x).smulRight (w x)‖ := by
      rw [he]; exact norm_sub_le _ _
    _ = _ := by rw [ContinuousLinearMap.norm_smulRight_apply]

def derivativeEnvelope (G : E → ι → ι → ℝ) (e : ι → E) (x : E) : ℝ :=
  ∑ i, ∑ j, ‖fderiv ℝ (fun y => G y i j) x (e i)‖ * ‖e j‖

theorem correction_norm_le (G : E → ι → ι → ℝ) (e : ι → E) (u : E → F) (x : E) :
    ‖correction G e u x‖ ≤ derivativeEnvelope G e x * ‖fderiv ℝ u x‖ := by
  unfold correction derivativeEnvelope
  simp only [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm (e j)) (norm_nonneg _)).trans_eq (by ring)

def energyEnvelope (G : E → ι → ι → ℝ) (e : ι → E) (χ : E → ℝ) (K : ℝ) (x : E) : ℝ :=
  (‖χ x‖ * K + envelope G e χ x) + ‖χ x‖ * derivativeEnvelope G e x +
    (‖χ x‖ * K + envelope G e χ x) * (‖fderiv ℝ χ x‖ + ‖χ x‖)

private theorem envelope_nonneg (G : E → ι → ι → ℝ) (e : ι → E) (χ : E → ℝ) (x : E) :
    0 ≤ envelope G e χ x := by unfold envelope; positivity

theorem energyEnvelope_nonneg (G : E → ι → ι → ℝ) (e : ι → E) (χ : E → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (x : E) : 0 ≤ energyEnvelope G e χ K x := by
  have he := envelope_nonneg G e χ x
  unfold energyEnvelope derivativeEnvelope
  positivity

end IndexTheory.Index.CutoffCaccioppoli
namespace IndexTheory.Index.CutoffCaccioppoli
open Set Filter MeasureTheory ScalarPrincipalCutoff DivergencePrincipal ScalarSystemEnergy
open scoped ContDiff Topology BigOperators InnerProductSpace
section Inner
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
/-- The actual scalar-principal inequality produces a cutoff energy bound.
Every coefficient/cutoff derivative remains in the explicit envelope. -/
theorem pointwise_cutoff_energy {χ : E → ℝ} {w : E → F} {x : E}
    (G : E → ι → ι → ℝ) (e : ι → E) {K : ℝ} (hK : 0 ≤ K)
    (hGs : ∀ i j, G x i j = G x j i) (hχ : ContDiffAt ℝ 2 χ x)
    (hw : ContDiffAt ℝ 2 w x)
    (hL : ‖principal G e w x‖ ≤ K * (‖fderiv ℝ w x‖ + ‖w x‖)) :
    let u := fun y => χ y • w y;
    -⟪u x,principal G e u x⟫_ℝ - ⟪u x,correction G e u x⟫_ℝ ≤
      energyEnvelope G e χ K x * (‖w x‖ * ‖fderiv ℝ u x‖ + ‖w x‖ ^ 2) := by
  dsimp only
  let u := fun y => χ y • w y
  let A := ‖χ x‖ * K + envelope G e χ x
  let B := ‖fderiv ℝ χ x‖ + ‖χ x‖
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (norm_nonneg _) hK) (envelope_nonneg G e χ x)
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hD : 0 ≤ derivativeEnvelope G e x := by unfold derivativeEnvelope; positivity
  have hp : ‖principal G e u x‖ ≤ A * (‖fderiv ℝ w x‖ + ‖w x‖) := by
    rw [show u = (fun y => χ y • w y) from rfl,principal_cutoff G e hGs hχ hw]
    have hfirst : ‖χ x • principal G e w x‖ ≤ ‖χ x‖ * (K * (‖fderiv ℝ w x‖ + ‖w x‖)) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hL (norm_nonneg (χ x))
    have h := (norm_add_le (χ x • principal G e w x) (error G e χ w x)).trans
      (add_le_add hfirst (norm_error_le_envelope G e χ w x))
    exact h.trans_eq (by dsimp [A]; ring)
  have hd := weighted_derivative_bound (hχ.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))
  have hp' : ‖u x‖ * ‖principal G e u x‖ ≤ A * ‖w x‖ * (‖fderiv ℝ u x‖ + B * ‖w x‖) := by
    have h1 := mul_le_mul_of_nonneg_left hp (norm_nonneg (u x))
    have h2 := mul_le_mul_of_nonneg_left hd (mul_nonneg hA (norm_nonneg (w x)))
    dsimp [u] at h1 ⊢
    rw [norm_smul] at h1 ⊢
    change _ ≤ A * ‖w x‖ * (‖fderiv ℝ (fun y => χ y • w y) x‖ +
      (‖fderiv ℝ χ x‖ + ‖χ x‖) * ‖w x‖)
    nlinarith
  have hc' : ‖u x‖ * ‖correction G e u x‖ ≤
      ‖χ x‖ * derivativeEnvelope G e x * (‖w x‖ * ‖fderiv ℝ u x‖) := by
    have hh := mul_le_mul_of_nonneg_left (correction_norm_le G e u x) (norm_nonneg (u x))
    dsimp [u] at hh ⊢
    rw [norm_smul] at hh ⊢
    simp only [Real.norm_eq_abs] at hh ⊢
    exact hh.trans_eq (by ring)
  have hinner1 : -⟪u x,principal G e u x⟫_ℝ ≤ ‖u x‖ * ‖principal G e u x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hinner2 : -⟪u x,correction G e u x⟫_ℝ ≤ ‖u x‖ * ‖correction G e u x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  change -⟪u x,principal G e u x⟫_ℝ - ⟪u x,correction G e u x⟫_ℝ ≤ _
  have hpos1 := mul_nonneg (add_nonneg hA (mul_nonneg (norm_nonneg (χ x)) hD)) (sq_nonneg ‖w x‖)
  have hpos2 := mul_nonneg (mul_nonneg hA hB) (mul_nonneg (norm_nonneg (w x)) (norm_nonneg (fderiv ℝ u x)))
  change _ ≤ (A + ‖χ x‖ * derivativeEnvelope G e x + A * B) * _
  nlinarith
end Inner

section Euclidean
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "e" => (fun i : Fin d => EuclideanSpace.single i (1:ℝ))

omit [FiniteDimensional ℝ F] in
private theorem young_coordinate_sum (ell A t : ℝ) (hell : 0 < ell) (a : Fin d → ℝ) :
    A * t * (∑ i, a i) + A * t ^ 2 ≤ (ell / 2) * (∑ i, a i ^ 2) +
      (A + (d:ℝ) * A ^ 2 / (2 * ell)) * t ^ 2 := by
  have hy (x : ℝ) : A * t * x ≤ (ell / 2) * x ^ 2 + (A ^ 2 / (2 * ell)) * t ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := x) (b := A * t) hell
    calc
      A * t * x = (2 * x * (A * t)) / 2 := by ring
      _ ≤ (ell * x ^ 2 + ell⁻¹ * (A * t) ^ 2) / 2 :=
        div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by field_simp [ne_of_gt hell]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy (a i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  convert (add_le_add_right hs (A * t ^ 2)) using 1 <;> ring

private theorem energyEnvelope_continuousOn {Ω : Set D} (hΩ : IsOpen Ω)
    (G : D → Fin d → Fin d → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (χ : D → ℝ) (hχ : ContDiff ℝ 2 χ) (K : ℝ) :
    ContinuousOn (energyEnvelope G e χ K) Ω := by
  have hc := hχ.continuous.continuousOn (s := Ω)
  have hg (i j : Fin d) := (hG i j).continuousOn
  have hdg (i j : Fin d) := (hG i j).continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hdc := hχ.continuous_fderiv (by norm_num)
  have hdd (i j : Fin d) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (e j)) x (e i)) := by
    have hh : ContDiff ℝ 1 (fun x => fderiv ℝ χ x (e j)) :=
      (hχ.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    exact (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  unfold energyEnvelope derivativeEnvelope envelope ScalarPrincipalCutoff.principal
  fun_prop

/-- A genuine compact-cutoff Caccioppoli estimate, from the scalar-principal
inequality and local finite regularity. The constant precedes every input w. -/
theorem exists_cutoff_caccioppoli {Ω : Set D} (hΩ : IsOpen Ω)
    (G : D → Fin d → Fin d → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ Ω, ∀ i j, G x i j = G x j i)
    (χ : D → ℝ) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω) (ell : ℝ) (hell : 0 < ell)
    (hEll : ∀ x ∈ Ω, ∀ ξ : D,
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G x i j * ξ i * ξ j)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (w : D → F), ContDiffOn ℝ 2 w Ω →
      (∀ x ∈ Ω, ‖principal G e w x‖ ≤ K * (‖fderiv ℝ w x‖ + ‖w x‖)) →
      ContDiff ℝ 2 (fun x => χ x • w x) ∧
      HasCompactSupport (fun x => χ x • w x) ∧
      Integrable (fun x => ∑ i : Fin d, ‖fderiv ℝ (fun y => χ y • w y) x (e i)‖ ^ 2) volume ∧
      IntegrableOn (fun x => ‖w x‖ ^ 2) (tsupport χ) volume ∧
      (∫ x, ∑ i : Fin d, ‖fderiv ℝ (fun y => χ y • w y) x (e i)‖ ^ 2) ≤
        C * ∫ x in tsupport χ, ‖w x‖ ^ 2 := by
  have hEnv := energyEnvelope_continuousOn hΩ G hG χ hχ K
  obtain ⟨C0,hC0⟩ := hχc.bddAbove_image (hEnv.mono hχΩ)
  let A := max C0 0
  have hA : 0 ≤ A := le_max_right _ _
  have hAE (x : D) (hx : x ∈ tsupport χ) : energyEnvelope G e χ K x ≤ A :=
    (hC0 (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  let B := A + (d:ℝ) * A ^ 2 / (2 * ell)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 * B / ell,by positivity,?_⟩
  intro w hw hL
  let u := fun x => χ x • w x
  have hu : ContDiff ℝ 2 u := cutoff_contDiff hΩ hχ hw hχΩ
  have huc : HasCompactSupport u := hχc.smul_right
  have huΩ : tsupport u ⊆ Ω := (tsupport_smul_subset_left χ w).trans hχΩ
  have hi := integral_gram_coercivity hΩ G hG e u hu huc huΩ ell (fun x hx => hEll x (huΩ hx))
  have he := compact_support_energy hΩ G hG e u hu huc huΩ ell (fun x hx => hEll x (huΩ hx))
  have hwint : IntegrableOn (fun x => ‖w x‖ ^ 2) (tsupport χ) volume :=
    ((hw.continuousOn.mono hχΩ).norm.pow 2).integrableOn_compact hχc
  have hind := hwint.integrable_indicator hχc.measurableSet
  have hR := he.2.1.neg.sub he.2.2.1
  have hpoint (x : D) :
      -⟪u x,principal G e u x⟫_ℝ - (∑ i, ∑ j,
        fderiv ℝ (fun y => G y i j) x (e i) * ⟪u x,fderiv ℝ u x (e j)⟫_ℝ) ≤
      (ell / 2) * (∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) +
        B * (tsupport χ).indicator (fun y => ‖w y‖ ^ 2) x := by
    by_cases hx : x ∈ tsupport χ
    · have hp := pointwise_cutoff_energy G e hK (hGs x (hχΩ hx)) hχ.contDiffAt
        ((hw x (hχΩ hx)).contDiffAt (hΩ.mem_nhds (hχΩ hx))) (hL x (hχΩ hx))
      change -⟪u x,principal G e u x⟫_ℝ - ⟪u x,correction G e u x⟫_ℝ ≤ _ at hp
      simp only [correction,inner_sum,real_inner_smul_right] at hp
      have hp2 := hp.trans (mul_le_mul_of_nonneg_right (hAE x hx)
        (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)))
      have hop := EuclideanSobolevFour.norm_le_sum_coordinate (fderiv ℝ u x)
      have hp3 : A * (‖w x‖ * ‖fderiv ℝ u x‖ + ‖w x‖ ^ 2) ≤
          A * ‖w x‖ * (∑ i, ‖fderiv ℝ u x (e i)‖) + A * ‖w x‖ ^ 2 := by
        have hh := mul_le_mul_of_nonneg_left hop (mul_nonneg hA (norm_nonneg (w x)))
        nlinarith [hh]
      have hy := young_coordinate_sum ell A ‖w x‖ hell (fun i => ‖fderiv ℝ u x (e i)‖)
      rw [Set.indicator_of_mem hx]
      exact (hp2.trans hp3).trans hy
    · have hx0 : u x = 0 := by
        dsimp [u]
        rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
      simp only [hx0,inner_zero_left,mul_zero,Finset.sum_const_zero,neg_zero,sub_zero,
        Set.indicator_of_notMem hx,mul_zero,add_zero]
      positivity
  have hm := integral_mono hR ((hi.1.const_mul (ell/2)).add (hind.const_mul B)) hpoint
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply] at hm
  have hn : Integrable (fun x => -⟪u x,principal G e u x⟫_ℝ) volume := he.2.1.neg
  rw [integral_sub hn he.2.2.1,integral_neg,
    integral_add (hi.1.const_mul (ell/2)) (hind.const_mul B),
    integral_const_mul,integral_const_mul,integral_indicator hχc.measurableSet] at hm
  refine ⟨hu,huc,hi.1,hwint,?_⟩
  have hf : (ell / 2) * (∫ x, ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) ≤
      B * ∫ x in tsupport χ, ‖w x‖ ^ 2 := by linarith [he.2.2.2.2]
  rw [show (2 * B / ell) * (∫ x in tsupport χ, ‖w x‖ ^ 2) =
    (2 * (B * ∫ x in tsupport χ, ‖w x‖ ^ 2)) / ell by ring]
  apply (le_div_iff₀ hell).mpr
  nlinarith
end Euclidean
end IndexTheory.Index.CutoffCaccioppoli
#lint- only unusedArguments simpNF synTaut
