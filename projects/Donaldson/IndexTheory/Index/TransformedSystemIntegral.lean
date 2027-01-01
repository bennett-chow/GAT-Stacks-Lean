import IndexTheory.Index.TransformedSystem
import IndexTheory.Index.WeightedDivergenceEnergy
import Mathlib.Algebra.Order.Chebyshev
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.TransformedSystemIntegral
open Set Filter MeasureTheory TransformedSystem SeparatedCutoffError DivergenceCutoffWeight DivergencePrincipal
open scoped ContDiff Topology BigOperators
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem scalar_square (z C D V R b W τ n D2 R2 : ℝ)
    (hz : 0 ≤ z) (hC : 0 ≤ C) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hR : 0 ≤ R) (hb : 0 ≤ b) (hE : 0 ≤ W) (hn : 0 ≤ n)
    (hD2 : 0 ≤ D2) (hR2 : 0 ≤ R2)
    (hDs : D^2 ≤ n*D2) (hRs : R^2 ≤ n*R2)
    (h : z ≤ C*(D+(1+|τ|)*V)+C*W*(R+b)) :
    z^2 ≤ 6*C^2*(n+1)*(D2+(1+τ^2)*V^2)+6*C^2*(n+1)*W^2*(R2+b^2) := by
  have hh : 0 ≤ C*(D+(1+|τ|)*V)+C*W*(R+b) := by positivity
  have hz2 : z^2 ≤ (C*D+C*(1+|τ|)*V+C*W*(R+b))^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hh hz)
    nlinarith only [hp]
  have h3 : (C*D+C*(1+|τ|)*V+C*W*(R+b))^2 ≤
      3*((C*D)^2+(C*(1+|τ|)*V)^2+(C*W*(R+b))^2) := by
    nlinarith only [sq_nonneg (C*D-C*(1+|τ|)*V),sq_nonneg (C*D-C*W*(R+b)),
      sq_nonneg (C*(1+|τ|)*V-C*W*(R+b))]
  have ht : (1+|τ|)^2 ≤ 2*(1+τ^2) := by nlinarith [sq_abs τ,sq_nonneg (|τ|-1)]
  have hr : (R+b)^2 ≤ 2*(n+1)*(R2+b^2) := by
    have hnb := mul_nonneg hn (sq_nonneg b)
    nlinarith only [hRs,sq_nonneg (R-b),hnb,hR2]
  have hdd := mul_le_mul_of_nonneg_left hDs (by positivity : 0 ≤ 3*C^2)
  have hvv := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*C^2*V^2)
  have hrr := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3*C^2*W^2)
  have hpadD : 0 ≤ 3*C^2*(n+2)*D2 := by positivity
  have hpadV : 0 ≤ 6*C^2*n*(1+τ^2)*V^2 := by positivity
  nlinarith only [hz2,h3,hdd,hvv,hrr,hpadD,hpadV]

/-- Squared pointwise form, with the exact full commutator plus separate
first-cutoff-value density and no loss of the tau squared mass term. -/
theorem exists_transformed_square_bound {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ K, ∀ i j, G x i j=G x j i)
    (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) (k : ℝ) (hk : 0 ≤ k) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ (χ : E → ℝ), ContDiff ℝ 2 χ → ∀ (τ : ℝ) (w : E → F),
      ContDiffOn ℝ 2 w Ω →
      (∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
        k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) → ∀ x ∈ K,
      ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ (transformed ψ χ τ w) x‖^2 ≤
        A*((∑ j, ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖^2)+
          (1+τ^2)*‖transformed ψ χ τ w x‖^2)+
        B*Real.exp (2*τ*ψ x)*density G e χ w x := by
  obtain ⟨C,hC,hbound⟩ := exists_transformed_norm_bound (F := F) hΩ hK hKΩ G e hG hGs ψ hψ k hk
  let A := 6*C^2*((Fintype.card ι : ℝ)+1)
  refine ⟨A,by dsimp [A]; positivity,A,by dsimp [A]; positivity,?_⟩
  intro χ hχ τ w hw hL x hx
  have hD := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j => ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖)
  have hR := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j => ‖derivativeValue e χ w j x‖)
  simp only [Finset.card_univ] at hD hR
  have hsq := scalar_square _ C _ _ _ _ (Real.exp (τ*ψ x)) τ (Fintype.card ι) _ _
    (norm_nonneg _) (zero_le_one.trans hC) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)
    (Real.exp_pos _).le (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hD hR (hbound χ hχ τ w hw hL x hx)
  have he : (Real.exp (τ*ψ x))^2 = Real.exp (2*τ*ψ x) := by
    rw [pow_two,← Real.exp_add]
    congr 1; ring
  rw [he] at hsq
  simpa only [A,density,add_comm] using hsq

/-- Only local C1 coefficients and local C2 input are needed for continuous
divergence output. -/
theorem divergence_continuousOn {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (w : E → F) (hw : ContDiffOn ℝ 2 w Ω) :
    ContinuousOn (divergence G e w) Ω := by
  unfold divergence
  apply continuousOn_finsetSum; intro i _
  apply continuousOn_finsetSum; intro j _
  have hd : ContDiffOn ℝ 1 (fun x => fderiv ℝ w x (e j)) Ω :=
    (hw.fderiv_of_isOpen hΩ (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiffOn_const
  exact (((hG i j).smul hd).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

omit [InnerProductSpace ℝ F] in
private theorem norm_sq_integrable {f : E → F} {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn f K) (hs : tsupport f ⊆ K) : Integrable (fun x => ‖f x‖^2) volume := by
  apply ((hc.norm.pow 2).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
  intro x hx
  have hz : f x=0 := ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hx (hs h))).eq_of_nhds
  change ‖f x‖^2=0
  simp only [hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]

/-- The actual integral lower-order estimate. All four integrabilities are
constructed from compact support and local regularity; A and B precede tau,
the scalar cutoff and every C2 solution of the original scalar system. -/
theorem exists_transformed_integral_bound {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ K, ∀ i j, G x i j=G x j i)
    (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) (k : ℝ) (hk : 0 ≤ k) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      ∀ (τ : ℝ) (w : E → F), ContDiffOn ℝ 2 w Ω →
      (∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
        k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) →
      Integrable (fun x => ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ (transformed ψ χ τ w) x‖^2) volume ∧
      Integrable (fun x => ∑ j, ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖^2) volume ∧
      Integrable (fun x => ‖transformed ψ χ τ w x‖^2) volume ∧
      Integrable (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) volume ∧
      (∫ x, ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ (transformed ψ χ τ w) x‖^2) ≤
        A*((∫ x, ∑ j, ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖^2)+
          (1+τ^2)*(∫ x, ‖transformed ψ χ τ w x‖^2))+
        B*(∫ x, Real.exp (2*τ*ψ x)*density G e χ w x) := by
  obtain ⟨A,hA,B,hB,hbound⟩ := exists_transformed_square_bound (F := F) hΩ hK hKΩ G e hG hGs ψ hψ k hk
  refine ⟨A,hA,B,hB,?_⟩
  intro χ hχ hχK τ w hw hL
  let v := transformed ψ χ τ w
  have hvΩ : ContDiffOn ℝ 1 v Ω :=
    ((contDiff_const.mul hψ).exp.contDiffOn).smul (hχ.contDiffOn.of_le (by simp) |>.smul (hw.of_le (by norm_num)))
  have hvK : tsupport v ⊆ K :=
    ((tsupport_smul_subset_right _ _).trans (tsupport_smul_subset_left _ _)).trans hχK
  have hQK : tsupport (WeightedDivergence.weighted G e (fun y => -ψ y) τ v) ⊆ K :=
    (WeightedDivergenceEnergy.weighted_support G e _ τ v).trans hvK
  have hcQ : ContinuousOn (WeightedDivergence.weighted G e (fun y => -ψ y) τ v) Ω := by
    have hc := (Real.continuous_exp.comp (hψ.continuous.const_mul τ)).continuousOn.smul
      (divergence_continuousOn hΩ G e hG (fun x => χ x • w x)
        ((hχ.contDiffOn.of_le (by simp)).smul hw))
    exact hc.congr (fun x _ => conjugated_transformed G e ψ χ τ w x)
  have hiQ := norm_sq_integrable hK (hcQ.mono hKΩ) hQK
  have hiV := norm_sq_integrable hK (hvΩ.continuousOn.mono hKΩ) hvK
  have hiD (j : ι) : Integrable (fun x => ‖fderiv ℝ v x (e j)‖^2) volume :=
    norm_sq_integrable hK
      (((hvΩ.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hKΩ)
      ((tsupport_fderiv_apply_subset ℝ (e j)).trans hvK)
  have hiDs : Integrable (fun x => ∑ j, ‖fderiv ℝ v x (e j)‖^2) volume :=
    integrable_finsetSum _ (fun j _ => hiD j)
  have hcR : ContinuousOn (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) K :=
    ((Real.continuous_exp.comp (continuous_const.mul hψ.continuous)).continuousOn).mul
      ((density_continuousOn hΩ G e hG χ hχ w (hw.of_le (by norm_num))).mono hKΩ)
  have hiR : Integrable (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) volume := by
    apply (hcR.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    intro x hx
    have hz : density G e χ w x=0 := not_ne_iff.mp (fun h => hx (hχK (density_support G e χ w h)))
    change Real.exp (2*τ*ψ x)*density G e χ w x=0
    rw [hz,mul_zero]
  refine ⟨hiQ,hiDs,hiV,hiR,?_⟩
  have hpoint : ∀ x, ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ v x‖^2 ≤
      A*((∑ j, ‖fderiv ℝ v x (e j)‖^2)+(1+τ^2)*‖v x‖^2)+
      B*(Real.exp (2*τ*ψ x)*density G e χ w x) := by
    intro x
    by_cases hx : x ∈ K
    · simpa only [mul_assoc] using hbound χ (hχ.of_le (by simp)) τ w hw hL x hx
    · have hz : WeightedDivergence.weighted G e (fun y => -ψ y) τ v x=0 :=
        ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hx (hQK h))).eq_of_nhds
      rw [hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact add_nonneg (mul_nonneg hA (by positivity))
        (mul_nonneg hB (mul_nonneg (Real.exp_pos _).le (density_nonneg G e χ w x)))
  have hint := integral_mono hiQ ((hiDs.add (hiV.const_mul (1+τ^2))).const_mul A |>.add (hiR.const_mul B)) hpoint
  change (∫ x, ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ v x‖^2) ≤
    ∫ x, A*((∑ j, ‖fderiv ℝ v x (e j)‖^2)+(1+τ^2)*‖v x‖^2)+
      B*(Real.exp (2*τ*ψ x)*density G e χ w x) at hint
  rw [integral_add
    (f := fun x => A*((∑ j, ‖fderiv ℝ v x (e j)‖^2)+(1+τ^2)*‖v x‖^2))
    (g := fun x => B*(Real.exp (2*τ*ψ x)*density G e χ w x))
    ((hiDs.add (hiV.const_mul (1+τ^2))).const_mul A) (hiR.const_mul B),
    integral_const_mul,integral_const_mul,
    integral_add (f := fun x => ∑ j, ‖fderiv ℝ v x (e j)‖^2)
      (g := fun x => (1+τ^2)*‖v x‖^2) hiDs (hiV.const_mul (1+τ^2)),
    integral_const_mul] at hint
  exact hint
end IndexTheory.Index.TransformedSystemIntegral
#lint- only unusedArguments simpNF synTaut
