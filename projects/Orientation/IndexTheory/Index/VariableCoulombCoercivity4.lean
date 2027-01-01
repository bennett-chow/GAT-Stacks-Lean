import IndexTheory.Index.CoulombCoefficientPerturbation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.VariableCoulombCoercivity4
open Set Filter MeasureTheory CoulombCoefficientPerturbation4 FlatCoulombEnergy4
  CoulombPrincipalSymbol4 MetricComplexTwoForm4 FirstOrderGraphMollification FiniteFirstOrderEnergy
open scoped ContDiff Topology BigOperators InnerProductSpace

/-- Actual finite first-order expressions are continuous on the coefficient
regularity region, for C1 input. -/
theorem firstOrder_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set R4} (A : Fin 4 → R4 → R4 →L[ℝ] F) (b : R4 → R4 →L[ℝ] F)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hb : ContinuousOn b Ω)
    (u : R4 → R4) (hu : ContDiff ℝ 1 u) :
    ContinuousOn (firstOrder A b coordinateDirection u) Ω := by
  have hd := hu.continuous_fderiv (by norm_num)
  unfold firstOrder
  exact (continuousOn_finsetSum _ (fun i _ => (hA i).clm_apply
    (hd.clm_apply continuous_const).continuousOn)).add (hb.clm_apply hu.continuous.continuousOn)

/-- The actual differential expression vanishes outside the input support. -/
theorem firstOrder_eq_zero_off_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Fin 4 → R4 → R4 →L[ℝ] F) (b : R4 → R4 →L[ℝ] F)
    (u : R4 → R4) (x : R4) (hx : x ∉ tsupport u) :
    firstOrder A b coordinateDirection u x = 0 := by
  simp [firstOrder,fderiv_of_notMem_tsupport ℝ hx,image_eq_zero_of_notMem_tsupport hx]

/-- Continuity on the genuine coefficient region and compact support produce
integrability in the original max product output norm. -/
theorem operator_sq_integrable
    {Ω : Set R4} (A : Fin 4 → R4 → R4 →L[ℝ] ℝ)
    (B : Fin 4 → R4 → R4 →L[ℝ] C6)
    (a₀ : R4 → R4 →L[ℝ] ℝ) (b₀ : R4 → R4 →L[ℝ] C6)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hB : ∀ i, ContinuousOn (B i) Ω)
    (ha₀ : ContinuousOn a₀ Ω) (hb₀ : ContinuousOn b₀ Ω)
    (u : R4 → R4) (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (huΩ : tsupport u ⊆ Ω) :
    Integrable (fun x => ‖operator A B a₀ b₀ u x‖^2) volume := by
  have hc : ContinuousOn (operator A B a₀ b₀ u) Ω :=
    (firstOrder_continuousOn A a₀ hA ha₀ u hu).prodMk
      (firstOrder_continuousOn B b₀ hB hb₀ u hu)
  have hc' : ContinuousOn (fun x => ‖operator A B a₀ b₀ u x‖^2) (tsupport u) :=
    (hc.norm.pow 2).mono huΩ
  apply (hc'.integrableOn_compact huc).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [operator,firstOrder_eq_zero_off_support A a₀ u x hx,
    firstOrder_eq_zero_off_support B b₀ u x hx]

private theorem gradient_sq_integrable (u : R4 → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x => ∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2) volume := by
  apply integrable_finsetSum
  intro i _
  simpa only [real_inner_self_eq_norm_sq] using
    integrable_inner_derivatives u u hu hu huc (coordinateDirection i) (coordinateDirection i)

private theorem flat_energy_integrable (u : R4 → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x => |flatDelta u x|^2+2*‖flatDPlus u x‖^2) volume := by
  have hc := continuous_flatCoulomb u (hu.of_le (by norm_num))
  have hs := hasCompactSupport_flatCoulomb u huc
  have hc' : Continuous (fun x => ‖(flatCoulomb u x).1‖^2+2*‖(flatCoulomb u x).2‖^2) :=
    (hc.fst.norm.pow 2).add (continuous_const.mul (hc.snd.norm.pow 2))
  exact hc'.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun y : ℝ × C6 => ‖y.1‖^2+2*‖y.2‖^2) (by simp))

/-- A genuine integrated first-derivative lower estimate for continuous
coefficients within 1/12 of the actual flat Coulomb symbol. The coefficient
bounds precede every compactly supported C2 input, and no global Hodge or
elliptic estimate is assumed. -/
theorem small_perturbation_coercivity
    {Ω : Set R4} (A : Fin 4 → R4 → R4 →L[ℝ] ℝ)
    (B : Fin 4 → R4 → R4 →L[ℝ] C6)
    (a₀ : R4 → R4 →L[ℝ] ℝ) (b₀ : R4 → R4 →L[ℝ] C6)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hB : ∀ i, ContinuousOn (B i) Ω)
    (ha₀ : ContinuousOn a₀ Ω) (hb₀ : ContinuousOn b₀ Ω)
    (C : ℝ) (hC : 0≤C)
    (hAd : ∀ x ∈ Ω, ∀ i, ‖A i x-deltaCoefficient i‖≤(1/12:ℝ))
    (hBd : ∀ x ∈ Ω, ∀ i, ‖B i x-plusCoefficient i‖≤(1/12:ℝ))
    (hab : ∀ x ∈ Ω, ‖a₀ x‖≤C ∧ ‖b₀ x‖≤C)
    (u : R4 → R4) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (huΩ : tsupport u ⊆ Ω) :
    (∫ x, ∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2) ≤
      12*(∫ x, ‖operator A B a₀ b₀ u x‖^2)+12*C^2*(∫ x, ‖u x‖^2) := by
  have hop := operator_sq_integrable A B a₀ b₀ hA hB ha₀ hb₀ u (hu.of_le (by norm_num)) huc huΩ
  have hg := gradient_sq_integrable u hu huc
  have he := flat_energy_integrable u hu huc
  have hm : Integrable (fun x => ‖u x‖^2) volume := by
    have hc : Continuous (fun x => ‖u x‖^2) := hu.continuous.norm.pow 2
    exact hc.integrable_of_hasCompactSupport (huc.comp_left (g := fun y : R4 => ‖y‖^2) (by simp))
  have hp (x : R4) : |flatDelta u x|^2+2*‖flatDPlus u x‖^2 ≤
      9*‖operator A B a₀ b₀ u x‖^2+
        (1/4:ℝ)*(∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2)+9*C^2*‖u x‖^2 := by
    by_cases hx : x ∈ tsupport u
    · exact pointwise_frozen_energy_bound A B a₀ b₀ u x C hC
        (hAd x (huΩ hx)) (hBd x (huΩ hx)) (hab x (huΩ hx)).1 (hab x (huΩ hx)).2
    · simp [flatDelta,flatDPlus,operator,
        firstOrder_eq_zero_off_support A a₀ u x hx,firstOrder_eq_zero_off_support B b₀ u x hx,
        fderiv_of_notMem_tsupport ℝ hx,image_eq_zero_of_notMem_tsupport hx]
  have hsum : Integrable (fun x => 9*‖operator A B a₀ b₀ u x‖^2+
      (1/4:ℝ)*(∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2)) volume :=
    (hop.const_mul 9).add (hg.const_mul (1/4))
  have hi := integral_mono he (hsum.add (hm.const_mul (9*C^2))) hp
  have ha1 := integral_add hsum (hm.const_mul (9*C^2))
  have ha2 := integral_add (hop.const_mul 9) (hg.const_mul (1/4))
  simp only [Pi.add_apply] at hi ha1 ha2
  rw [ha1,ha2,integral_const_mul,integral_const_mul,integral_const_mul,
    flat_coulomb_energy u hu huc] at hi
  nlinarith only [hi]

end IndexTheory.Index.VariableCoulombCoercivity4
#lint- only unusedArguments simpNF synTaut
