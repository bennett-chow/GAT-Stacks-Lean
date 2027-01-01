import IndexTheory.Index.TransformedSystemIntegral
import IndexTheory.Index.WeightedVanishing
import IndexTheory.Index.C2Carleman
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.AbsorbedSystem
open Set Filter MeasureTheory TransformedSystem TransformedSystemIntegral SeparatedCutoffError WeightedVanishing
open scoped ContDiff Topology BigOperators
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [Fintype ι] in
theorem transformed_support (ψ χ : E → ℝ) (τ : ℝ) (w : E → F) :
    tsupport (transformed ψ χ τ w) ⊆ tsupport χ :=
  (tsupport_smul_subset_right _ _).trans (tsupport_smul_subset_left _ _)

omit [Fintype ι] in
/-- A supported cutoff turns the actual local C2 representative into a
true global C2 test, with the same function and no approximation premise. -/
theorem transformed_c2 {Ω : Set E} (hΩ : IsOpen Ω) (ψ χ : E → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hχ : ContDiff ℝ 2 χ) (hχΩ : tsupport χ ⊆ Ω)
    (τ : ℝ) (w : E → F) (hw : ContDiffOn ℝ 2 w Ω) :
    ContDiff ℝ 2 (transformed ψ χ τ w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact ((contDiffAt_const.mul hψ.contDiffAt).exp).smul
      (hχ.contDiffAt.smul ((hw x (hχΩ hx)).contDiffAt (hΩ.mem_nhds (hχΩ hx))))
  · apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hx] with y hy
    simp only [transformed,hy,Pi.zero_apply,zero_smul,smul_zero]

/-- Lower-order absorption from a precisely quantified C2 Carleman
inequality and the independently proved transformed-system estimate.
The Carleman premise is explicit here and is discharged in the successor. -/
theorem exists_absorbed_terminal_of_carleman {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ K, ∀ i j, G x i j=G x j i)
    (ψ : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (k : ℝ) (hk : 0 ≤ k)
    (C T : ℝ) (hC : 0 ≤ C)
    (hcar : ∀ τ : ℝ, T ≤ τ → ∀ z : E → F, ContDiff ℝ 2 z → tsupport z ⊆ interior K →
      τ*(∫ x, ∑ i, ‖fderiv ℝ z x (e i)‖^2)+τ^3*(∫ x, ‖z x‖^2) ≤
        C*(∫ x, ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ z x‖^2)) :
    ∃ D ≥ 0, ∃ T₁ > 0, ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ interior K →
      ∀ (w : E → F), ContDiffOn ℝ 2 w Ω →
      (∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
        k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) →
      ∀ τ : ℝ, T₁ ≤ τ →
      Integrable (fun x => ‖transformed ψ χ τ w x‖^2) volume ∧
      Integrable (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) volume ∧
      τ^3*(∫ x, ‖transformed ψ χ τ w x‖^2) ≤
        D*(∫ x, Real.exp (2*τ*ψ x)*density G e χ w x) := by
  obtain ⟨A,hA,B,hB,hbound⟩ := exists_transformed_integral_bound (F := F)
    hΩ hK hKΩ G e hG hGs ψ (hψ.of_le (by norm_num)) k hk
  refine ⟨2*C*B,by positivity,max T (max 1 (4*C*A)),lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro χ hχ hs w hw hL τ hτ
  have hsK := hs.trans interior_subset
  have hi := hbound χ hχ hsK τ w hw hL
  have hc := hcar τ ((le_max_left _ _).trans hτ) (transformed ψ χ τ w)
    (transformed_c2 hΩ ψ χ hψ (hχ.of_le (by simp)) (hsK.trans hKΩ) τ w hw)
    ((transformed_support ψ χ τ w).trans hs)
  refine ⟨hi.2.2.1,hi.2.2.2.1,?_⟩
  have hh := absorb_lower_order C A _ _ _
    (B*(∫ x, Real.exp (2*τ*ψ x)*density G e χ w x)) τ hC hA
    (integral_nonneg (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (integral_nonneg (fun _ => sq_nonneg _)) ((le_max_right _ _).trans hτ) hc hi.2.2.2.2
  nlinarith only [hh]

/-- Actual strict-level vanishing from the C2 test inequality and original
scalar system. No terminal weighted estimate is supplied as a premise. -/
theorem vanishing_of_carleman {Ω K S : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hS : IsCompact S) (hSK : S ⊆ K)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ K, ∀ i j, G x i j=G x j i)
    (ψ : E → ℝ) (hψ : ContDiff ℝ 2 ψ) (k : ℝ) (hk : 0 ≤ k)
    (C T : ℝ) (hC : 0 ≤ C)
    (hcar : ∀ τ : ℝ, T ≤ τ → ∀ z : E → F, ContDiff ℝ 2 z → tsupport z ⊆ interior K →
      τ*(∫ x, ∑ i, ‖fderiv ℝ z x (e i)‖^2)+τ^3*(∫ x, ‖z x‖^2) ≤
        C*(∫ x, ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ z x‖^2))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ interior K)
    (hχone : EqOn χ (fun _ => 1) S) (w : E → F) (hw : ContDiffOn ℝ 2 w Ω)
    (hL : ∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
      k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖))
    (a b : ℝ) (hab : a < b) (hinner : ∀ x ∈ S, b ≤ ψ x)
    (herror : ∀ x ∈ Function.support (density G e χ w), ψ x ≤ a) :
    IntegrableOn (fun x => ‖w x‖^2) S volume ∧
    (∫ x in S, ‖w x‖^2)=0 ∧ w =ᵐ[volume.restrict S] 0 ∧ EqOn w 0 (interior S) := by
  obtain ⟨D,hD,T₁,hT₁,ht⟩ := exists_absorbed_terminal_of_carleman
    hΩ hK hKΩ G e hG hGs ψ hψ k hk C T hC hcar
  have hwS := hw.continuousOn.mono (hSK.trans hKΩ)
  have hwi : IntegrableOn (fun x => ‖w x‖^2) S volume := (hwS.norm.pow 2).integrableOn_compact hS
  have hχc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) (hs.trans interior_subset)
  have hχΩ := (hs.trans interior_subset).trans hKΩ
  have hm : (∫ x in S, ‖w x‖^2)=0 := by
    apply mass_zero_of_cubic_exponential_gap _ (D*(∫ x, density G e χ w x)) a b T₁
      (integral_nonneg (fun _ => sq_nonneg _)) hab
    intro τ hτ
    have htau : 0 ≤ τ := hT₁.le.trans hτ
    have hterm := ht χ hχ hs w hw hL τ hτ
    have he := weighted_density_integrable_bound hΩ G e hG χ hχ hχc hχΩ w
      (hw.of_le (by norm_num)) ψ hψ.continuous a τ htau herror
    have hcont : Continuous (fun x => Real.exp (2*τ*ψ x)) := by fun_prop
    have hiS : IntegrableOn (fun x => Real.exp (2*τ*ψ x)*‖w x‖^2) S volume :=
      (hcont.continuousOn.mul (hwS.norm.pow 2)).integrableOn_compact hS
    have hlow : Real.exp (2*τ*b)*(∫ x in S, ‖w x‖^2) ≤
        (∫ x in S, Real.exp (2*τ*ψ x)*‖w x‖^2) := by
      rw [← integral_const_mul]
      apply integral_mono_ae (hwi.const_mul _) hiS
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hinner x hx) (by positivity))) (sq_nonneg _)
    have heq : (∫ x in S, Real.exp (2*τ*ψ x)*‖w x‖^2)=
        ∫ x in S, ‖transformed ψ χ τ w x‖^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [transformed,hχone hx,one_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),mul_pow]
      have hex : (Real.exp (τ*ψ x))^2=Real.exp (2*τ*ψ x) := by
        rw [pow_two,← Real.exp_add]; congr 1; ring
      rw [hex]
    have hfull : (∫ x in S, ‖transformed ψ χ τ w x‖^2) ≤
        ∫ x, ‖transformed ψ χ τ w x‖^2 :=
      setIntegral_le_integral hterm.1 (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    have hbnd := (mul_le_mul_of_nonneg_left ((hlow.trans_eq heq).trans hfull) (pow_nonneg htau 3)).trans
      (hterm.2.2.trans (mul_le_mul_of_nonneg_left he.2 hD))
    nlinarith only [hbnd]
  have hae : w =ᵐ[volume.restrict S] 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖w x‖) hwi).mp hm
    filter_upwards [hh] with x hx
    exact norm_eq_zero.mp (by simpa only [Pi.zero_apply,sq_eq_zero_iff] using hx)
  have hopen : EqOn w 0 (interior S) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hae)
      isOpen_interior (hwS.mono interior_subset) continuousOn_const
  exact ⟨hwi,hm,hae,hopen⟩
/-- Genuine scalar-system absorption and strict-level vanishing using the
proved C2 Carleman theorem. There is no supplied Carleman, approximation,
terminal weighted estimate, or unique-continuation premise. The same lambda
is chosen before all cutoffs and solutions on the fixed compact proof set. -/
theorem exists_scalar_system_weight [FiniteDimensional ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j=G x j i)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (ell m : ℝ) (hell : 0 < ell) (hm : 0 < m)
    (hEll : ∀ x ∈ K, ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j*ξ i*ξ j)
    (henergy : ∀ x ∈ K, m ≤ ExponentialPrincipal.energy G
      (fun i => EuclideanSpace.single i 1) f x) (k : ℝ) (hk : 0 ≤ k) :
    ∃ lam > 0,
      let ψ := fun x => Real.exp (lam*f x)
      let e : Fin d → E := fun i => EuclideanSpace.single i 1
      (∃ D ≥ 0, ∃ T > 0, ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ interior K →
        ∀ (w : E → F), ContDiffOn ℝ 2 w Ω →
        (∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
          k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) →
        ∀ τ : ℝ, T ≤ τ →
        Integrable (fun x => ‖transformed ψ χ τ w x‖^2) volume ∧
        Integrable (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) volume ∧
        τ^3*(∫ x, ‖transformed ψ χ τ w x‖^2) ≤
          D*(∫ x, Real.exp (2*τ*ψ x)*density G e χ w x)) ∧
      (∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ interior K →
        ∀ (w : E → F), ContDiffOn ℝ 2 w Ω →
        (∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
          k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) →
        ∀ S : Set E, IsCompact S → S ⊆ K → EqOn χ (fun _ => 1) S →
        ∀ a b : ℝ, a < b → (∀ x ∈ S, b ≤ ψ x) →
        (∀ x ∈ Function.support (density G e χ w), ψ x ≤ a) →
        IntegrableOn (fun x => ‖w x‖^2) S volume ∧ (∫ x in S, ‖w x‖^2)=0 ∧
          w =ᵐ[volume.restrict S] 0 ∧ EqOn w 0 (interior S)) := by
  obtain ⟨lam,C,T,hlam,hC,_hT,hcar⟩ := C2Carleman.exists_c2_test_carleman (F := F)
    hΩ hK hKΩ G hG hGs f hf ell m hell hm hEll henergy
  let ψ := fun x => Real.exp (lam*f x)
  let e : Fin d → E := fun i => EuclideanSpace.single i 1
  have hψ : ContDiff ℝ 2 ψ := ((contDiff_const.mul hf).exp).of_le (by simp)
  have hg : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω :=
    fun i j x hx => ((hG x hx i j).of_le (by simp)).contDiffWithinAt
  have hc : ∀ τ : ℝ, T ≤ τ → ∀ z : E → F, ContDiff ℝ 2 z → tsupport z ⊆ interior K →
      τ*(∫ x, ∑ i, ‖fderiv ℝ z x (e i)‖^2)+τ^3*(∫ x, ‖z x‖^2) ≤
        C*(∫ x, ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ z x‖^2) :=
    fun τ hτ z hz hs => (hcar τ hτ z hz hs).2.2.2
  refine ⟨lam,hlam,?_,?_⟩
  · exact exists_absorbed_terminal_of_carleman hΩ hK hKΩ G e hg
      (fun x _ i j => hGs x i j) ψ hψ k hk C T hC.le hc
  · intro χ hχ hs w hw hL S hS hSK hχone a b hab hinner herror
    exact vanishing_of_carleman hΩ hK hKΩ hS hSK G e hg
      (fun x _ i j => hGs x i j) ψ hψ k hk C T hC.le hc χ hχ hs hχone w hw hL a b hab hinner herror

end IndexTheory.Index.AbsorbedSystem
#lint- only unusedArguments simpNF synTaut
