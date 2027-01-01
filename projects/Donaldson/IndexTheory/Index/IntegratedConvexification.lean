import IndexTheory.Index.GeometricMixedConvexification
import IndexTheory.Index.ExpandedWeightedEnergy
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.IntegratedConvexification
open Filter Set MeasureTheory DivergencePrincipal CorrectedTransport WeightedDivergence
  WeightedDivergenceEnergy ExponentialPrincipal MultiplicationTransport
  ConvexifiedWeightEnergy FiniteGradientConvexification GeometricGradientConvexification
  GeometricMixedConvexification ExpandedWeightedEnergy
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem partial_smooth {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem partial_global {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) := by
  rw [contDiff_iff_contDiffAt]
  exact fun _ => partial_smooth hf.contDiffAt v

private theorem coeff_inner_integrable {Ω : Set E}
    (a : E → ℝ) (ha : ∀ x ∈ Ω, ContDiffAt ℝ ∞ a x)
    (u v : E → F) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) :
    Integrable (fun x => a x * ⟪u x,v x⟫_ℝ) volume := by
  have hc : HasCompactSupport (fun x => a x * ⟪u x,v x⟫_ℝ) := by
    apply huc.mono
    intro x hx hux
    apply hx
    change a x * ⟪u x,v x⟫_ℝ = 0
    simp only [hux,inner_zero_left,mul_zero]
  apply Continuous.integrable_of_hasCompactSupport _ hc
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport u
  · exact ((ha x (huΩ hx)).mul (hu.contDiffAt.inner ℝ hv.contDiffAt)).continuousAt
  · have he : (fun y => a y * ⟪u y,v y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hx] with y hy
      simp only [hy,Pi.zero_apply,inner_zero_left,mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq he

private theorem sum2_integral (a : ι → ι → E → ℝ)
    (ha : ∀ i j, Integrable (a i j) volume) :
    (∫ x, ∑ i, ∑ j, a i j x) = ∑ i, ∑ j, ∫ x, a i j x := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ha i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => ha i j)

private theorem sum3_integral (a : ι → ι → ι → E → ℝ)
    (ha : ∀ i j k, Integrable (a i j k) volume) :
    (∫ x, ∑ i, ∑ j, ∑ k, a i j k x) = ∑ i, ∑ j, ∑ k, ∫ x, a i j k x := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => integrable_finsetSum _ (fun k _ => ha i j k)))]
  apply Finset.sum_congr rfl
  intro i _
  exact sum2_integral (a i) (ha i)

/-- The exact integrated identity with the variable principal-gradient,
mixed divergence, and cubic multiplication terms grouped as actual integrals.
All three intermediate integrabilities are derived from the same compact test. -/
theorem grouped_expansion {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    let q := weightField G e φ
    let u := fun x i => fderiv ℝ w x (e i)
    Integrable (fun x => principalForm G q e x (u x)) volume ∧
    Integrable (fun x => mixedForm G q e x (u x) (w x)) volume ∧
    Integrable (fun x => directional q e (energy G e φ) x * ‖w x‖^2) volume ∧
    (∫ x, ‖weighted G e φ τ w x‖^2) =
      (∫ x, ‖symmetricPart G e φ τ w x‖^2) + τ^2*(∫ x, ‖transport q e w x‖^2) +
      τ*(∫ x, principalForm G q e x (u x)) + τ*(∫ x, mixedForm G q e x (u x) (w x)) -
      2*τ^3*(∫ x, directional q e (energy G e φ) x * ‖w x‖^2) := by
  let q := weightField G e φ
  let u := fun i x => fderiv ℝ w x (e i)
  have hq := weightField_smooth G e hG φ hφ
  have hu (i : ι) : ContDiff ℝ ∞ (u i) := partial_global hw (e i)
  have huc (i : ι) : HasCompactSupport (u i) := hwc.fderiv_apply ℝ (e i)
  have huΩ (i : ι) : tsupport (u i) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ (e i)).trans hwΩ
  have hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ (fieldDivergence q e) x := by
    intro x hx
    exact ContDiffAt.sum (fun k _ => partial_smooth (hq x hx k) (e k))
  let J := fun i j k x => q k x*fderiv ℝ (fun y => G y i j) x (e k)*⟪u i x,u j x⟫_ℝ
  let H := fun i j k x => G x i j*fderiv ℝ (q k) x (e j)*⟪u i x,u k x⟫_ℝ
  let M := fun i j x => G x i j*fderiv ℝ (fieldDivergence q e) x (e j)*⟪u i x,w x⟫_ℝ
  have hJ (i j k : ι) : Integrable (J i j k) volume :=
    coeff_inner_integrable _ (fun x hx => (hq x hx k).mul (partial_smooth (hG x hx i j) (e k)))
      (u i) (u j) (hu i) (hu j) (huc i) (huΩ i)
  have hH (i j k : ι) : Integrable (H i j k) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (partial_smooth (hq x hx k) (e j)))
      (u i) (u k) (hu i) (hu k) (huc i) (huΩ i)
  have hM (i j : ι) : Integrable (M i j) volume :=
    coeff_inner_integrable _ (fun x hx => (hG x hx i j).mul (partial_smooth (hd x hx) (e j)))
      (u i) w (hu i) hw (huc i) (huΩ i)
  have hJs : Integrable (fun x => ∑ i, ∑ j, ∑ k, J i j k x) volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hJ i j k)))
  have hHs : Integrable (fun x => ∑ i, ∑ j, ∑ k, H i j k x) volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hH i j k)))
  have hMs : Integrable (fun x => ∑ i, ∑ j, M i j x) volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hM i j))
  have hp : Integrable (fun x => principalForm G q e x (fun i => u i x)) volume :=
    (hJs.const_mul 2).sub (hHs.const_mul 4)
  have hm : Integrable (fun x => mixedForm G q e x (fun i => u i x) (w x)) volume :=
    hMs.const_mul (-2)
  refine ⟨hp,hm,(multiplier_cross hΩ G e hG φ hφ τ w hw hwc hwΩ).1,?_⟩
  have he := integrated_expansion hΩ G e hG hGs φ hφ τ w hw hwc hwΩ
  have hpi : (∫ x, principalForm G q e x (fun i => u i x)) =
      2*(∑ i, ∑ j, ∑ k, ∫ x, J i j k x) - 4*(∑ i, ∑ j, ∑ k, ∫ x, H i j k x) := by
    change (∫ x, 2*(∑ i, ∑ j, ∑ k, J i j k x) - 4*(∑ i, ∑ j, ∑ k, H i j k x)) = _
    rw [integral_sub (hJs.const_mul 2) (hHs.const_mul 4),integral_const_mul,integral_const_mul,
      sum3_integral J hJ,sum3_integral H hH]
  have hmi : (∫ x, mixedForm G q e x (fun i => u i x) (w x)) =
      -2*(∑ i, ∑ j, ∫ x, M i j x) := by
    change (∫ x, -2*(∑ i, ∑ j, M i j x)) = _
    rw [integral_const_mul,sum2_integral M hM]
  change _ = _ + _ + τ*(∫ x, principalForm G q e x (fun i => u i x)) +
    τ*(∫ x, mixedForm G q e x (fun i => u i x) (w x)) - _
  rw [hpi,hmi]
  dsimp only [q,u,J,H,M] at *
  linarith only [he]

private theorem weighted_test_integrable (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (lam : ℝ) (n : ℕ) (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    Integrable (fun x => Real.exp (lam*f x)^n * ‖w x‖^2) volume := by
  have hh := coeff_inner_integrable (Ω := Set.univ) (fun x => Real.exp (lam*f x)^n)
    (fun _ _ => ((contDiffAt_const.mul hf.contDiffAt).exp).pow n) w w hw hw hwc (subset_univ _)
  simpa only [real_inner_self_eq_norm_sq] using hh

/-- A pre-coercive estimate for the SAME variable scalar principal operator.
Constants are constructed before lambda, tau and all compact smooth tests.
The negative weighted gradient and value errors are retained explicitly. -/
theorem exists_integrated_precoercive {Ω S : Set E} (hΩ : IsOpen Ω)
    (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (m : ℝ) (hm : 0 < m)
    (henergy : ∀ x ∈ S, m ≤ energy G e f x) :
    ∃ Cg Cm L : ℝ, 0 ≤ Cg ∧ 0 ≤ Cm ∧ 0 < L ∧
      ∀ lam : ℝ, max 1 L ≤ lam → ∀ τ : ℝ, 0 ≤ τ →
      ∀ w : E → F, ContDiff ℝ ∞ w → tsupport w ⊆ S →
      let φ := negativeExponential f lam
      let q := weightField G e φ
      Integrable (fun x => ‖weighted G e φ τ w x‖^2) volume ∧
      Integrable (fun x => ‖symmetricPart G e φ τ w x‖^2) volume ∧
      Integrable (fun x => ‖transport q e w x‖^2) volume ∧
      Integrable (fun x => Real.exp (lam*f x)^3*‖w x‖^2) volume ∧
      Integrable (fun x => Real.exp (lam*f x)*gradientEnergy (fun i => fderiv ℝ w x (e i))) volume ∧
      Integrable (fun x => Real.exp (lam*f x)*‖w x‖^2) volume ∧
      (∫ x, ‖symmetricPart G e φ τ w x‖^2) + τ^2*(∫ x, ‖transport q e w x‖^2) +
        2*m^2*τ^3*lam^4*(∫ x, Real.exp (lam*f x)^3*‖w x‖^2) -
        Cg*τ*lam*(∫ x, Real.exp (lam*f x)*gradientEnergy (fun i => fderiv ℝ w x (e i))) -
        Cm*τ*lam^5*(∫ x, Real.exp (lam*f x)*‖w x‖^2) ≤
          (∫ x, ‖weighted G e φ τ w x‖^2) := by
  obtain ⟨Cg,hCg,hP⟩ := exists_uniform_principal_lower (F := F) hS hSΩ G e hG f hf
  obtain ⟨Cm,hCm,hM⟩ := exists_uniform_mixed_bound (F := F) hΩ hS hSΩ G e hG f hf
  obtain ⟨L,hL,hR⟩ := exists_uniform_leading_threshold hS hSΩ G e hG f hf m hm henergy
  refine ⟨Cg+1,Cm,L,by positivity,hCm,hL,?_⟩
  intro lam hlam τ hτ w hw hwS
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
  let φ := negativeExponential f lam
  let q := weightField G e φ
  let u := fun x i => fderiv ℝ w x (e i)
  let V := fun x => Real.exp (lam*f x)*‖w x‖^2
  let V3 := fun x => Real.exp (lam*f x)^3*‖w x‖^2
  let D := fun x => Real.exp (lam*f x)*gradientEnergy (u x)
  have hφ : ContDiff ℝ ∞ φ := ((contDiff_const.mul hf).exp).neg
  have hwc : HasCompactSupport w := hS.of_isClosed_subset (isClosed_tsupport _) hwS
  have hwΩ : tsupport w ⊆ Ω := hwS.trans hSΩ
  have hE := integrated_commutator hΩ G e hG hGs φ hφ τ w hw hwc hwΩ
  have hi := grouped_expansion hΩ G e hG hGs φ hφ τ w hw hwc hwΩ
  have hV : Integrable V volume := by
    simpa only [V,pow_one] using weighted_test_integrable f hf lam 1 w hw hwc
  have hV3 : Integrable V3 volume := weighted_test_integrable f hf lam 3 w hw hwc
  have hD : Integrable D volume := by
    have hd (i : ι) : Integrable (fun x => Real.exp (lam*f x)*‖fderiv ℝ w x (e i)‖^2) volume := by
      simpa only [pow_one] using weighted_test_integrable f hf lam 1
        (fun x => fderiv ℝ w x (e i)) (partial_global hw (e i)) (hwc.fderiv_apply ℝ (e i))
    simpa only [D,gradientEnergy,Finset.mul_sum,u] using integrable_finsetSum Finset.univ (fun i _ => hd i)
  have hz (x : E) (hx : x ∉ S) : w x = 0 ∧ u x = 0 := by
    have hn : x ∉ tsupport w := fun h => hx (hwS h)
    refine ⟨((notMem_tsupport_iff_eventuallyEq).mp hn).eq_of_nhds,?_⟩
    funext i
    exact congrArg (fun T : E →L[ℝ] F => T (e i)) (fderiv_of_notMem_tsupport ℝ hn)
  have hp (x : E) : -(Cg*lam)*D x ≤ principalForm G q e x (u x) := by
    by_cases hx : x ∈ S
    · have hh := hP lam hlam0 x hx (u x)
      have hn : 0 ≤ 4*lam^2*Real.exp (lam*f x)*‖∑ i, weightField G e f i x • u x i‖^2 := by positivity
      dsimp only [D]
      nlinarith only [hh,hn]
    · have hh := (hz x hx).2
      simp only [D,hh,gradientEnergy,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        Finset.sum_const_zero,mul_zero,principalForm,inner_zero_left,sub_self,le_refl]
  have hmixed (x : E) : -lam*D x - (Cm*lam^5)*V x ≤ mixedForm G q e x (u x) (w x) := by
    by_cases hx : x ∈ S
    · have hh := hM lam hlam1 x hx (u x) (w x)
      have hn := neg_abs_le (mixedForm G q e x (u x) (w x))
      dsimp only [D,V]
      nlinarith only [hh,hn]
    · obtain ⟨hwx,hux⟩ := hz x hx
      simp only [D,V,hux,hwx,gradientEnergy,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        Finset.sum_const_zero,mul_zero,mixedForm,inner_zero_left,sub_self,le_refl]
  have hr (x : E) : (2*lam^4*m^2)*V3 x ≤
      (-2:ℝ)*(directional q e (energy G e φ) x*‖w x‖^2) := by
    by_cases hx : x ∈ S
    · have hh := mul_le_mul_of_nonneg_right (hR lam ((le_max_right _ _).trans hlam) x hx) (sq_nonneg ‖w x‖)
      dsimp only [V3]
      nlinarith only [hh]
    · rw [(hz x hx).1]
      simp only [V3,(hz x hx).1,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,le_refl]
  have hpI := integral_mono (hD.const_mul (-(Cg*lam))) hi.1 hp
  have hmI := integral_mono ((hD.const_mul (-lam)).sub (hV.const_mul (Cm*lam^5))) hi.2.1 hmixed
  have hrI := integral_mono (hV3.const_mul (2*lam^4*m^2)) (hi.2.2.1.const_mul (-2)) hr
  rw [integral_const_mul] at hpI
  change (∫ x, -lam*D x - (Cm*lam^5)*V x) ≤ _ at hmI
  rw [integral_sub (hD.const_mul (-lam)) (hV.const_mul (Cm*lam^5)),integral_const_mul,integral_const_mul] at hmI
  rw [integral_const_mul,integral_const_mul] at hrI
  have hpτ := mul_le_mul_of_nonneg_left hpI hτ
  have hmτ := mul_le_mul_of_nonneg_left hmI hτ
  have hrτ := mul_le_mul_of_nonneg_left hrI (pow_nonneg hτ 3)
  refine ⟨hE.1,hE.2.1,hE.2.2.1,hV3,hD,hV,?_⟩
  have hid := hi.2.2.2
  dsimp only [V,V3,D,u] at hpτ hmτ hrτ
  nlinarith only [hid,hpτ,hmτ,hrτ]
end IndexTheory.Index.IntegratedConvexification
#lint- only unusedArguments simpNF synTaut
