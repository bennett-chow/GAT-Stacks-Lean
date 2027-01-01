import IndexTheory.Index.MultiplicationTransport
import IndexTheory.Index.VariableRellichIdentity
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.ExpandedWeightedEnergy
open Filter Set MeasureTheory DivergencePrincipal CorrectedTransport WeightedDivergenceEnergy
  WeightedDivergence ExponentialPrincipal MultiplicationTransport VariableRellichIdentity
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem partial_smooth {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem inner_integrable {f g : E → F} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) : Integrable (fun x => ⟪f x,g x⟫_ℝ) volume := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply hfc.mono
  intro x hx hfx
  apply hx
  change ⟪f x,g x⟫_ℝ = 0
  rw [hfx,inner_zero_left]

private theorem coeff_norm_integrable {Ω : Set E}
    (a : E → ℝ) (ha : ∀ x ∈ Ω, ContDiffAt ℝ ∞ a x)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    Integrable (fun x => a x * ‖w x‖^2) volume := by
  have hc : HasCompactSupport (fun x => a x * ‖w x‖^2) := by
    apply hwc.mono
    intro x hx hwx
    apply hx
    change a x * ‖w x‖^2 = 0
    simp only [hwx,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  apply Continuous.integrable_of_hasCompactSupport _ hc
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport w
  · exact (ha x (hwΩ hx)).continuousAt.mul (hw.continuous.continuousAt.norm.pow 2)
  · have he : (fun y => a y * ‖w y‖^2) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hx] with y hy
      simp only [hy,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq he

/-- The integrated multiplier contribution, with its exact negative sign
and internally produced integrability for the same variable energy. -/
theorem multiplier_cross {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    Integrable (fun x => directional (weightField G e φ) e (energy G e φ) x * ‖w x‖^2) volume ∧
    2 * (∫ x, ⟪(τ^2 * energy G e φ x) • w x,transport (weightField G e φ) e w x⟫_ℝ) =
      (-2 * τ^2) * (∫ x, directional (weightField G e φ) e (energy G e φ) x * ‖w x‖^2) := by
  let q := weightField G e φ
  let a := fun x => τ^2 * energy G e φ x
  let aw := fun x => a x • w x
  have hq := weightField_smooth G e hG φ hφ
  have hE : ∀ x ∈ Ω, ContDiffAt ℝ ∞ (energy G e φ) x := by
    intro x hx
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((hG x hx i j).mul (partial_smooth hφ.contDiffAt (e i))).mul
      (partial_smooth hφ.contDiffAt (e j))
  have hr := coeff_norm_integrable (directional q e (energy G e φ))
    (fun x hx => ContDiffAt.sum (fun i _ => (hq x hx i).mul (partial_smooth (hE x hx) (e i))))
    w hw hwc hwΩ
  have hAw := transport_smooth q e hq w hw hwΩ
  have haw : ContDiff ℝ ∞ aw := by
    have hh := (symmetricPart_smooth G e hG φ hφ τ w hw hwΩ).sub (divergence_smooth G e hG w hw hwΩ)
    change ContDiff ℝ ∞ (fun x => symmetricPart G e φ τ w x - divergence G e w x) at hh
    simpa only [symmetricPart,add_sub_cancel_left] using hh
  have hawc : HasCompactSupport aw := hwc.smul_left
  have hskew := formal_skew_adjoint hΩ q
    (fun i x hx => ((hq x hx i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt)
    e w aw (hw.of_le (by simp)) (haw.of_le (by simp)) hwc hwΩ
  have hleft := inner_integrable haw.continuous hAw.continuous hawc
  have hleft' : Integrable (fun x => ⟪w x,a x • transport q e w x⟫_ℝ) volume := by
    simpa only [aw,real_inner_smul_left,real_inner_smul_right] using hleft
  have hp (x : E) : ⟪w x,a x • transport q e w x - transport q e aw x⟫_ℝ =
      (-2 * τ^2) * (directional q e (energy G e φ) x * ‖w x‖^2) := by
    by_cases hx : x ∈ Ω
    · have hh := weighted_commutator_inner G e τ
        (fun i j => (hG x hx i j).of_le (by simp)) (hφ.contDiffAt.of_le (by simp))
        (hw.differentiable (by simp) x)
      exact hh.trans (by ring)
    · have hwx : w x = 0 := ((notMem_tsupport_iff_eventuallyEq).mp (fun h => hx (hwΩ h))).eq_of_nhds
      simp only [hwx,inner_zero_left,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  have hi := congrArg (fun f : E → ℝ => ∫ x, f x) (funext hp)
  simp only [inner_sub_right] at hi
  rw [integral_sub hleft' hskew.1,integral_const_mul,hskew.2.2] at hi
  have he1 : (∫ x, ⟪w x,a x • transport q e w x⟫_ℝ) = ∫ x, ⟪aw x,transport q e w x⟫_ℝ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [aw,real_inner_smul_left,real_inner_smul_right])
  have he2 : (∫ x, ⟪transport q e w x,aw x⟫_ℝ) = ∫ x, ⟪aw x,transport q e w x⟫_ℝ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => real_inner_comm _ _)
  rw [he1,he2] at hi
  refine ⟨hr,?_⟩
  change 2 * (∫ x, ⟪aw x,transport q e w x⟫_ℝ) = _
  linarith

private theorem combine (n s a c b m j h l r τ : ℝ)
    (hn : n = s + τ^2*a + τ*c) (hc : 2*(b+m)=c)
    (hb : 2*b=2*j-4*h-2*l) (hm : 2*m=(-2*τ^2)*r) :
    n=s+τ^2*a+2*τ*j-4*τ*h-2*τ*l-2*τ^3*r := by
  have hh : c = (2*j-4*h-2*l)+(-2*τ^2)*r := by linarith
  rw [hn,hh]
  ring

/-- Exact fully expanded integrated weighted energy. Every contribution
uses the original variable Gram and literal Euclidean volume. No sign,
coercivity, support-separation or unique-continuation hypothesis is supplied. -/
theorem integrated_expansion {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    let q := weightField G e φ
    (∫ x, ‖weighted G e φ τ w x‖^2) =
      (∫ x, ‖symmetricPart G e φ τ w x‖^2) + τ^2 * (∫ x, ‖transport q e w x‖^2) +
      2 * τ * (∑ i, ∑ j, ∑ k, ∫ x, q k x * fderiv ℝ (fun y => G y i j) x (e k) *
        ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e j)⟫_ℝ) -
      4 * τ * (∑ i, ∑ j, ∑ k, ∫ x, G x i j * fderiv ℝ (q k) x (e j) *
        ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e k)⟫_ℝ) -
      2 * τ * (∑ i, ∑ j, ∫ x, G x i j * fderiv ℝ (fieldDivergence q e) x (e j) *
        ⟪fderiv ℝ w x (e i),w x⟫_ℝ) -
      2 * τ^3 * (∫ x, directional q e (energy G e φ) x * ‖w x‖^2) := by
  let q := weightField G e φ
  have hq := weightField_smooth G e hG φ hφ
  have hA := transport_smooth q e hq w hw hwΩ
  have hP := divergence_smooth G e hG w hw hwΩ
  have hS := symmetricPart_smooth G e hG φ hφ τ w hw hwΩ
  have hm : ContDiff ℝ ∞ (fun x => (τ^2*energy G e φ x) • w x) := by
    have hh := hS.sub hP
    change ContDiff ℝ ∞ (fun x => symmetricPart G e φ τ w x - divergence G e w x) at hh
    simpa only [symmetricPart,add_sub_cancel_left] using hh
  have hpc : HasCompactSupport (divergence G e w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) (divergence_support G e w)
  have hpi := inner_integrable hP.continuous hA.continuous hpc
  have hmi := inner_integrable hm.continuous hA.continuous hwc.smul_left
  have hsplit : (∫ x, ⟪symmetricPart G e φ τ w x,transport q e w x⟫_ℝ) =
      (∫ x, ⟪divergence G e w x,transport q e w x⟫_ℝ) +
        (∫ x, ⟪(τ^2*energy G e φ x) • w x,transport q e w x⟫_ℝ) := by
    simp only [symmetricPart,inner_add_left]
    exact integral_add hpi hmi
  have hc := cross_term_commutator hΩ G e hG hGs φ hφ τ w hw hwc hwΩ
  rw [hsplit] at hc
  have he := (integrated_commutator hΩ G e hG hGs φ hφ τ w hw hwc hwΩ).2.2.2.2
  have hp := principal_transport_cross hΩ G q e hG hGs hq w hw hwc hwΩ
  have hmul := (multiplier_cross hΩ G e hG φ hφ τ w hw hwc hwΩ).2
  exact combine _ _ _ _ _ _ _ _ _ _ τ he hc hp hmul
end IndexTheory.Index.ExpandedWeightedEnergy
#lint- only unusedArguments simpNF synTaut
