/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordDistSqExpInv
import RicciFlow.Analysis.ODE.FlowSmoothDependenceFD
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # The family exponential map of a smooth family of coordinate metrics

Proof of `CoordFamilyExpStatement`. The geodesic equation of `G (s, ·)`, in Euler–Lagrange form
and solved for the acceleration with `G (s, x)⁻¹`, is the `C^∞` first-order system
`(s, x, v)' = (0, v, A (s, x, v))` on `{(s, x, v) | (s, x) ∈ Ω}`. Its local flow is `C^∞`
(`RicciFlow.Analysis.ODE.flowSmoothDependenceFD`), and rescaling time gives `Exp`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

namespace CoordFamilyExp

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A positive definite bilinear form on a finite-dimensional space is an isomorphism onto the
dual. -/
theorem exists_equiv_of_posDef (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v : E, v ≠ 0 → 0 < B v v) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] E →L[ℝ] ℝ) = B := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    have := hB v h
    have h0 : B v = 0 := hv
    rw [h0] at this
    simp at this
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj hrank).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun v => rfl

/-- The partial derivative of `G` in the space variable, as a map `E →L E →L E →L ℝ`. -/
def dxG (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (q : P × E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P E)

/-- The Euler–Lagrange covector `z ↦ ½ ∂_z G (v, v) - ∂_v G (v, z)`. -/
def elCovector (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (z : P × E × E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ z.2.2).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z.2.2).comp (dxG G (z.1, z.2.1)))) -
    dxG G (z.1, z.2.1) z.2.2 z.2.2

/-- The geodesic acceleration `A (s, x, v) = G (s, x)⁻¹ (½ ∂_· G (v, v) - ∂_v G (v, ·))`. -/
def accel (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (z : P × E × E) : E :=
  ContinuousLinearMap.inverse (G (z.1, z.2.1)) (elCovector G z)

/-- The geodesic field `(s, x, v) ↦ (0, v, A (s, x, v))`. -/
def field (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (z : P × E × E) : P × E × E :=
  (0, z.2.2, accel G z)

omit [FiniteDimensional ℝ E] in
theorem elCovector_apply (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (z : P × E × E) (w : E) :
    elCovector G z w = (1 / 2 : ℝ) * dxG G (z.1, z.2.1) w z.2.2 z.2.2 -
      dxG G (z.1, z.2.1) z.2.2 z.2.2 w := by
  simp [elCovector]

/-- The defining identity of the acceleration. -/
theorem accel_spec {Ω : Set (P × E)} {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) {z : P × E × E} (hz : (z.1, z.2.1) ∈ Ω) (w : E) :
    dxG G (z.1, z.2.1) z.2.2 z.2.2 w + G (z.1, z.2.1) (accel G z) w =
      (1 / 2 : ℝ) * dxG G (z.1, z.2.1) w z.2.2 z.2.2 := by
  obtain ⟨e, he⟩ := exists_equiv_of_posDef _ (hG.2.2 _ hz)
  have h : G (z.1, z.2.1) (accel G z) = elCovector G z := by
    simp only [accel, ← he, ContinuousLinearMap.inverse_equiv]
    simp
  rw [h, elCovector_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- The acceleration is quadratic in the velocity. -/
theorem accel_smul (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (s : P) (x v : E) (c : ℝ) :
    accel G (s, x, c • v) = (c ^ 2) • accel G (s, x, v) := by
  have : elCovector G (s, x, c • v) = (c ^ 2) • elCovector G (s, x, v) := by
    ext w
    simp only [elCovector_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [accel, this, map_smul]

/-- The geodesic field is `C^∞` on `{(s, x, v) | (s, x) ∈ Ω}`. -/
theorem field_contDiffOn {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) :
    ContDiffOn ℝ ∞ (field G) {z : P × E × E | (z.1, z.2.1) ∈ Ω} := by
  set U := {z : P × E × E | (z.1, z.2.1) ∈ Ω}
  have hU : IsOpen U := hΩ.preimage (by fun_prop)
  have hπ : ContDiff ℝ ∞ fun z : P × E × E => (z.1, z.2.1) := by fun_prop
  have hGz : ContDiffOn ℝ ∞ (fun z : P × E × E => G (z.1, z.2.1)) U :=
    hG.1.comp hπ.contDiffOn fun z hz => hz
  have hD : ContDiffOn ℝ ∞ (fun z : P × E × E => dxG G (z.1, z.2.1)) U := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hG.1.fderiv_of_isOpen hΩ (by simp)
    exact (h1.comp hπ.contDiffOn fun z hz => hz).clm_comp contDiffOn_const
  have hv : ContDiff ℝ ∞ fun z : P × E × E => z.2.2 := by fun_prop
  have hL : ContDiffOn ℝ ∞ (elCovector G) U := by
    have ha1 : ContDiff ℝ ∞ fun z : P × E × E => ContinuousLinearMap.apply ℝ ℝ z.2.2 :=
      (ContinuousLinearMap.apply ℝ ℝ (E := E)).contDiff.comp hv
    have ha2 : ContDiff ℝ ∞ fun z : P × E × E =>
        ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z.2.2 :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).contDiff.comp hv
    exact ((ha1.contDiffOn.clm_comp (ha2.contDiffOn.clm_comp hD)).const_smul _).sub
      ((hD.clm_apply hv.contDiffOn).clm_apply hv.contDiffOn)
  have hinv : ContDiffOn ℝ ∞
      (fun z : P × E × E => ContinuousLinearMap.inverse (G (z.1, z.2.1))) U := by
    intro z hz
    obtain ⟨e, he⟩ := exists_equiv_of_posDef _ (hG.2.2 _ hz)
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h1
    exact (h1.comp z (hGz.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hA : ContDiffOn ℝ ∞ (accel G) U := hinv.clm_apply hL
  exact contDiffOn_const.prodMk (hv.contDiffOn.prodMk hA)

/-- Uniqueness on an open interval for an autonomous ODE with a `C¹` field on an open set. -/
theorem eqOn_Ioo_of_contDiffOn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → Z} {U : Set Z} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {α β : ℝ → Z}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (f (α t)) t ∧ α t ∈ U)
    (hβ : ∀ t ∈ Ioo a b, HasDerivAt β (f (β t)) t ∧ β t ∈ U) (h : α t₀ = β t₀) :
    EqOn α β (Ioo a b) := by
  set s := {t | α t = β t} ∩ Ioo a b with hs
  suffices hsub : Ioo a b ⊆ s from fun t ht => (hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := s) _
    ⟨t₀, ⟨ht₀, ⟨h, ht₀⟩⟩⟩
  · rw [hs, inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      exact ((hα _ ht).1.continuousAt).comp continuousAt_subtype_val
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      exact ((hβ _ ht).1.continuousAt).comp continuousAt_subtype_val
  · rw [isOpen_iff_mem_nhds]
    intro t₁ ht₁
    have hmem := Ioo_mem_nhds ht₁.2.1 ht₁.2.2
    obtain ⟨K, N, hN, hK⟩ :=
      (hf.contDiffAt (hU.mem_nhds (hα t₁ ht₁.2).2)).exists_lipschitzOnWith (𝕂 := ℝ)
    have hαN : ∀ᶠ t in 𝓝 t₁, α t ∈ N := (hα t₁ ht₁.2).1.continuousAt.preimage_mem_nhds hN
    have hβN : ∀ᶠ t in 𝓝 t₁, β t ∈ N := by
      have := (hβ t₁ ht₁.2).1.continuousAt.preimage_mem_nhds (ht₁.1 ▸ hN)
      exact this
    have heq : α =ᶠ[𝓝 t₁] β := by
      refine ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => N)
        (Eventually.of_forall fun _ => hK) ?_ ?_ ht₁.1
      · filter_upwards [hmem, hαN] with t ht htN using ⟨(hα t ht).1, htN⟩
      · filter_upwards [hmem, hβN] with t ht htN using ⟨(hβ t ht).1, htN⟩
    filter_upwards [heq, hmem] with t ht1 ht2 using ⟨ht1, ht2⟩

/-- The velocity-scaling map `(s, x, v) ↦ (s, x, c v)`. -/
def scaleV (c : ℝ) : (P × E × E) →L[ℝ] (P × E × E) :=
  (ContinuousLinearMap.fst ℝ P (E × E)).prod
    (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ P (E × E))).prod
      (c • (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ P (E × E))))

omit [FiniteDimensional ℝ E] in
theorem scaleV_apply (c : ℝ) (z : P × E × E) : scaleV c z = (z.1, z.2.1, c • z.2.2) := rfl

omit [FiniteDimensional ℝ E] in
/-- The geodesic field is equivariant: `c • field (z) ↦ field (scaleV c z)`. -/
theorem scaleV_field (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (z : P × E × E) :
    scaleV c (c • field G z) = field G (scaleV c z) := by
  obtain ⟨s, x, v⟩ := z
  simp only [scaleV_apply, field, Prod.smul_mk, smul_zero, accel_smul, smul_smul]
  congr 3
  ring

/-- **Rescaling of the geodesic flow.** For a local flow `α` of the geodesic field on
`B(z₀, r) × (-ε, ε)` and `|c| ≤ 1`, `α (s, x, c v) t = scaleV c (α (s, x, v) (c t))`. -/
theorem flow_scale {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : IsCoordMetricOn Ω G) {z₀ : P × E × E} {r ε : ℝ} {α : P × E × E → ℝ → P × E × E}
    (hα : ∀ x ∈ Metric.ball z₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
      α x t ∈ {z : P × E × E | (z.1, z.2.1) ∈ Ω} ∧ HasDerivAt (α x) (field G (α x t)) t)
    (hε : 0 < ε) {u : P × E × E} (hu : u ∈ Metric.ball z₀ r) {c : ℝ} (hc : |c| ≤ 1)
    (hcu : scaleV c u ∈ Metric.ball z₀ r) :
    EqOn (α (scaleV c u)) (fun t => scaleV c (α u (c * t))) (Ioo (-ε) ε) := by
  have hU : IsOpen {z : P × E × E | (z.1, z.2.1) ∈ Ω} := hΩ.preimage (by fun_prop)
  have hct : ∀ t ∈ Ioo (-ε) ε, c * t ∈ Ioo (-ε) ε := by
    intro t ht
    have h1 : |c * t| < ε := by
      rw [abs_mul]
      calc |c| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hc (abs_nonneg t)
        _ < ε := by rw [one_mul]; exact abs_lt.2 ⟨ht.1, ht.2⟩
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine eqOn_Ioo_of_contDiffOn hU ((field_contDiffOn hΩ hG).of_le (by simp)) h0
    (fun t ht => ⟨((hα _ hcu).2 t ht).2, ((hα _ hcu).2 t ht).1⟩) ?_ ?_
  · intro t ht
    have hd := ((hα u hu).2 (c * t) (hct t ht)).2
    have hd' : HasDerivAt (fun t => α u (c * t)) (c • field G (α u (c * t))) t := by
      have := hd.scomp t ((hasDerivAt_id t).const_mul c)
      simpa [Function.comp_def] using this
    refine ⟨?_, ?_⟩
    · have := (scaleV c).hasFDerivAt.comp_hasDerivAt t hd'
      rw [← scaleV_field]
      exact this
    · have hm := ((hα u hu).2 (c * t) (hct t ht)).1
      exact hm
  · rw [(hα _ hcu).1]
    simp only [mul_zero, (hα u hu).1]

omit [FiniteDimensional ℝ E] in
/-- The space derivative of a slice of `G` is `dxG`. -/
theorem fderiv_slice {Ω : Set (P × E)} (hΩ : IsOpen Ω) {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G Ω) {s : P} {x : E} (hx : (s, x) ∈ Ω) :
    fderiv ℝ (fun x => G (s, x)) x = dxG G (s, x) := by
  have hd : HasFDerivAt G (fderiv ℝ G (s, x)) (s, x) :=
    ((hG.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun x : E => (s, x)) (ContinuousLinearMap.inr ℝ P E) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  exact (hd.comp x hi).fderiv

end CoordFamilyExp

open CoordFamilyExp in
/-- **`CoordFamilyExpStatement` holds**: the family exponential map, from the smooth local flow
of the geodesic field `(s, x, v) ↦ (0, v, A (s, x, v))` (`flowSmoothDependenceFD`). -/
theorem coordFamilyExp : CoordFamilyExpStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  set U := {z : P × E × E | (z.1, z.2.1) ∈ Ω} with hU_def
  have hU : IsOpen U := hΩ.preimage (by fun_prop)
  set z₀ : P × E × E := (q₀.1, q₀.2, 0)
  have hz₀ : z₀ ∈ U := hq₀
  obtain ⟨r, hr, ε, hε, α, hα, hαs⟩ :=
    RicciFlow.Analysis.ODE.flowSmoothDependenceFD (P × E × E) (field G) U hU
      (field_contDiffOn hΩ hG) z₀ hz₀
  set τ : ℝ := ε / 2 with hτ_def
  have hτ : 0 < τ := by positivity
  have hτε : τ < ε := by linarith
  set ρ : ℝ := min r (r * τ) with hρ_def
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρrτ : ρ ≤ r * τ := min_le_right _ _
  let ι : P × E × E → P × E × E := fun z => (z.1, z.2.1, τ⁻¹ • z.2.2)
  set Exp : P × E × E → E := fun z => (α (ι z) τ).2.1 with hExp_def
  have hιmem : ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
      ι (s, p, w) ∈ Metric.ball z₀ r := by
    intro s hs p hp w hw
    rw [Metric.mem_ball] at hs hp hw ⊢
    simp only [ι, z₀, Prod.dist_eq, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hτ] at hw ⊢
    have hw' : τ⁻¹ * ‖w‖ < r := by
      rw [inv_mul_lt_iff₀ hτ]; linarith
    exact max_lt (hs.trans_le hρr) (max_lt (hp.trans_le hρr) hw')
  have hτI : ∀ t ∈ Icc (0 : ℝ) 1, τ * t ∈ Ioo (-ε) ε := by
    intro t ht
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  -- the `s`-component is constant along the flow
  have hfst : ∀ u ∈ Metric.ball z₀ r, ∀ t ∈ Ioo (-ε) ε, (α u t).1 = u.1 := by
    intro u hu t ht
    have hd : ∀ t' ∈ Ioo (-ε) ε, HasDerivAt (fun t => (α u t).1) 0 t' := by
      intro t' ht'
      have := (ContinuousLinearMap.fst ℝ P (E × E)).hasFDerivAt.comp_hasDerivAt t'
        ((hα u hu).2 t' ht').2
      simpa [field, Function.comp_def] using this
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t' ht' => (hd t' ht').differentiableAt.differentiableWithinAt)
      (fun t' ht' => (hd t' ht').deriv) ht ⟨by linarith, hε⟩
    rw [h, (hα u hu).1]
  have hιs : ∀ z : P × E × E, ι z = (z.1, z.2.1, τ⁻¹ • z.2.2) := fun z => rfl
  have hExpS : ContDiffOn ℝ ∞ Exp
      (Metric.ball q₀.1 ρ ×ˢ Metric.ball q₀.2 ρ ×ˢ Metric.ball 0 ρ) := by
    have hι : ContDiff ℝ ∞ fun z : P × E × E => (ι z, τ) := by
      simp only [ι]; fun_prop
    have hmaps : MapsTo (fun z : P × E × E => (ι z, τ))
        (Metric.ball q₀.1 ρ ×ˢ Metric.ball q₀.2 ρ ×ˢ Metric.ball 0 ρ)
        (Metric.ball z₀ r ×ˢ Ioo (-ε) ε) := by
      rintro ⟨s, p, w⟩ ⟨hs, hp, hw⟩
      exact ⟨hιmem s hs p hp w hw, by linarith, hτε⟩
    exact (contDiff_fst.comp contDiff_snd).comp_contDiffOn (hαs.comp hι.contDiffOn hmaps)
  refine ⟨ρ, hρ, Exp, hExpS, fun s hs p hp => ⟨?_, ?_, fun w hw => ?_⟩⟩
  · -- `Exp (s, p, 0) = p`
    have hu := hιmem s hs p hp 0 (Metric.mem_ball_self hρ)
    have h := flow_scale hΩ hG hα hε hu (c := 0) (by simp) (by
      simpa [scaleV_apply, ι] using hu) ⟨by linarith, hτε⟩
    have he : scaleV 0 (ι (s, p, 0)) = ι (s, p, 0) := by simp [scaleV_apply, ι]
    simp only [he, zero_mul, (hα _ hu).1] at h
    simp only [Exp, h, ι]
  · -- `∂_w Exp (s, p, ·) (0) = id`
    set D := fderiv ℝ (fun w => Exp (s, p, w)) 0 with hD_def
    have hsmall : ∀ c : E, ‖c‖ < ρ → D c = c := by
      intro c hc
      have hcb : c ∈ Metric.ball (0 : E) ρ := mem_ball_zero_iff.2 hc
      set u := ι (s, p, c) with hu_def
      have hu : u ∈ Metric.ball z₀ r := hιmem s hs p hp c hcb
      have hev : (fun l : ℝ => Exp (s, p, l • c)) =ᶠ[𝓝 0]
          fun l : ℝ => (α u (l * τ)).2.1 := by
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
          (show (0 : ℝ) < 1 by norm_num)] with l hl
        have hl1 : |l| ≤ 1 := abs_le.2 ⟨hl.1.le, hl.2.le⟩
        have hlc : l • c ∈ Metric.ball (0 : E) ρ := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
          calc |l| * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hl1 (norm_nonneg c)
            _ < ρ := by rw [one_mul]; exact hc
        have hsu : scaleV l u = ι (s, p, l • c) := by
          simp only [hu_def, scaleV_apply, ι, smul_comm l τ⁻¹ c]
        have h := flow_scale hΩ hG hα hε hu hl1 (by rw [hsu]; exact hιmem s hs p hp _ hlc)
          ⟨by linarith, hτε⟩
        rw [hsu] at h
        simp only [Exp, h, scaleV_apply]
      have hd2 : HasDerivAt (fun l : ℝ => (α u (l * τ)).2.1) c 0 := by
        have h0 : (0 : ℝ) * τ ∈ Ioo (-ε) ε := by rw [zero_mul]; exact ⟨by linarith, hε⟩
        have h1 := ((hα u hu).2 _ h0).2.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const τ)
        have h2 := ((ContinuousLinearMap.fst ℝ E E).comp
          (ContinuousLinearMap.snd ℝ P (E × E))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        convert h2 using 1
        · funext l; rfl
        · rw [zero_mul, (hα u hu).1]
          simp [field, hu_def, ι, smul_smul, hτ.ne']
      have hx : (s, p, (0 : E)) ∈ Metric.ball q₀.1 ρ ×ˢ Metric.ball q₀.2 ρ ×ˢ
          Metric.ball (0 : E) ρ := ⟨hs, hp, Metric.mem_ball_self hρ⟩
      have hcd : ContDiffAt ℝ ∞ Exp (s, p, 0) := hExpS.contDiffAt
        ((Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds hx)
      have hExpd : HasFDerivAt (fun w => Exp (s, p, w)) D ((0 : ℝ) • c) := by
        rw [zero_smul]
        exact ((hcd.comp (0 : E) (by fun_prop : ContDiffAt ℝ ∞ (fun w : E => (s, p, w)) 0)
          ).differentiableAt (by simp)).hasFDerivAt
      have hl : HasDerivAt (fun l : ℝ => l • c) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
      have hd1 : HasDerivAt (fun l : ℝ => Exp (s, p, l • c)) (D c) 0 := by
        have := hExpd.comp_hasDerivAt (0 : ℝ) hl
        exact this
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    refine ContinuousLinearMap.ext fun c => ?_
    set k : ℝ := ρ / (2 * (‖c‖ + 1)) with hk_def
    have hk : 0 < k := by positivity
    have hkc : ‖k • c‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg hk.le, hk_def, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg c]
    have h := hsmall (k • c) hkc
    rw [map_smul] at h
    exact smul_right_injective E hk.ne' h
  · -- the geodesic
    have hu := hιmem s hs p hp w hw
    set u := ι (s, p, w) with hu_def
    refine ⟨fun t => (α u (τ * t)).2.1, fun t => τ • (α u (τ * t)).2.2, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hT := hτI t ht
      have hyU : α u (τ * t) ∈ U := ((hα u hu).2 _ hT).1
      have hy1 : (α u (τ * t)).1 = s := hfst u hu _ hT
      have hd : HasDerivAt (fun t => α u (τ * t)) (τ • field G (α u (τ * t))) t := by
        have := ((hα u hu).2 _ hT).2.scomp t ((hasDerivAt_id t).const_mul τ)
        simpa [Function.comp_def] using this
      have hyΩ : (s, (α u (τ * t)).2.1) ∈ Ω := by rw [← hy1]; exact hyU
      refine ⟨hyΩ, ?_, τ • τ • accel G (α u (τ * t)), ?_, ?_⟩
      · have := ((ContinuousLinearMap.fst ℝ E E).comp
          (ContinuousLinearMap.snd ℝ P (E × E))).hasFDerivAt.comp_hasDerivAt t hd
        simpa [field, Function.comp_def] using this.hasDerivWithinAt
      · have := ((ContinuousLinearMap.snd ℝ E E).comp
          (ContinuousLinearMap.snd ℝ P (E × E))).hasFDerivAt.comp_hasDerivAt t hd
        have h' : HasDerivAt (fun t => (α u (τ * t)).2.2) (τ • accel G (α u (τ * t))) t := by
          simpa [field, Function.comp_def] using this
        exact (h'.const_smul τ).hasDerivWithinAt
      · intro z
        have hyeq : α u (τ * t) = (s, (α u (τ * t)).2.1, (α u (τ * t)).2.2) :=
          Prod.ext hy1 rfl
        have hacc : τ • τ • accel G (α u (τ * t)) =
            accel G (s, (α u (τ * t)).2.1, τ • (α u (τ * t)).2.2) := by
          rw [accel_smul, ← hyeq, smul_smul, sq]
        beta_reduce
        rw [hacc, fderiv_slice hΩ hG.1 hyΩ]
        exact accel_spec hG (z := (s, (α u (τ * t)).2.1, τ • (α u (τ * t)).2.2)) hyΩ z
    · change (α u (τ * 0)).2.1 = p
      rw [mul_zero, (hα u hu).1]
    · change τ • (α u (τ * 0)).2.2 = w
      rw [mul_zero, (hα u hu).1]
      simp [hu_def, ι, smul_smul, hτ.ne']
    · change (α u (τ * 1)).2.1 = Exp (s, p, w)
      rw [mul_one]

/-- **`CoordDistSqSmoothStatement` (the child of G1) over its one remaining child**, minimising
short geodesics `CoordGeodesicMinimizingStatement`; the family exponential map is
`coordFamilyExp`. -/
theorem coordDistSqSmooth_of_children (ha : CoordGeodesicMinimizingStatement) :
    CoordDistSqSmoothStatement :=
  coordDistSqSmooth_of_exp_of_minimizing coordFamilyExp ha

end RicciFlow.Analysis.Manifold
