/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqInv
import DifferentialGeometry.Analysis.ODE.Regularity.CInfinityConvergence

/-! # The geodesic field of a converging sequence of coordinate metrics

* `field_mapCInf`: if `G n → Ginf` in `C^∞` on compacta of `Ω₀`, all metrics on `Ω₀`, the
  geodesic fields `CoordFamilyExp.field (G n)` converge in `C^∞` on compacta of
  `{(s, x, v) | (s, x) ∈ Ω₀}` (the field is a fixed smooth function of `(v, G, ∂_x G)`).
* `eventually_isCoordMetricOn`: on a relatively compact `Ω₀` with `closure Ω₀ ⊆ Ω`, the `G k` are
  eventually metrics.
* `isCoordGeodesic_of_integralCurve`, `integralCurve_of_isCoordGeodesic`: integral curves of the
  field in the good region are geodesics in the slice, and conversely;
  `endpoint_eq_of_isCoordGeodesic` (uniqueness).
* `flowEnd_contDiffOn`, `flowEnd_mapCInf`: the time-`1` maps of the integral curves are `C^∞`
  and converge in `C^∞` (`ode_slice_right_on`, `MapCInfConvergenceOnCompacts.ode_solutionAt`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

open CoordFamilyExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Euler–Lagrange covector as a function of `(v, D)`, `D = ∂_x G`. -/
def elCov (u : E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ u.1).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u.1).comp u.2)) - u.2 u.1 u.1

omit [FiniteDimensional ℝ E] in
theorem contDiff_elCov : ContDiff ℝ ∞ (elCov (E := E)) := by
  have hv : ContDiff ℝ ∞ fun u : E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) => u.1 := contDiff_fst
  have hD : ContDiff ℝ ∞ fun u : E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) => u.2 := contDiff_snd
  have ha1 := (ContinuousLinearMap.apply ℝ ℝ (E := E)).contDiff.comp hv
  have ha2 := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).contDiff.comp hv
  exact ((ha1.clm_comp (ha2.clm_comp hD)).const_smul _).sub ((hD.clm_apply hv).clm_apply hv)

/-- The geodesic field as a function of `(v, G, D)`. -/
def fieldOf (u : E × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) : ℝ × E × E :=
  (0, u.1, ContinuousLinearMap.inverse u.2.1 (elCov (u.1, u.2.2)))

/-- The open set of `(v, G, D)` with `G` invertible. -/
def fieldDom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) :=
  univ ×ˢ range ((↑) : (E ≃L[ℝ] (E →L[ℝ] ℝ)) → E →L[ℝ] E →L[ℝ] ℝ) ×ˢ univ

theorem isOpen_fieldDom : IsOpen (fieldDom E) :=
  isOpen_univ.prod (ContinuousLinearEquiv.isOpen.prod isOpen_univ)

theorem contDiffOn_fieldOf : ContDiffOn ℝ ∞ (fieldOf (E := E)) (fieldDom E) := by
  intro u hu
  obtain ⟨e, he⟩ := hu.2.1
  have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at h1
  have hG : ContDiff ℝ ∞ fun u : E × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) =>
      u.2.1 := by fun_prop
  have hvD : ContDiff ℝ ∞ fun u : E × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) =>
      (u.1, u.2.2) := by fun_prop
  have hinv := h1.comp u hG.contDiffAt
  have hL := (contDiff_elCov (E := E)).comp hvD
  exact (contDiffAt_const.prodMk (contDiff_fst.contDiffAt.prodMk
    (hinv.clm_apply hL.contDiffAt))).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
theorem field_eq_fieldOf (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E × E) :
    field G z = fieldOf (z.2.2, G (z.1, z.2.1), dxG G (z.1, z.2.1)) := rfl

/-- **Convergence of the geodesic fields.** -/
theorem field_mapCInf {Ω₀ : Set (ℝ × E)} (hΩ₀ : IsOpen Ω₀)
    {G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ∀ n, IsCoordMetricOn Ω₀ (G n)) (hGinf : IsCoordMetricOn Ω₀ Ginf)
    (hconv : MapCInfConvergenceOnCompacts Ω₀ G Ginf) :
    MapCInfConvergenceOnCompacts {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀}
      (fun n => field (G n)) (field Ginf) := by
  have hU : IsOpen {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀} := hΩ₀.preimage (by fun_prop)
  have hπ : ContDiff ℝ ∞ fun z : ℝ × E × E => (z.1, z.2.1) := by fun_prop
  have hmapπ : MapsTo (fun z : ℝ × E × E => (z.1, z.2.1)) {z | (z.1, z.2.1) ∈ Ω₀} Ω₀ :=
    fun z hz => hz
  have hA := hconv.precomp hU hΩ₀ hπ.contDiffOn hmapπ (fun n => (hG n).1) hGinf.1
  have hdc : ∀ n, ContDiffOn ℝ ∞ (fun q => fderiv ℝ (G n) q) Ω₀ := fun n =>
    (hG n).1.fderiv_of_isOpen hΩ₀ (by simp)
  have hdcinf : ContDiffOn ℝ ∞ (fun q => fderiv ℝ Ginf q) Ω₀ :=
    hGinf.1.fderiv_of_isOpen hΩ₀ (by simp)
  have hD0 := (hconv.fderivOn hΩ₀ (fun n => (hG n).1) hGinf.1).precomp hU hΩ₀ hπ.contDiffOn
    hmapπ hdc hdcinf
  have hdcπ : ∀ n, ContDiffOn ℝ ∞ (fun z : ℝ × E × E => fderiv ℝ (G n) (z.1, z.2.1))
      {z | (z.1, z.2.1) ∈ Ω₀} := fun n => (hdc n).comp hπ.contDiffOn hmapπ
  have hdcπinf : ContDiffOn ℝ ∞ (fun z : ℝ × E × E => fderiv ℝ Ginf (z.1, z.2.1))
      {z | (z.1, z.2.1) ∈ Ω₀} := hdcinf.comp hπ.contDiffOn hmapπ
  have hD := mapCInfConvergence_clm hU
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)) hD0 hdcπ hdcπinf
  have hAc : ∀ n, ContDiffOn ℝ ∞ (fun z : ℝ × E × E => G n (z.1, z.2.1))
      {z | (z.1, z.2.1) ∈ Ω₀} := fun n => (hG n).1.comp hπ.contDiffOn hmapπ
  have hAcinf : ContDiffOn ℝ ∞ (fun z : ℝ × E × E => Ginf (z.1, z.2.1))
      {z | (z.1, z.2.1) ∈ Ω₀} := hGinf.1.comp hπ.contDiffOn hmapπ
  have hL : ContDiff ℝ ∞ ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)) := ContinuousLinearMap.contDiff _
  have hDc : ∀ n, ContDiffOn ℝ ∞ (fun z : ℝ × E × E =>
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ E)) (fderiv ℝ (G n) (z.1, z.2.1)))
      {z | (z.1, z.2.1) ∈ Ω₀} := fun n => hL.comp_contDiffOn (hdcπ n)
  have hDcinf : ContDiffOn ℝ ∞ (fun z : ℝ × E × E =>
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ E)) (fderiv ℝ Ginf (z.1, z.2.1)))
      {z | (z.1, z.2.1) ∈ Ω₀} := hL.comp_contDiffOn hdcπinf
  have hv : ContDiff ℝ ∞ fun z : ℝ × E × E => z.2.2 := by fun_prop
  have hAD := mapCInfConvergence_prodMk hU hA hD hAc hAcinf hDc hDcinf
  have hΦ := mapCInfConvergence_prodMk hU (mapCInfConvergence_const (fun z : ℝ × E × E => z.2.2))
    hAD (fun _ => hv.contDiffOn) hv.contDiffOn (fun n => (hAc n).prodMk (hDc n))
    (hAcinf.prodMk hDcinf)
  have hmem : ∀ (H : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ), IsCoordMetricOn Ω₀ H →
      ∀ z ∈ {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀},
        H (z.1, z.2.1) ∈ range ((↑) : (E ≃L[ℝ] (E →L[ℝ] ℝ)) → E →L[ℝ] E →L[ℝ] ℝ) := by
    intro H hH z hz
    obtain ⟨e, he⟩ := exists_equiv_of_posDef _ (hH.2.2 _ hz)
    exact ⟨e, he⟩
  have hfin := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hU isOpen_fieldDom hΦ
    (mapCInfConvergence_const fieldOf) (fun n => hv.contDiffOn.prodMk ((hAc n).prodMk (hDc n)))
    (hv.contDiffOn.prodMk (hAcinf.prodMk hDcinf)) (fun _ => contDiffOn_fieldOf)
    contDiffOn_fieldOf (fun z hz => ⟨trivial, hmem Ginf hGinf z hz, trivial⟩)
    (fun n z hz => ⟨trivial, hmem (G n) (hG n) z hz, trivial⟩)
  exact hfin.congr hU (fun n z _ => field_eq_fieldOf (G n) z) (fun z _ => field_eq_fieldOf Ginf z)

/-- **Eventually metrics.** On a relatively compact `Ω₀` with `closure Ω₀ ⊆ Ω`, the `G k` are
eventually coordinate metrics. -/
theorem eventually_isCoordMetricOn {Ω : Set (ℝ × E)} {G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    {Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} (hGinf : IsCoordMetricOn Ω Ginf)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) (hsym : ∀ k q (v w : E), G k q v w = G k q w v)
    {Ω₀ : Set (ℝ × E)} (hcpt : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω) :
    ∀ᶠ k in atTop, IsCoordMetricOn Ω₀ (G k) := by
  obtain ⟨c, hc, C, _, hcoer⟩ :=
    eventually_coercive_of_conv hGinf.1.continuousOn hGinf.2.2 hconv hcpt hsub
  filter_upwards [hGs _ hsub hcpt, hcoer] with k hk hk2
  refine ⟨fun q hq => (hk q (subset_closure hq)).contDiffWithinAt,
    fun q _ v w => hsym k q v w, fun q hq v hv => ?_⟩
  exact lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.2 hv) 2))
    (hk2 q (subset_closure hq) v).1

omit [FiniteDimensional ℝ E] in
/-- The `s`-component of an integral curve of the geodesic field is constant. -/
theorem fst_const_of_integralCurve {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ → ℝ × E × E}
    (hc : IsIntegralCurveOn c (fun _ => field G) (Icc 0 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = (c 0).1 := by
  intro t ht
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => (c t).1) (0 : ℝ) (Icc 0 1) x := by
    intro x hx
    have := (ContinuousLinearMap.fst ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivWithinAt x (hc x hx)
    simpa [field, Function.comp_def] using this
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : ℝ)) (C := 0) hd
    (fun _ _ => by simp) t ht
  have h0 : ‖(c t).1 - (c 0).1‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **Integral curves are geodesics.** An integral curve of the geodesic field of a metric on
`Ω₀ ⊆ Ω`, staying over `Ω₀`, is a geodesic of the slice. -/
theorem isCoordGeodesic_of_integralCurve {Ω₀ Ω : Set (ℝ × E)} (hΩ₀ : IsOpen Ω₀) (hsub : Ω₀ ⊆ Ω)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} (hG : IsCoordMetricOn Ω₀ G) {c : ℝ → ℝ × E × E}
    (hc : IsIntegralCurveOn c (fun _ => field G) (Icc 0 1))
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, ((c t).1, (c t).2.1) ∈ Ω₀) :
    IsCoordGeodesic {x | ((c 0).1, x) ∈ Ω} (fun x => G ((c 0).1, x)) (fun t => (c t).2.1)
      (fun t => (c t).2.2) := by
  intro t ht
  have h1 := fst_const_of_integralCurve hc t ht
  have hyΩ₀ : ((c 0).1, (c t).2.1) ∈ Ω₀ := by rw [← h1]; exact hstay t ht
  have hd := hc t ht
  refine ⟨hsub hyΩ₀, ?_, accel G (c t), ?_, ?_⟩
  · have := ((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.snd ℝ ℝ (E × E))).hasFDerivAt.comp_hasDerivWithinAt t hd
    simpa [field, Function.comp_def] using this
  · have := ((ContinuousLinearMap.snd ℝ E E).comp
      (ContinuousLinearMap.snd ℝ ℝ (E × E))).hasFDerivAt.comp_hasDerivWithinAt t hd
    simpa [field, Function.comp_def] using this
  · intro z
    have hyeq : c t = ((c 0).1, (c t).2.1, (c t).2.2) := Prod.ext h1 rfl
    have hacc : accel G (c t) = accel G ((c 0).1, (c t).2.1, (c t).2.2) :=
      congrArg (accel G) hyeq
    beta_reduce
    rw [hacc, fderiv_slice hΩ₀ hG.1 hyΩ₀]
    exact accel_spec hG (z := ((c 0).1, (c t).2.1, (c t).2.2)) hyΩ₀ z

/-- **Geodesics are integral curves.** -/
theorem integralCurve_of_isCoordGeodesic {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} (hG : IsCoordMetricOn Ω G) {s : ℝ} {γ γ' : ℝ → E}
    (h : IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G (s, x)) γ γ') :
    IsIntegralCurveOn (fun t => (s, γ t, γ' t)) (fun _ => field G) (Icc 0 1) := by
  intro t ht
  obtain ⟨hmem, hγd, a, had, hel⟩ := h t ht
  have hmem' : (s, γ t) ∈ Ω := hmem
  have hsp : ∀ w, dxG G (s, γ t) (γ' t) (γ' t) w + G (s, γ t) (accel G (s, γ t, γ' t)) w =
      (1 / 2 : ℝ) * dxG G (s, γ t) w (γ' t) (γ' t) := fun w =>
    accel_spec hG (z := (s, γ t, γ' t)) hmem' w
  have hel' : ∀ w, dxG G (s, γ t) (γ' t) (γ' t) w + G (s, γ t) a w =
      (1 / 2 : ℝ) * dxG G (s, γ t) w (γ' t) (γ' t) := by
    intro w
    have := hel w
    rw [fderiv_slice hΩ hG.1 hmem'] at this
    exact this
  have ha : a = accel G (s, γ t, γ' t) := by
    by_contra hne
    have hpos := hG.2.2 _ hmem' (a - accel G (s, γ t, γ' t)) (sub_ne_zero.2 hne)
    have h1 := hel' (a - accel G (s, γ t, γ' t))
    have h2 := hsp (a - accel G (s, γ t, γ' t))
    rw [show G (s, γ t) (a - accel G (s, γ t, γ' t)) =
      G (s, γ t) a - G (s, γ t) (accel G (s, γ t, γ' t)) from map_sub _ _ _, sub_apply] at hpos
    linarith
  have hD : HasDerivWithinAt (fun t => (s, γ t, γ' t)) ((0 : ℝ), γ' t, a) (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ s).prodMk (hγd.prodMk had)
  rw [ha] at hD
  exact hD

/-- **Uniqueness.** A geodesic of the slice starting at the initial data of an integral curve of
the geodesic field (staying over `Ω`) ends at the end of that curve. -/
theorem endpoint_eq_of_isCoordGeodesic {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} (hG : IsCoordMetricOn Ω G) {c : ℝ → ℝ × E × E}
    (hc : IsIntegralCurveOn c (fun _ => field G) (Icc 0 1))
    (hcΩ : ∀ t ∈ Icc (0 : ℝ) 1, ((c t).1, (c t).2.1) ∈ Ω) {γ γ' : ℝ → E}
    (h : IsCoordGeodesic {x | ((c 0).1, x) ∈ Ω} (fun x => G ((c 0).1, x)) γ γ')
    (h0 : γ 0 = (c 0).2.1) (h0' : γ' 0 = (c 0).2.2) : γ 1 = (c 1).2.1 := by
  have hU : IsOpen {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω} := hΩ.preimage (by fun_prop)
  have hint := integralCurve_of_isCoordGeodesic hΩ hG h
  have heq := DifferentialGeometry.Analysis.ODE.Flow.orbit_unique_Icc_on hU
    (field_contDiffOn hΩ hG) hint hc (fun t ht => (h t ht).1) (fun t ht => hcΩ t ht)
    (by rw [h0, h0'])
  exact congrArg (fun z : ℝ × E × E => z.2.1) (heq (right_mem_Icc.2 zero_le_one))

/-- The time-`1` map of a family of integral curves staying in the good region is `C^∞`. -/
theorem flowEnd_contDiffOn {Ω₀ : Set (ℝ × E)} (hΩ₀ : IsOpen Ω₀)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} (hG : IsCoordMetricOn Ω₀ G) {A : Set (ℝ × E × E)}
    (hA : IsOpen A) {c : ℝ × E × E → ℝ → ℝ × E × E}
    (hc : ∀ z ∈ A, c z 0 = z ∧ IsIntegralCurveOn (c z) (fun _ => field G) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((c z t).1, (c z t).2.1) ∈ Ω₀) :
    ContDiffOn ℝ ∞ (fun z => c z 1) A := by
  have hU : IsOpen {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀} := hΩ₀.preimage (by fun_prop)
  have hv : ContDiffOn ℝ ∞ (Function.uncurry fun (_ : ℝ) => field G)
      (univ ×ˢ {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀}) :=
    (field_contDiffOn hΩ₀ hG).comp contDiffOn_snd (fun q hq => hq.2)
  exact DifferentialGeometry.Analysis.ODE.Flow.ode_slice_right_on isOpen_univ hU hv hA
    (subset_univ _) contDiffOn_id (fun z hz => ⟨(hc z hz).1, (hc z hz).2.1⟩)
    (fun z hz t ht => (hc z hz).2.2 t ht) 1 (right_mem_Icc.2 zero_le_one)

/-- **Convergence of the time-`1` maps.** -/
theorem flowEnd_mapCInf {Ω₀ : Set (ℝ × E)} (hΩ₀ : IsOpen Ω₀)
    {G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ∀ n, IsCoordMetricOn Ω₀ (G n)) (hGinf : IsCoordMetricOn Ω₀ Ginf)
    (hconv : MapCInfConvergenceOnCompacts Ω₀ G Ginf) {A : Set (ℝ × E × E)} (hA : IsOpen A)
    {c : ℕ → ℝ × E × E → ℝ → ℝ × E × E} {cinf : ℝ × E × E → ℝ → ℝ × E × E}
    (hc : ∀ n, ∀ z ∈ A, c n z 0 = z ∧ IsIntegralCurveOn (c n z) (fun _ => field (G n)) (Icc 0 1))
    (hcinf : ∀ z ∈ A, cinf z 0 = z ∧ IsIntegralCurveOn (cinf z) (fun _ => field Ginf) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((cinf z t).1, (cinf z t).2.1) ∈ Ω₀) :
    MapCInfConvergenceOnCompacts A (fun n z => c n z 1) (fun z => cinf z 1) := by
  have hU : IsOpen {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀} := hΩ₀.preimage (by fun_prop)
  have hvc : ∀ n, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × E × E) => field (G n) q.2)
      (univ ×ˢ {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀}) := fun n =>
    (field_contDiffOn hΩ₀ (hG n)).comp contDiffOn_snd (fun q hq => hq.2)
  have hvcinf : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × E × E) => field Ginf q.2)
      (univ ×ˢ {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀}) :=
    (field_contDiffOn hΩ₀ hGinf).comp contDiffOn_snd (fun q hq => hq.2)
  have hvconv : MapCInfConvergenceOnCompacts (univ ×ˢ {z : ℝ × E × E | (z.1, z.2.1) ∈ Ω₀})
      (fun n (q : ℝ × (ℝ × E × E)) => field (G n) q.2)
      (fun q : ℝ × (ℝ × E × E) => field Ginf q.2) :=
    (field_mapCInf hΩ₀ hG hGinf hconv).precomp (isOpen_univ.prod hU) hU contDiffOn_snd
      (fun q hq => hq.2) (fun n => field_contDiffOn hΩ₀ (hG n)) (field_contDiffOn hΩ₀ hGinf)
  exact MapCInfConvergenceOnCompacts.ode_solutionAt (v := fun n _ => field (G n))
    (vInf := fun _ => field Ginf) (a := fun _ => id) (aInf := id) hA isOpen_univ hU
    zero_le_one (subset_univ _) hvc hvcinf hvconv (fun _ => contDiffOn_id) contDiffOn_id
    (mapCInfConvergence_const id) (fun n z hz => hc n z hz)
    (fun z hz => ⟨(hcinf z hz).1, (hcinf z hz).2.1⟩) (fun z hz t ht => (hcinf z hz).2.2 t ht)

end RicciFlow.Analysis.Manifold
