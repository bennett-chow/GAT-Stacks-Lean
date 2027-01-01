/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TransportFieldLeaves
import RicciFlow.Analysis.Manifold.TimeDependentFlowSmoothFD

/-! # (T-G-E): transport by the method of characteristics (J743)

Generic leaf `TimeDepTransportCharacteristicStatement` (`Thm1569TransportFieldLeaves.lean`),
proved here, which closes (K-W-T) `Thm1569ReproducedTransportExistsStatement` through J728's
`thm1569ReproducedTransportExists_of_characteristic`.

* `contMDiffOn_neg_timeDepField`: `-V` is jointly smooth wherever `V` is.
* `timeDepIntegralCurve_eqOn_of_contMDiffOn`: localized uniqueness of time-dependent integral
  curves; the field need only be smooth on `O₀ × M` and the time interval lies in `O₀` (the
  global `timeDependent_integralCurve_eqOn` needs smoothness on all of `ℝ × M`).
* `timeDepTransportCharacteristic`: `W(σ, p) = v(β(s₀))` for any characteristic `β` of `-V`
  through `(σ, p)` defined on an open interval containing `σ` and `s₀` (well defined by
  uniqueness), `0` if there is none. Near `{s₀} × supp v` finitely many jointly smooth flow boxes
  of `-V` (`exists_smooth_timeDependent_localFlow_fd`) express `W` as `v ∘ (flow back to s₀)`; off
  the compact image `A` of these boxes `W` vanishes.
* `thm1569ReproducedTransportExists`: (K-W-T), closed.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport` (direct import), `Thm1569TensorStatement`,
`pointedNashBasicProperties_on_interval`, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`, spine box, `d_s|ℛ = d_g` or time-shift
invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle
open RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Negating a time-dependent field preserves joint smoothness.** -/
theorem contMDiffOn_neg_timeDepField {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {V : ℝ → (x : M) → TangentSpace (𝓡 d) x} {S : Set (ℝ × M)}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle (𝓡 d) M)) S) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, -V z.1 z.2⟩ : TangentBundle (𝓡 d) M)) S := by
  intro z hz
  have h := hV z hz
  rw [Bundle.contMDiffWithinAt_totalSpace] at h ⊢
  refine ⟨h.1, h.2.neg.congr_of_eventuallyEq ?_ ?_⟩
  · have hb : (fun w : ℝ × M => w.2) ⁻¹'
        (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) z.2).baseSet ∈
          𝓝[S] z :=
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))
          z.2).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)))
    filter_upwards [hb] with w hw
    exact ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) z.2).linear ℝ
      hw).map_neg _
  · exact ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) z.2).linear ℝ
      (mem_baseSet_trivializationAt _ _ _)).map_neg _

/-- **Localized uniqueness of time-dependent integral curves.** If `(s, x) ↦ X s x` is jointly
smooth on `O₀ × M` (`O₀` open) and `Ioo a b ⊆ O₀`, two solutions of `β' = X s (β s)` on
`(a, b)` that agree at one time agree on `(a, b)`. -/
theorem timeDepIntegralCurve_eqOn_of_contMDiffOn {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    {X : ℝ → (x : M) → TangentSpace (𝓡 d) x} {O₀ : Set ℝ} (hO₀ : IsOpen O₀)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (O₀ ×ˢ univ))
    {a b σ : ℝ} (hab : Ioo a b ⊆ O₀) (hσ : σ ∈ Ioo a b) {β₁ β₂ : ℝ → M}
    (h₁ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β₁ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β₁ s))))
    (h₂ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β₂ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β₂ s))))
    (h : β₁ σ = β₂ σ) : EqOn β₁ β₂ (Ioo a b) := by
  have hlift : ∀ β : ℝ → M, (∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s)))) →
      IsMIntegralCurveOn (fun s => (s, β s)) (timeDependentSuspension X) (Ioo a b) := by
    intro β hβ s hs
    refine (((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hβ s hs)).congr_mfderiv ?_)
      |>.hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring (Prod.ext ?_ ?_)
    · change (1 : ℝ) = (1 : ℝ) • (1 : ℝ)
      rw [one_smul]
    · rfl
  have hγ := hlift β₁ h₁
  have hγ' := hlift β₂ h₂
  have hsusp : ∀ t ∈ Ioo a b, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)).tangent 1
      (fun z : ℝ × M => (⟨z, timeDependentSuspension X z⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 d)) (ℝ × M))) (t, β₁ t) := by
    intro t ht
    have hm : (t, β₁ t) ∈ O₀ ×ˢ (univ : Set M) := ⟨hab ht, mem_univ _⟩
    exact contMDiffAt_timeDependentSuspension
      (((hX _ hm).contMDiffAt ((hO₀.prod isOpen_univ).mem_nhds hm)).of_le (by norm_num))
  set γ : ℝ → ℝ × M := fun s => (s, β₁ s) with hγdef
  set γ' : ℝ → ℝ × M := fun s => (s, β₂ s) with hγ'def
  suffices hsub : Ioo a b ⊆ {t | γ t = γ' t} ∩ Ioo a b from
    fun t ht => congrArg Prod.snd (hsub ht).1
  set s := {t | γ t = γ' t} ∩ Ioo a b with hs
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := s) _
    ⟨σ, ⟨hσ, ⟨by simp [γ, γ', h], hσ⟩⟩⟩
  · rw [hs, inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      exact ContinuousAt.comp (g := γ)
        (hγ.continuousWithinAt ht |>.continuousAt (Ioo_mem_nhds ht.1 ht.2))
        continuousAt_subtype_val
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      exact ContinuousAt.comp (g := γ')
        (hγ'.continuousWithinAt ht |>.continuousAt (Ioo_mem_nhds ht.1 ht.2))
        continuousAt_subtype_val
  · rw [isOpen_iff_mem_nhds]
    intro t₁ ht₁
    have hmem := Ioo_mem_nhds ht₁.2.1 ht₁.2.2
    have heq : γ =ᶠ[𝓝 t₁] γ' := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hsusp t₁ ht₁.2) (hγ.isMIntegralCurveAt hmem) (hγ'.isMIntegralCurveAt hmem) ht₁.1
    apply (heq.and hmem).mono
    exact fun _ ht ↦ ht

/-- Replace the velocity in a `smulRight` derivative by an equal vector. -/
theorem hasMFDerivAt_smulRight_congr {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {β : ℝ → M} {τ : ℝ}
    {u w : EuclideanSpace ℝ (Fin d)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β τ ((1 : ℝ →L[ℝ] ℝ).smulRight u)) (hu : u = w) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β τ ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
  hu ▸ h

/-- **Leaf (T-G-E), proved: transport by the method of characteristics.** -/
theorem timeDepTransportCharacteristic : TimeDepTransportCharacteristicStatement.{u} := by
  intro d M _ _ _ _ V O₀ s₀ hO₀ hs₀ hV v hv hvc
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) M
  let X : ℝ → (x : M) → TangentSpace (𝓡 d) x := fun s x => -V s x
  have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (O₀ ×ˢ univ) :=
    contMDiffOn_neg_timeDepField hV
  have hOO : IsOpen (O₀ ×ˢ (univ : Set M)) := hO₀.prod isOpen_univ
  -- characteristics: integral curves of `X = -V` on an open interval inside `O₀`
  let IsChar : (ℝ → M) → ℝ → ℝ → Prop := fun β a b => Ioo a b ⊆ O₀ ∧
    ∀ τ ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β τ ((1 : ℝ →L[ℝ] ℝ).smulRight (X τ (β τ)))
  have huniq : ∀ (β₁ : ℝ → M) (a₁ b₁ : ℝ) (β₂ : ℝ → M) (a₂ b₂ σ τ : ℝ),
      IsChar β₁ a₁ b₁ → IsChar β₂ a₂ b₂ → σ ∈ Ioo a₁ b₁ → σ ∈ Ioo a₂ b₂ →
      τ ∈ Ioo a₁ b₁ → τ ∈ Ioo a₂ b₂ → β₁ σ = β₂ σ → β₁ τ = β₂ τ := by
    intro β₁ a₁ b₁ β₂ a₂ b₂ σ τ h₁ h₂ hσ₁ hσ₂ hτ₁ hτ₂ he
    have hin : ∀ x ∈ Ioo (max a₁ a₂) (min b₁ b₂), x ∈ Ioo a₁ b₁ ∧ x ∈ Ioo a₂ b₂ :=
      fun x hx => ⟨⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩,
        ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩⟩
    exact timeDepIntegralCurve_eqOn_of_contMDiffOn hO₀ hX (fun x hx => h₁.1 (hin x hx).1)
      ⟨max_lt hσ₁.1 hσ₂.1, lt_min hσ₁.2 hσ₂.2⟩ (fun s hs => h₁.2 s (hin s hs).1)
      (fun s hs => h₂.2 s (hin s hs).2) he ⟨max_lt hτ₁.1 hτ₂.1, lt_min hτ₁.2 hτ₂.2⟩
  -- the solution
  let CT : ℝ → M → Prop := fun σ p => ∃ β : ℝ → M, ∃ a b : ℝ,
    IsChar β a b ∧ σ ∈ Ioo a b ∧ s₀ ∈ Ioo a b ∧ β σ = p
  let W : ℝ → M → ℝ := fun σ p => if hc : CT σ p then v (hc.choose s₀) else 0
  have hKF : ∀ (β : ℝ → M) (a b σ : ℝ), IsChar β a b → σ ∈ Ioo a b → s₀ ∈ Ioo a b →
      W σ (β σ) = v (β s₀) := by
    intro β a b σ hβ hσ hs
    have hc : CT σ (β σ) := ⟨β, a, b, hβ, hσ, hs, rfl⟩
    change (if hc : CT σ (β σ) then v (hc.choose s₀) else 0) = v (β s₀)
    rw [dite_eq_left hc]
    obtain ⟨a', b', hβ', hσ', hs', he⟩ := hc.choose_spec
    exact congrArg v (huniq _ _ _ _ _ _ σ s₀ hβ' hβ hσ' hσ hs' hs he)
  have hW0 : ∀ σ p, ¬ CT σ p → W σ p = 0 := fun σ p hc => dite_eq_right hc
  -- flow lines are characteristics
  have hcurve : ∀ (𝒲 : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M),
      (∀ w ∈ 𝒲, ∀ t ∈ Ioo (-ε) ε, (w.1 + t, Φ w t) ∈ O₀ ×ˢ (univ : Set M) ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ w) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (w.1 + t) (Φ w t)))) →
      ∀ w ∈ 𝒲, IsChar (fun τ => Φ w (τ - w.1)) (w.1 - ε) (w.1 + ε) := by
    intro 𝒲 ε Φ hΦ w hw
    refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have ht : τ - w.1 ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h1 := (hΦ w hw _ ht).1.1
      rwa [add_sub_cancel] at h1
    · have ht : τ - w.1 ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h1 := (hΦ w hw _ ht).2
      rw [add_sub_cancel] at h1
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - w.1) τ
          (ContinuousLinearMap.id ℝ ℝ) := by
        exact hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id τ).sub_const w.1)
      exact (h1.comp τ h2).congr_mfderiv (ContinuousLinearMap.ext_ring rfl)
  -- local flow boxes of `X`
  have hloc : ∀ z ∈ O₀ ×ˢ (univ : Set M), ∃ 𝒲 : Set (ℝ × M), IsOpen 𝒲 ∧ z ∈ 𝒲 ∧
      ∃ ε > (0 : ℝ), ∃ Φ : ℝ × M → ℝ → M, (∀ w ∈ 𝒲, Φ w 0 = w.2) ∧
        (∀ w ∈ 𝒲, ∀ t ∈ Ioo (-ε) ε, (w.1 + t, Φ w t) ∈ O₀ ×ˢ (univ : Set M) ∧
          HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ w) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (w.1 + t) (Φ w t)))) ∧
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
          (fun w : (ℝ × M) × ℝ => Φ w.1 w.2) (𝒲 ×ˢ Ioo (-ε) ε) :=
    fun z hz => exists_smooth_timeDependent_localFlow_fd hOO hX hz
  have hbase : ∀ (𝒲 : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M), 0 < ε →
      (∀ w ∈ 𝒲, Φ w 0 = w.2) →
      (∀ w ∈ 𝒲, ∀ t ∈ Ioo (-ε) ε, (w.1 + t, Φ w t) ∈ O₀ ×ˢ (univ : Set M) ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ w) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (w.1 + t) (Φ w t)))) →
      ∀ w ∈ 𝒲, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ => Φ w (τ - w.1)) w.1
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-V w.1 w.2)) := by
    intro 𝒲 ε Φ hε hΦ0 hΦ w hw
    have h := (hcurve 𝒲 ε Φ hΦ w hw).2 w.1 ⟨by linarith, by linarith⟩
    refine hasMFDerivAt_smulRight_congr h ?_
    have e : Φ w (w.1 - w.1) = w.2 := by rw [sub_self, hΦ0 w hw]
    have key : ∀ x y : M, x = y → (X w.1 x : EuclideanSpace ℝ (Fin d)) = -V w.1 y := by
      rintro x y rfl
      rfl
    exact key _ _ e
  -- per-point flow boxes at `(s₀, q)` with a compact neighbourhood and a time bound
  have hpt : ∀ q : M, ∃ (𝒲 : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M) (C : Set M) (δ : ℝ),
      IsOpen 𝒲 ∧ 0 < ε ∧ (∀ w ∈ 𝒲, Φ w 0 = w.2) ∧
      (∀ w ∈ 𝒲, ∀ t ∈ Ioo (-ε) ε, (w.1 + t, Φ w t) ∈ O₀ ×ˢ (univ : Set M) ∧
          HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ w) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (w.1 + t) (Φ w t)))) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
          (fun w : (ℝ × M) × ℝ => Φ w.1 w.2) (𝒲 ×ˢ Ioo (-ε) ε) ∧
      IsCompact C ∧ C ∈ 𝓝 q ∧ 0 < δ ∧ δ < ε ∧ (∀ q' ∈ C, (s₀, q') ∈ 𝒲) ∧
      ∀ q' ∈ C, ∀ t ∈ Icc (-δ) δ, (s₀ + t, Φ (s₀, q') t) ∈ 𝒲 := by
    intro q
    obtain ⟨𝒲, h𝒲o, h𝒲, ε, hε, Φ, hΦ0, hΦ, hΦs⟩ := hloc (s₀, q) ⟨hs₀, mem_univ _⟩
    have hm : ((s₀, q), (0 : ℝ)) ∈ 𝒲 ×ˢ Ioo (-ε) ε := ⟨h𝒲, neg_lt_zero.2 hε, hε⟩
    have hF : ContinuousAt (fun y : M × ℝ => (s₀ + y.2, Φ (s₀, y.1) y.2)) (q, 0) := by
      refine (continuous_const.add continuous_snd).continuousAt.prodMk ?_
      have hc : ContinuousAt (fun w : (ℝ × M) × ℝ => Φ w.1 w.2) ((s₀, q), 0) :=
        hΦs.continuousOn.continuousAt ((h𝒲o.prod isOpen_Ioo).mem_nhds hm)
      exact ContinuousAt.comp (x := (q, (0 : ℝ))) (f := fun y : M × ℝ => ((s₀, y.1), y.2)) hc
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousAt
    have h0 : (s₀ + (0 : ℝ), Φ (s₀, q) 0) = (s₀, q) := by simp [hΦ0 _ h𝒲]
    have hpre : {y : M × ℝ | (s₀ + y.2, Φ (s₀, y.1) y.2) ∈ 𝒲} ∈ 𝓝 (q, (0 : ℝ)) := by
      refine hF.preimage_mem_nhds ?_
      change 𝒲 ∈ 𝓝 (s₀ + (0 : ℝ), Φ (s₀, q) 0)
      rw [h0]
      exact h𝒲o.mem_nhds h𝒲
    have hsl : {q' : M | (s₀, q') ∈ 𝒲} ∈ 𝓝 q :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (h𝒲o.mem_nhds h𝒲)
    obtain ⟨u, hu, v', hv', huv⟩ := mem_nhds_prod_iff.1 hpre
    obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 hv'
    obtain ⟨C, hCn, hCsub, hCc⟩ := local_compact_nhds (inter_mem hu hsl)
    refine ⟨𝒲, ε, Φ, C, min (r / 2) (ε / 2), h𝒲o, hε, hΦ0, hΦ, hΦs, hCc, hCn,
      lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith),
      fun q' hq' => (hCsub hq').2,
      fun q' hq' t ht => huv (show (q', t) ∈ u ×ˢ v' from ⟨(hCsub hq').1, hrv ?_⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (r / 2) (ε / 2)]
  choose 𝒲 ε Φ C δf h𝒲o hε hΦ0 hΦ hΦs hCc hCn hδf hδfε hC𝒲 hCΨ using hpt
  obtain ⟨t, -, hcov⟩ := (hvc : IsCompact (tsupport v)).elim_nhds_subcover C (fun q _ => hCn q)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hO₀ s₀ hs₀
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < δ₀ ∧ ∀ i ∈ t, x < δf i := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < δ₀ := nhdsWithin_le_nhds (Iio_mem_nhds hδ₀)
    have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i ∈ t, x < δf i :=
      (eventually_all_finset t).2 fun i _ => nhdsWithin_le_nhds (Iio_mem_nhds (hδf i))
    exact h1.and (h2.and h3)
  obtain ⟨δ, hδpos, hδ₀lt, hδlt⟩ := hev.exists
  have hδε : ∀ i ∈ t, δ < ε i := fun i hi => (hδlt i hi).trans (hδfε i)
  -- the compact set `A` swept out by the flow boxes from `{s₀} × C i` for `|t| ≤ δ`
  let Ψ : M → (ℝ × M) × ℝ → ℝ × M := fun i w => (w.1.1 + w.2, Φ i w.1 w.2)
  let A : Set (ℝ × M) := ⋃ i ∈ t, Ψ i '' (({s₀} ×ˢ C i) ×ˢ Icc (-δ) δ)
  have hAc : IsCompact A := by
    refine t.isCompact_biUnion fun i hi => ?_
    refine ((isCompact_singleton.prod (hCc i)).prod isCompact_Icc).image_of_continuousOn ?_
    have hsub : ({s₀} ×ˢ C i) ×ˢ Icc (-δ) δ ⊆ 𝒲 i ×ˢ Ioo (-ε i) (ε i) := by
      rintro ⟨⟨s, q⟩, r⟩ ⟨⟨hs, hq⟩, hr⟩
      have hs' : s = s₀ := hs
      refine ⟨?_, by linarith [hr.1, hδε i hi], by linarith [hr.2, hδε i hi]⟩
      rw [hs']
      exact hC𝒲 i q hq
    exact ((continuous_fst.comp continuous_fst).add continuous_snd).continuousOn.prodMk
      ((hΦs i).continuousOn.mono hsub)
  have hAgood : ∀ z ∈ A, ∃ i ∈ t, z ∈ 𝒲 i ∧ z.1 ∈ Ioo (s₀ - ε i) (s₀ + ε i) := by
    intro z hz
    simp only [A, mem_iUnion] at hz
    obtain ⟨i, hi, ⟨⟨s, q⟩, r⟩, ⟨⟨hs, hq⟩, hr⟩, rfl⟩ := hz
    have hs' : s₀ = s := (hs : s = s₀).symm
    subst hs'
    refine ⟨i, hi, hCΨ i q hq r ⟨by linarith [hr.1, hδlt i hi], by linarith [hr.2, hδlt i hi]⟩,
      ?_⟩
    change s₀ + r ∈ Ioo (s₀ - ε i) (s₀ + ε i)
    constructor <;> linarith [hr.1, hr.2, hδε i hi]
  have hZ : ∀ σ p, σ ∈ Ioo (s₀ - δ) (s₀ + δ) → W σ p ≠ 0 → (σ, p) ∈ A := by
    intro σ p hσ hne
    have hc : CT σ p := by
      by_contra hc
      exact hne (hW0 σ p hc)
    obtain ⟨β, a, b, hβ, hσab, hsab, rfl⟩ := hc
    rw [hKF β a b σ hβ hσab hsab] at hne
    have hq : β s₀ ∈ tsupport v := subset_tsupport _ hne
    obtain ⟨i, hi, hqi⟩ : ∃ i ∈ t, β s₀ ∈ C i := by simpa using hcov hq
    have hw : (s₀, β s₀) ∈ 𝒲 i := hC𝒲 i _ hqi
    have hci := hcurve (𝒲 i) (ε i) (Φ i) (hΦ i) _ hw
    have hδi := hδε i hi
    have h0 : β s₀ = Φ i (s₀, β s₀) (s₀ - s₀) := by rw [sub_self, hΦ0 i _ hw]
    have he := huniq β a b _ (s₀ - ε i) (s₀ + ε i) s₀ σ hβ hci hsab
      ⟨by linarith, by linarith⟩ hσab ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ h0
    simp only [A, mem_iUnion]
    refine ⟨i, hi, ((s₀, β s₀), σ - s₀),
      ⟨⟨mem_singleton s₀, hqi⟩, by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
    exact Prod.ext (by change s₀ + (σ - s₀) = σ; ring) he.symm
  have hIoo : Ioo (s₀ - δ) (s₀ + δ) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hsubO : Ioo (s₀ - δ) (s₀ + δ) ⊆ O₀ := fun x hx => hball (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hNz : ∀ z : ℝ × M, z.1 ∈ Ioo (s₀ - δ) (s₀ + δ) → z ∉ A →
      ∀ᶠ w in 𝓝 z, W w.1 w.2 = 0 := by
    intro z hz hzA
    have hN : (Ioo (s₀ - δ) (s₀ + δ) ×ˢ (univ : Set M)) ∩ Aᶜ ∈ 𝓝 z :=
      inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
        (hAc.isClosed.isOpen_compl.mem_nhds hzA)
    filter_upwards [hN] with w hw
    by_contra hne
    exact hw.2 (hZ w.1 w.2 hw.1.1 hne)
  refine ⟨W, ?_, ⟨Ioo (s₀ - δ) (s₀ + δ), isOpen_Ioo, mem_of_mem_nhds hIoo, ?_⟩,
    ⟨Prod.snd '' A, hAc.image continuous_snd, ?_⟩, ?_⟩
  · -- `W(s₀, ·) = v`
    funext p
    obtain ⟨𝒲', -, h𝒲', ε', hε', Φ', hΦ0', hΦ', -⟩ := hloc (s₀, p) ⟨hs₀, mem_univ _⟩
    have hm : s₀ ∈ Ioo ((s₀, p).1 - ε') ((s₀, p).1 + ε') := by
      change s₀ ∈ Ioo (s₀ - ε') (s₀ + ε')
      exact ⟨by linarith, by linarith⟩
    have h := hKF _ _ _ s₀ (hcurve 𝒲' ε' Φ' hΦ' _ h𝒲') hm hm
    have e : Φ' (s₀, p) (s₀ - (s₀, p).1) = p := by
      change Φ' (s₀, p) (s₀ - s₀) = p
      rw [sub_self, hΦ0' _ h𝒲']
    rw [e] at h
    exact h
  · -- joint smoothness on `(s₀ - δ, s₀ + δ) × M`
    rintro z ⟨hz, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hzA : z ∈ A
    · obtain ⟨i, hi, hz𝒲, hzε⟩ := hAgood z hzA
      let U : Set (ℝ × M) := 𝒲 i ∩ (Ioo (s₀ - ε i) (s₀ + ε i) ×ˢ univ)
      have hU : IsOpen U := (h𝒲o i).inter (isOpen_Ioo.prod isOpen_univ)
      have hzU : z ∈ U := ⟨hz𝒲, hzε, mem_univ _⟩
      have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
          (fun w : ℝ × M => v (Φ i w (s₀ - w.1))) U := by
        have hin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) ∞
            (fun w : ℝ × M => (w, s₀ - w.1)) :=
          contMDiff_id.prodMk (contMDiff_const.sub contMDiff_fst)
        refine hv.comp_contMDiffOn ((hΦs i).comp hin.contMDiffOn ?_)
        intro w hw
        have hw1 := hw.2.1
        exact ⟨hw.1, show -ε i < s₀ - w.1 by linarith [hw1.1, hw1.2],
          show s₀ - w.1 < ε i by linarith [hw1.1, hw1.2]⟩
      refine ((hG z hzU).contMDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hzU] with w hw
      have hci := hcurve (𝒲 i) (ε i) (Φ i) (hΦ i) w hw.1
      have hεi := hε i
      have hw1 := hw.2.1
      have h := hKF _ _ _ w.1 hci ⟨by linarith, by linarith⟩
        ⟨by linarith [hw1.1, hw1.2], by linarith [hw1.1, hw1.2]⟩
      have e : Φ i w (w.1 - w.1) = w.2 := by rw [sub_self, hΦ0 i w hw.1]
      rw [e] at h
      exact h
    · exact contMDiffAt_const.congr_of_eventuallyEq (hNz z hz hzA)
  · -- supports in the compact `L = π₂(A)`
    filter_upwards [hIoo] with h hh
    have hcl : IsClosed {p : M | (h, p) ∈ A} :=
      hAc.isClosed.preimage (continuous_const.prodMk continuous_id)
    refine (closure_minimal (fun p hp => hZ h p hh hp) hcl).trans ?_
    intro p hp
    exact ⟨(h, p), hp, rfl⟩
  · -- every point lies on a characteristic along which `W` is constant
    filter_upwards [hIoo] with h hh p
    by_cases hA : (h, p) ∈ A
    · obtain ⟨i, hi, hz𝒲, hzε⟩ := hAgood (h, p) hA
      have hci := hcurve (𝒲 i) (ε i) (Φ i) (hΦ i) (h, p) hz𝒲
      have hεi := hε i
      have e : Φ i (h, p) ((h, p).1 - (h, p).1) = p := by rw [sub_self, hΦ0 i _ hz𝒲]
      refine ⟨fun τ => Φ i (h, p) (τ - (h, p).1), e,
        hbase (𝒲 i) (ε i) (Φ i) (hε i) (hΦ0 i) (hΦ i) (h, p) hz𝒲, ?_⟩
      have hs : s₀ ∈ Ioo ((h, p).1 - ε i) ((h, p).1 + ε i) := by
        change s₀ ∈ Ioo (h - ε i) (h + ε i)
        exact ⟨by linarith [hzε.2], by linarith [hzε.1]⟩
      have hhm : (h, p).1 ∈ Ioo ((h, p).1 - ε i) ((h, p).1 + ε i) :=
        ⟨by linarith, by linarith⟩
      filter_upwards [Ioo_mem_nhds hhm.1 hhm.2] with σ hσ
      have h1 := hKF _ _ _ σ hci hσ hs
      have h2 := hKF _ _ _ _ hci hhm hs
      rw [e] at h2
      exact h1.trans h2.symm
    · obtain ⟨𝒲', -, h𝒲', ε', hε', Φ', hΦ0', hΦ', -⟩ := hloc (h, p) ⟨hsubO hh, mem_univ _⟩
      have hWz : W h p = 0 := by
        by_contra hne
        exact hA (hZ h p hh hne)
      have hci := hcurve 𝒲' ε' Φ' hΦ' (h, p) h𝒲'
      have e : Φ' (h, p) ((h, p).1 - (h, p).1) = p := by rw [sub_self, hΦ0' _ h𝒲']
      have hhm : (h, p).1 ∈ Ioo ((h, p).1 - ε') ((h, p).1 + ε') := ⟨by linarith, by linarith⟩
      refine ⟨fun τ => Φ' (h, p) (τ - (h, p).1), e,
        hbase 𝒲' ε' Φ' hε' hΦ0' hΦ' (h, p) h𝒲', ?_⟩
      rw [hWz]
      have hγc : Tendsto (fun σ => (σ, Φ' (h, p) (σ - (h, p).1))) (𝓝 h) (𝓝 (h, p)) := by
        have hc : ContinuousAt (fun σ => (σ, Φ' (h, p) (σ - (h, p).1))) h :=
          continuousAt_id.prodMk (hci.2 _ hhm).continuousAt
        have hpt : (h, Φ' (h, p) (h - (h, p).1)) = (h, p) := by
          change (h, Φ' (h, p) ((h, p).1 - (h, p).1)) = (h, p)
          rw [e]
        exact hc.tendsto.mono_right (congrArg 𝓝 hpt).le
      filter_upwards [hγc.eventually (hNz (h, p) hh hA)] with σ hσ
      exact hσ

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(K-W-T), closed.** -/
theorem thm1569ReproducedTransportExists :
    Thm1569ReproducedTransportExistsStatement.{u} E :=
  thm1569ReproducedTransportExists_of_characteristic timeDepTransportCharacteristic

end RicciFlow.Bamler.Structure
