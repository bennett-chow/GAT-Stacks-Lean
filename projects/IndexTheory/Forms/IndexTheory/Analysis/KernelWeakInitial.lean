import IndexTheory.Analysis.LeviColumns

/-!
# The weak initial condition of the parametrix operators

For a weak heat test `(h, Lh)` of the parametrix `Q` (`Volterra.WeakHeatTest`), the pairing
functional `ℓ_h(v) = ∫ P_x(v(x), h(x)) dμ(x)` satisfies `ℓ_h(Q_τ g) → ℓ_h(g)` as `τ → 0⁺` for every
`g ∈ X →ᵇ V`, where `Q_τ` acts as a kernel operator. With a separating family of such tests this feeds
`GraphDuhamel.Hyp.tendsto_of_weak` (the density route to the strong initial condition).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
theorem integrable_pair {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : Continuous P) {h : X → V}
    (hh : Continuous h) (v : X →ᵇ V) : Integrable (fun x => P x (v x) (h x)) μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hP.clm_apply v.continuous).clm_apply hh).continuousOn
  exact Integrable.mono' (integrable_const M)
    ((hP.clm_apply v.continuous).clm_apply hh).aestronglyMeasurable
    (Eventually.of_forall fun x => hM x (mem_univ x))

/-- The pairing functional `ℓ_h(v) = ∫ P_x(v(x), h(x)) dμ(x)`. -/
def pairCLM {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : Continuous P) {h : X → V} (hh : Continuous h) :
    (X →ᵇ V) →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v => ∫ x, P x (v x) (h x) ∂μ
      map_add' := fun v₁ v₂ => by
        rw [← integral_add (integrable_pair μ hP hh v₁) (integrable_pair μ hP hh v₂)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add, add_apply]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [BoundedContinuousFunction.coe_smul, map_smul, smul_apply,
          smul_eq_mul] }
    (by
      obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ) hP.continuousOn
      obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
      refine ⟨max MP 0 * max Mh 0 * μ.real univ, fun v => ?_⟩
      refine (norm_integral_le_of_norm_le_const (C := max MP 0 * ‖v‖ * max Mh 0)
        (Eventually.of_forall fun x => ?_)).trans (le_of_eq (by ring))
      have h1 : ‖P x‖ ≤ max MP 0 := (hMP x (mem_univ x)).trans (le_max_left _ _)
      have h2 : ‖h x‖ ≤ max Mh 0 := (hMh x (mem_univ x)).trans (le_max_left _ _)
      calc ‖P x (v x) (h x)‖ ≤ ‖P x (v x)‖ * ‖h x‖ := (P x (v x)).le_opNorm _
        _ ≤ (‖P x‖ * ‖v x‖) * ‖h x‖ :=
            mul_le_mul_of_nonneg_right ((P x).le_opNorm _) (norm_nonneg _)
        _ ≤ (max MP 0 * ‖v‖) * max Mh 0 :=
            mul_le_mul (mul_le_mul h1 (v.norm_coe_le_norm x) (norm_nonneg _) (by positivity)) h2
              (norm_nonneg _) (by positivity))

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
theorem pairCLM_apply {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : Continuous P) {h : X → V}
    (hh : Continuous h) (v : X →ᵇ V) : pairCLM μ hP hh v = ∫ x, P x (v x) (h x) ∂μ := rfl

variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}
  {h Lh : X → V}

/-- Fubini: `ℓ_h(Q_τ g) = ∫ ⟨Q_τ(·, z) g(z), h⟩ dμ(z)`. -/
theorem pairCLM_opHat (hP : Continuous P) (hh : Continuous h)
    (hQc : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {τ : ℝ}
    (hτ : 0 < τ) (g : X →ᵇ V) :
    pairCLM μ hP hh (opHat μ Q hQc τ g) = ∫ z, Volterra.colPair μ P Q h τ z (g z) ∂μ := by
  have hQτ : Continuous fun q : X × X => Q τ q.1 q.2 :=
    hQc.comp_continuous (f := fun q : X × X => ((τ, q.1, q.2) : ℝ × X × X))
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) (fun _ => ⟨hτ, mem_univ _⟩)
  have hFc : Continuous fun q : X × X => P q.1 (Q τ q.1 q.2 (g q.2)) (h q.1) :=
    ((hP.comp continuous_fst).clm_apply (hQτ.clm_apply (g.continuous.comp continuous_snd))).clm_apply
      (hh.comp continuous_fst)
  have hFi : Integrable (fun q : X × X => P q.1 (Q τ q.1 q.2 (g q.2)) (h q.1)) (μ.prod μ) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    exact Integrable.mono' (integrable_const M) hFc.aestronglyMeasurable
      (Eventually.of_forall fun q => hM q (mem_univ q))
  rw [pairCLM_apply]
  have e1 : ∀ x, P x ((opHat μ Q hQc τ g) x) (h x) = ∫ z, P x (Q τ x z (g z)) (h x) ∂μ := by
    intro x
    rw [opHat_apply μ hQc hτ]
    have hi : Integrable (fun z => Q τ x z (g z)) μ :=
      integrable_of_continuous' μ ((hQτ.comp (continuous_const.prodMk continuous_id)).clm_apply
        g.continuous)
    have := ((P x).flip (h x)).integral_comp_comm hi
    simp only [ContinuousLinearMap.flip_apply] at this
    exact this.symm
  simp_rw [e1]
  exact integral_integral_swap (f := fun x z => P x (Q τ x z (g z)) (h x)) hFi

/-- **The weak initial condition of the parametrix operators** against a weak heat test. -/
theorem tendsto_pairCLM_opHat (H : Volterra.ParametrixHyp μ Q R T A a β) (hP : Continuous P)
    (Ht : Volterra.WeakHeatTest μ P Q R T h Lh) (g : X →ᵇ V) :
    Tendsto (fun τ => pairCLM μ hP Ht.hh (opHat μ Q H.hQc τ g)) (𝓝[>] 0)
      (𝓝 (pairCLM μ hP Ht.hh g)) := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := Volterra.exists_deriv_bound μ H hP Ht
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ) hP.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn Ht.hh.continuousOn
  set C := max MP 0 * ‖g‖ * max Mh 0 + ‖g‖ * B₁ * (T ^ (1 - β) / (1 - β)) with hC
  have hT := H.hT
  have hcont : ∀ τ, 0 < τ → Continuous fun z => Volterra.colPair μ P Q h τ z (g z) := by
    intro τ hτ
    have h1 := Volterra.continuousOn_colPair μ hP Ht.hh H.hQc
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hat := h1.continuousAt (x := (τ, z, g z))
      (prod_mem_nhds (Ioi_mem_nhds hτ) univ_mem)
    exact hat.comp (f := fun z : X => ((τ, z, g z) : ℝ × X × V))
      (continuousAt_const.prodMk (continuousAt_id.prodMk g.continuous.continuousAt))
  have hlim : Tendsto (fun τ => ∫ z, Volterra.colPair μ P Q h τ z (g z) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, P z (g z) (h z) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const C) (Eventually.of_forall fun z => Ht.hI z (g z))
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (hcont τ hτ).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hT] with τ hτ
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs]
      refine (Volterra.abs_column_le μ H hP Ht hB₁0 hB₁ hτ z (g z)).trans ?_
      have h1 : ‖P z‖ ≤ max MP 0 := (hMP z (mem_univ z)).trans (le_max_left _ _)
      have h2 : ‖h z‖ ≤ max Mh 0 := (hMh z (mem_univ z)).trans (le_max_left _ _)
      have h3 := g.norm_coe_le_norm z
      have hβ1 := H.hβ1
      have h4 : 0 ≤ T ^ (1 - β) / (1 - β) :=
        div_nonneg (Real.rpow_nonneg hT.le _) (by linarith)
      rw [hC]
      gcongr
  rw [pairCLM_apply]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (pairCLM_opHat μ hP Ht.hh H.hQc hτ g).symm

end KernelBCF

end IndexTheory
