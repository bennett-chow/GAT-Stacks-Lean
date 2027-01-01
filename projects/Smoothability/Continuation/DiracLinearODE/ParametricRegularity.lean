import Continuation.DiracLinearODE.CompactFlow
import Continuation.DiracLinearODE.ShortExistence

/-! # Smooth parameter dependence for the original nonautonomous linear equation

No parameter continuity of the supplied solutions is assumed. A smooth family near each
compact reference trajectory is constructed, its frozen parameter and physical clock are
recovered, and linear uniqueness identifies it with the supplied solutions.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Topology

namespace ODE

private theorem eq_of_hasDerivWithinAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {J : Set ℝ} (hJ : Convex ℝ J)
    (hf : ∀ t ∈ J, HasDerivWithinAt f 0 J t) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    f a = f b := by
  apply hJ.is_const_of_fderivWithin_eq_zero (fun t ht => (hf t ht).differentiableWithinAt)
    _ ha hb
  intro t ht
  by_cases h : UniqueDiffWithinAt ℝ J t
  · rw [← toSpanSingleton_derivWithin, (hf t ht).derivWithin h]
    exact ContinuousLinearMap.toSpanSingleton_zero ℝ
  · exact fderivWithin_zero_of_not_uniqueDiffWithinAt h

private theorem augmented_coordinates
    {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : P → ℝ → G → G} {X : ℝ → P × (ℝ × G)} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hX : ∀ t ∈ J, HasDerivAt X (0, (1, A (X t).1 (X t).2.1 (X t).2.2)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).1 = (X t₀).1 ∧ (X t).2.1 = (X t₀).2.1 + (t - t₀) := by
  refine ⟨eq_of_hasDerivWithinAt_zero hJ
    (fun r hr => by
      have hd : HasDerivAt (fun u => (X u).1) 0 r := (hX r hr).fst
      exact hd.hasDerivWithinAt) ht ht₀, ?_⟩
  have hclock : (X t).2.1 - t = (X t₀).2.1 - t₀ :=
    eq_of_hasDerivWithinAt_zero hJ
      (fun r hr => by
        have hd : HasDerivAt (fun u => (X u).2.1) 1 r := (hX r hr).snd.fst
        simpa only [sub_self] using (hd.sub (hasDerivAt_id r)).hasDerivWithinAt)
      ht ht₀
  linarith

/-- Solutions of a smooth finite-dimensional linear ODE depend jointly smoothly on
parameter and time whenever their initial-value slice is smooth. No prior continuity of
the family in the parameter is required. All coefficients and solutions are the given ones. -/
theorem contDiffOn_linearODE_solutions
    {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {U : Set P} (hU : IsOpen U) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {A : P → ℝ → G →L[ℝ] G}
    (hA : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ Ioo a b)) {Z : P → ℝ → G}
    (hinit : ContDiffOn ℝ ∞ (fun p => Z p t₀) U)
    (hZ : ∀ p ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (Z p) (A p t (Z p t)) t) :
    ContDiffOn ℝ ∞ (uncurry Z) (U ×ˢ Ioo a b) := by
  rintro ⟨p₀, t⟩ ⟨hp₀, ht⟩
  obtain ⟨α, hαa, hα⟩ := exists_between (lt_min ht₀.1 ht.1)
  obtain ⟨β, hβ, hβb⟩ := exists_between (max_lt ht₀.2 ht.2)
  have hmid : t₀ ∈ Ioo α β :=
    ⟨hα.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hβ⟩
  have ht' : t ∈ Ioo α β :=
    ⟨hα.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hβ⟩
  have hsub : Icc α β ⊆ Ioo a b := fun r hr =>
    ⟨hαa.trans_le hr.1, hr.2.trans_lt hβb⟩
  let D : Set (P × (ℝ × G)) := U ×ˢ (Ioo a b ×ˢ univ)
  let v : P × (ℝ × G) → P × (ℝ × G) :=
    fun q => (0, (1, A q.1 q.2.1 q.2.2))
  have hD : IsOpen D := hU.prod (isOpen_Ioo.prod isOpen_univ)
  have hv : ContDiffOn ℝ ∞ v D := by
    have hAc : ContDiffOn ℝ ∞ (fun q : P × (ℝ × G) => A q.1 q.2.1) D :=
      hA.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
        (fun _ hq => ⟨hq.1, hq.2.1⟩)
    exact contDiffOn_const.prodMk
      (contDiffOn_const.prodMk (hAc.clm_apply contDiff_snd.snd.contDiffOn))
  let γ := fun r => (p₀, (r, Z p₀ r))
  have hγ' (r : ℝ) (hr : r ∈ Icc α β) : HasDerivAt γ (v (γ r)) r := by
    exact (hasDerivAt_const r p₀).prodMk
      ((hasDerivAt_id r).prodMk (hZ p₀ hp₀ r (hsub hr)))
  have hγ : ContinuousOn γ (Icc α β) := fun r hr =>
    (hγ' r hr).continuousAt.continuousWithinAt
  obtain ⟨Φ, V, hV, hV₀, hΦ, hΦ₀, _, hΦode⟩ :=
    exists_contDiff_solution_family_on_Icc hD hv hmid hγ
      (fun r hr => hγ' r (Ioo_subset_Icc_self hr))
      (fun r hr => (show γ r ∈ D from ⟨hp₀, hsub hr, mem_univ _⟩))
  let i := fun p => (p, (t₀, Z p t₀))
  have hi : ContDiffAt ℝ ∞ i p₀ := contDiffAt_id.prodMk
    (contDiffAt_const.prodMk (hinit.contDiffAt (hU.mem_nhds hp₀)))
  have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ i p ∈ V := by
    filter_upwards [hU.mem_nhds hp₀,
      hi.continuousAt.preimage_mem_nhds (hV.mem_nhds hV₀)] with p hp hpi
    exact ⟨hp, hpi⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hnear
  let Y := fun p r => (Φ (i p) r).2.2
  have hip : ContDiffAt ℝ ∞ (fun q : P × ℝ => (i q.1, q.2)) (p₀, t) :=
    (hi.comp (p₀, t) contDiffAt_fst).prodMk contDiffAt_snd
  have hY : ContDiffAt ℝ ∞ (uncurry Y) (p₀, t) :=
    (hΦ.comp_contDiffAt (p₀, t) hip).snd.snd
  have heq : uncurry Z =ᶠ[𝓝 (p₀, t)] uncurry Y := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds hpW),
      continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)] with q hqp hqt
    obtain ⟨hpU, hpV⟩ := hWsub hqp
    have hcoords (r : ℝ) (hr : r ∈ Icc α β) :
        (Φ (i q.1) r).1 = q.1 ∧ (Φ (i q.1) r).2.1 = r := by
      have hc := augmented_coordinates (A := fun p r z => A p r z)
        (X := Φ (i q.1)) (convex_Icc α β)
        (fun u hu => (hΦode (i q.1) hpV u hu).2)
        (Ioo_subset_Icc_self hmid) hr
      rw [hΦ₀] at hc
      dsimp only [i] at hc
      exact ⟨hc.1, by linarith [hc.2]⟩
    have hYode (r : ℝ) (hr : r ∈ Ioo α β) :
        HasDerivAt (Y q.1) (A q.1 r (Y q.1 r)) r := by
      have hd := (hΦode (i q.1) hpV r (Ioo_subset_Icc_self hr)).2.snd.snd
      change HasDerivAt (Y q.1)
        (A (Φ (i q.1) r).1 (Φ (i q.1) r).2.1 (Y q.1 r)) r at hd
      rw [(hcoords r (Ioo_subset_Icc_self hr)).1,
        (hcoords r (Ioo_subset_Icc_self hr)).2] at hd
      exact hd
    have hAc : ContinuousOn (A q.1) (Ioo α β) :=
      (ContinuousOn.uncurry_left (a := q.1) hpU hA.continuousOn).mono
        (fun r hr => hsub (Ioo_subset_Icc_self hr))
    have hY₀ : Y q.1 t₀ = Z q.1 t₀ := by
      dsimp only [Y]
      rw [hΦ₀]
    exact linearODE_unique_on_Ioo hmid hAc
      (fun r hr => hZ q.1 hpU r (hsub (Ioo_subset_Icc_self hr))) hYode hY₀.symm hqt
  exact (hY.congr_of_eventuallyEq heq).contDiffWithinAt

end ODE
