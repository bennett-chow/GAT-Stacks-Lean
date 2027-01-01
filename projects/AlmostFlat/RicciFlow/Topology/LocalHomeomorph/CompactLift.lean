/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sequences

/-! # Path continuation for local homeomorphisms with a compact fence

This is the purely topological continuation argument underlying the pinned
`DifferentialGeometry.isLiftOn.exists_of_compact`, generalized to arbitrary
first-countable sources. No smoothness, vector-space source, or pre-existing
full lift is required. Only endpoints of actual partial lifts must stay in the
specified compact set.
-/

noncomputable section
open Filter Function Set Topology
namespace IsLocalHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : X → Y} {γ : ℝ → Y} {x₀ : X} {a b : ℝ}

private theorem extend_lift {t u : ℝ} {η : ℝ → X}
    (hat : a ≤ t) (hγ : ContinuousOn γ (Icc a u))
    (hη : ContinuousOn η (Icc a t)) (hηa : η a = x₀)
    (hlift : EqOn (F ∘ η) γ (Icc a t))
    (φ : OpenPartialHomeomorph X Y) (htφ : η t ∈ φ.source) (hφ : F = φ)
    (hγtarget : MapsTo γ (Icc t u) φ.target) :
    ∃ ζ : ℝ → X, ContinuousOn ζ (Icc a u) ∧ ζ a = x₀ ∧
      EqOn (F ∘ ζ) γ (Icc a u) := by
  classical
  let branch : ℝ → X := φ.symm ∘ γ
  let ζ : ℝ → X := (Iic t).piecewise η branch
  have hbranch : ContinuousOn branch (Icc t u) :=
    φ.continuousOn_invFun.comp (hγ.mono fun s hs => ⟨hat.trans hs.1, hs.2⟩) hγtarget
  have hjoin : η t = branch t := by
    change η t = φ.symm (γ t)
    rw [← hlift ⟨hat, le_rfl⟩, comp_apply, hφ]
    exact (φ.left_inv htφ).symm
  refine ⟨ζ, ?_, ?_, ?_⟩
  · apply ContinuousOn.piecewise
    · intro s hs
      have hs_eq : s = t := mem_singleton_iff.mp (frontier_Iic_subset t hs.2)
      simpa only [hs_eq] using hjoin
    · rw [closure_Iic]
      exact hη.mono fun s hs => ⟨hs.1.1, hs.2⟩
    · rw [compl_Iic, closure_Ioi]
      exact hbranch.mono fun s hs => ⟨hs.2, hs.1.2⟩
  · change (Iic t).piecewise η branch a = x₀
    rw [(Iic t).piecewise_eq_of_mem η branch hat, hηa]
  · intro s hs
    rcases le_total s t with hst | hts
    · change F ((Iic t).piecewise η branch s) = γ s
      rw [(Iic t).piecewise_eq_of_mem η branch hst]
      exact hlift ⟨hs.1, hst⟩
    · have hζs : ζ s = branch s := by
        rcases hts.eq_or_lt with rfl | hlt
        · change (Iic t).piecewise η branch t = branch t
          rw [(Iic t).piecewise_eq_of_mem η branch (Set.mem_Iic.mpr (le_refl t)), hjoin]
        · exact (Iic t).piecewise_eq_of_notMem η branch (not_le.mpr hlt)
      change F (ζ s) = γ s
      rw [hζs, hφ]
      exact φ.right_inv (hγtarget ⟨hts, hs.2⟩)

/-- A continuous path lifts through a local homeomorphism for its full time
interval if the endpoints of every actual partial lift stay in one compact set.
The source need only be first countable; the target is Hausdorff so limits of
images agree. No source smoothness or path regularity beyond continuity is used. -/
theorem exists_liftOn_of_compact [FirstCountableTopology X] [T2Space Y]
    (hF : IsLocalHomeomorph F) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hγa : F x₀ = γ a)
    {K : Set X} (hK : IsCompact K)
    (hfence : ∀ t ∈ Icc a b, ∀ η : ℝ → X,
      ContinuousOn η (Icc a t) → η a = x₀ → EqOn (F ∘ η) γ (Icc a t) → η t ∈ K) :
    ∃ η : ℝ → X, ContinuousOn η (Icc a b) ∧ η a = x₀ ∧
      EqOn (F ∘ η) γ (Icc a b) := by
  classical
  let S : Set ℝ := {t | t ∈ Icc a b ∧ ∃ η : ℝ → X,
    ContinuousOn η (Icc a t) ∧ η a = x₀ ∧ EqOn (F ∘ η) γ (Icc a t)}
  have haS : a ∈ S := by
    refine ⟨⟨le_rfl, hab⟩, fun _ => x₀, continuousOn_const, rfl, ?_⟩
    intro s hs
    have hsa : s = a := le_antisymm hs.2 hs.1
    simpa only [hsa, comp_apply] using hγa
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  let t₀ : ℝ := sSup S
  have hat₀ : a ≤ t₀ := le_csSup hSbdd haS
  have ht₀b : t₀ ≤ b := csSup_le hSne (fun t ht => ht.1.2)
  have ht₀Icc : t₀ ∈ Icc a b := ⟨hat₀, ht₀b⟩
  have ht₀S : t₀ ∈ S := by
    rcases hat₀.eq_or_lt with hat₀eq | hat₀lt
    · rw [← hat₀eq]
      exact haS
    · obtain ⟨u, huS, hutend⟩ :=
        mem_closure_iff_seq_limit.mp (csSup_mem_closure hSne hSbdd)
      let ηn : ℕ → ℝ → X := fun n => Classical.choose (huS n).2
      have hηn (n : ℕ) : ContinuousOn (ηn n) (Icc a (u n)) ∧ ηn n a = x₀ ∧
          EqOn (F ∘ ηn n) γ (Icc a (u n)) := Classical.choose_spec (huS n).2
      let zseq : ℕ → X := fun n => ηn n (u n)
      have hzseqK (n : ℕ) : zseq n ∈ K :=
        hfence (u n) (huS n).1 (ηn n) (hηn n).1 (hηn n).2.1 (hηn n).2.2
      obtain ⟨z, _, ψ, hψmono, hzψtend⟩ := hK.tendsto_subseq hzseqK
      have huψtend : Tendsto (u ∘ ψ) atTop (𝓝 t₀) :=
        hutend.comp hψmono.tendsto_atTop
      have hγψtend : Tendsto (γ ∘ u ∘ ψ) atTop (𝓝 (γ t₀)) :=
        (hγ t₀ ht₀Icc).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨huψtend, Eventually.of_forall fun n => (huS (ψ n)).1⟩)
      have hFψtend : Tendsto (F ∘ zseq ∘ ψ) atTop (𝓝 (F z)) :=
        hF.continuous.continuousAt.tendsto.comp hzψtend
      have hFz : F z = γ t₀ := by
        apply tendsto_nhds_unique hFψtend
        convert hγψtend using 1
        funext n
        exact (hηn (ψ n)).2.2 ⟨(huS (ψ n)).1.1, le_rfl⟩
      obtain ⟨φ, hzφ, hφ⟩ := hF z
      have hγt₀ : γ t₀ ∈ φ.target := by
        rw [← hFz, hφ]
        exact φ.map_source hzφ
      have hpre : γ ⁻¹' φ.target ∈ 𝓝[Icc a b] t₀ :=
        (hγ t₀ ht₀Icc).preimage_mem_nhdsWithin (φ.open_target.mem_nhds hγt₀)
      rw [mem_nhdsWithin] at hpre
      obtain ⟨W, hWopen, ht₀W, hWsub⟩ := hpre
      obtain ⟨c, d, ht₀cd, hcdW⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hWopen.mem_nhds ht₀W)
      have hzψsource : ∀ᶠ n in atTop, zseq (ψ n) ∈ φ.source :=
        hzψtend (φ.open_source.mem_nhds hzφ)
      have huψcd : ∀ᶠ n in atTop, u (ψ n) ∈ Ioo c d :=
        huψtend (isOpen_Ioo.mem_nhds ht₀cd)
      obtain ⟨n, hnz, hnu⟩ := (hzψsource.and huψcd).exists
      have hun_le : u (ψ n) ≤ t₀ := le_csSup hSbdd (huS (ψ n))
      rcases hun_le.eq_or_lt with hun_eq | hun_lt
      · rw [← hun_eq]
        exact huS (ψ n)
      · have hgood : MapsTo γ (Icc (u (ψ n)) t₀) φ.target := by
          intro s hs
          apply hWsub
          exact ⟨hcdW ⟨hnu.1.trans_le hs.1, hs.2.trans_lt ht₀cd.2⟩,
            (huS (ψ n)).1.1.trans hs.1, hs.2.trans ht₀b⟩
        obtain ⟨η₀, hη₀⟩ := extend_lift (huS (ψ n)).1.1
          (hγ.mono (Icc_subset_Icc le_rfl ht₀b))
          (hηn (ψ n)).1 (hηn (ψ n)).2.1 (hηn (ψ n)).2.2 φ hnz hφ hgood
        exact ⟨ht₀Icc, η₀, hη₀⟩
  have ht₀eq : t₀ = b := by
    apply le_antisymm ht₀b
    by_contra hnot
    have ht₀ltb : t₀ < b := lt_of_not_ge hnot
    obtain ⟨η₀, hη₀⟩ := ht₀S.2
    obtain ⟨φ, hzφ, hφ⟩ := hF (η₀ t₀)
    have hγt₀ : γ t₀ ∈ φ.target := by
      rw [← hη₀.2.2 (show t₀ ∈ Icc a t₀ from ⟨hat₀, le_rfl⟩), comp_apply, hφ]
      exact φ.map_source hzφ
    have hpre : γ ⁻¹' φ.target ∈ 𝓝[Icc a b] t₀ :=
      (hγ t₀ ht₀Icc).preimage_mem_nhdsWithin (φ.open_target.mem_nhds hγt₀)
    have hsub : Ico t₀ b ⊆ Icc a b :=
      fun _ hs => ⟨hat₀.trans hs.1, hs.2.le⟩
    have hright : γ ⁻¹' φ.target ∈ 𝓝[Ico t₀ b] t₀ :=
      (nhdsWithin_mono t₀ hsub) hpre
    rw [nhdsWithin_Ico_eq_nhdsGE ht₀ltb, mem_nhdsGE_iff_exists_Icc_subset] at hright
    obtain ⟨u, ht₀u, huV⟩ := hright
    let u₁ : ℝ := min u b
    have ht₀u₁ : t₀ < u₁ := lt_min ht₀u ht₀ltb
    have hu₁b : u₁ ≤ b := min_le_right _ _
    have hgood : MapsTo γ (Icc t₀ u₁) φ.target :=
      fun s hs => huV ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    obtain ⟨η₁, hη₁⟩ := extend_lift hat₀ (hγ.mono (Icc_subset_Icc le_rfl hu₁b))
      hη₀.1 hη₀.2.1 hη₀.2.2 φ hzφ hφ hgood
    have hu₁S : u₁ ∈ S := ⟨⟨hat₀.trans ht₀u₁.le, hu₁b⟩, η₁, hη₁⟩
    exact (not_le.mpr ht₀u₁) (le_csSup hSbdd hu₁S)
  rw [← ht₀eq]
  exact ht₀S.2

end IsLocalHomeomorph
