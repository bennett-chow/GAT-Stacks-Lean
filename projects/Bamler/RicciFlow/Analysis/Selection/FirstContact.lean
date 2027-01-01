/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# First contact on a compact moving sublevel region

An interior bad point survives after stopping at an intermediate level. The
closed spatial region is controlled, including its boundary: strict overshoot
is first moved inward and then slightly backward in time. No continuity of a
running maximum is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis

/-- Stop no later than the original terminal time, retaining an interior bad
point at the new terminal time and controlling the entire closed moving region.
The inward approximation and the compact tube are explicit reusable inputs. -/
theorem exists_first_contact_on_moving_sublevel
    {X : Type*} [TopologicalSpace X] {F d : ℝ × X → ℝ} {δ T r k θ : ℝ}
    (hδ : 0 < δ) (hkθ : k < θ)
    (hcompact : IsCompact {z : ℝ × X | z.1 ∈ Icc δ T ∧ d z ≤ r})
    (hF : ContinuousOn F (Icc δ T ×ˢ (univ : Set X)))
    (hd : ContinuousOn d (Icc δ T ×ˢ (univ : Set X)))
    (hinward : ∀ t ∈ Icc δ T, ∀ x : X, d (t, x) ≤ r →
      ∀ c < F (t, x), ∃ y : X, d (t, y) < r ∧ c < F (t, y))
    (hsmall : ∀ t ∈ Ioc 0 δ, ∀ x : X, d (t, x) ≤ r → F (t, x) < k)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioc 0 T) (x₁ : X)
    (hd₁ : d (t₁, x₁) < r) (hbad : k < F (t₁, x₁)) :
    ∃ τ ∈ Ioc 0 T, ∃ y : X, d (τ, y) < r ∧ k < F (τ, y) ∧
      ∀ t ∈ Ioc 0 τ, ∀ x : X, d (t, x) ≤ r → F (t, x) ≤ θ := by
  classical
  let K : Set (ℝ × X) := {z | z.1 ∈ Icc δ T ∧ d z ≤ r}
  let Z := K ∩ F ⁻¹' Ici θ
  have hF' : ContinuousOn F K := hF.mono (fun z hz => ⟨hz.1, mem_univ z.2⟩)
  have hZcompact : IsCompact Z :=
    hF'.upperSemicontinuousOn.isCompact_inter_preimage_Ici hcompact θ
  by_cases hZ : Z.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hZcompact.exists_isMinOn hZ continuous_fst.continuousOn
    have hzT : z.1 ∈ Icc δ T := hz.1.1
    have hzd : d z ≤ r := hz.1.2
    have hzF : θ ≤ F z := hz.2
    have hzδ : δ < z.1 := by
      rcases hzT.1.eq_or_lt with heq | heq
      · have hs := hsmall z.1 ⟨by linarith, heq.ge⟩ z.2 hzd
        linarith
      · exact heq
    have hcore : ∀ t ∈ Ioc 0 z.1, ∀ x : X, d (t, x) ≤ r → F (t, x) ≤ θ := by
      intro t ht x hx
      by_contra! hovershoot
      have htδ : δ < t := by
        by_contra! hle
        have hs := hsmall t ⟨ht.1, hle⟩ x hx
        linarith
      have htx : (t, x) ∈ Z := ⟨⟨⟨htδ.le, ht.2.trans hzT.2⟩, hx⟩, hovershoot.le⟩
      have hzt : z.1 ≤ t := hmin htx
      have hteq : t = z.1 := le_antisymm ht.2 hzt
      subst t
      obtain ⟨y, hyr, hyF⟩ := hinward z.1 hzT x hx θ hovershoot
      have hpair : ContinuousOn (fun s : ℝ => (s, y)) (Icc δ T) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hFt : ContinuousOn (fun s => F (s, y)) (Icc δ T) :=
        hF.comp hpair (fun s hs => ⟨hs, mem_univ y⟩)
      have hdt : ContinuousOn (fun s => d (s, y)) (Icc δ T) :=
        hd.comp hpair (fun s hs => ⟨hs, mem_univ y⟩)
      have hFlim : Tendsto (fun s => F (s, y)) (𝓝[<] z.1) (𝓝 (F (z.1, y))) :=
        (hFt z.1 hzT).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨hzδ, hzT.2⟩))
      have hdlim : Tendsto (fun s => d (s, y)) (𝓝[<] z.1) (𝓝 (d (z.1, y))) :=
        (hdt z.1 hzT).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨hzδ, hzT.2⟩))
      obtain ⟨s, hsF, hsd, hs⟩ :=
        ((hFlim.eventually_const_lt hyF).and
          ((hdlim.eventually_lt_const hyr).and (Ioo_mem_nhdsLT hzδ))).exists
      have hsy : (s, y) ∈ Z := ⟨⟨⟨hs.1.le, hs.2.le.trans hzT.2⟩, hsd.le⟩, hsF.le⟩
      exact (not_le_of_gt hs.2) (hmin hsy)
    obtain ⟨y, hyr, hyF⟩ := hinward z.1 hzT z.2 hzd k (hkθ.trans_le hzF)
    exact ⟨z.1, ⟨hδ.trans hzδ, hzT.2⟩, y, hyr, hyF, hcore⟩
  · refine ⟨t₁, ht₁, x₁, hd₁, hbad, ?_⟩
    intro t ht x hx
    by_cases htδ : t ≤ δ
    · exact (hsmall t ⟨ht.1, htδ⟩ x hx).le.trans hkθ.le
    · by_contra! hovershoot
      exact hZ ⟨(t, x), ⟨⟨le_of_not_ge htδ, ht.2.trans ht₁.2⟩, hx⟩, hovershoot.le⟩

end RicciFlow.Analysis
