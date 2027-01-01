/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchChildren
import RicciFlow.Bamler.Structure.Thm1560RowSliceImmersionProof

/-! # Theorem 15.60, the pinch of the row slices: (P1)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, TeX lines 5470–5479. `thm1560RowTransplantPinchSlice` proves the frozen leaf (P1)
`Thm1560RowTransplantPinchSliceStatement E` (`Thm1560RowTransplantPinchChildren`).

*Proof.* The window hypotheses put `c₁(L × [s₁ - δ, s₁ + δ])` in `W_α` and
`c₀(supp v × [s₀ - δ, s₀ + δ])` in `W_β`, at chart times. The tube lemma in `L × window` gives
compact neighbourhoods `L₁ ⊇ L`, `L₀ ⊇ supp v` with the same property. On `int L₁`, `int L₀`:
smoothness is `eventually_slice_smooth`, injectivity is `eventually_injOn` and the injectivity
of the chart, and the bijective differential is the immersion child
`limitRowLocalChartsSliceImmersion` on `L₁`, `L₀`. The Ricci-flat binder is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A compact tube about a compact set in a chart window.** If `c(K × [t₀, t₁]) ⊆ D`, `D`
open, `[t₀, t₁] ⊆ I'`, then some compact `K'` with `K ⊆ int K'` has `c(K' × [t₀, t₁]) ⊆ D`. -/
private theorem thm1560Pinch_exists_compact_tube {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {D : Set F.SpaceTime} (hD : IsOpen D) {K : Set c.Carrier}
    (hK : IsCompact K) {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ c.times)
    (hdom : ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ D) :
    ∃ K' : Set c.Carrier, IsCompact K' ∧ K ⊆ interior K' ∧
      ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K', c.toSpaceTime (q, ⟨t, ht⟩) ∈ D := by
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  set T : Set c.times := {t | (t : ℝ) ∈ Icc t₀ t₁}
  have hTc : IsCompact T := by
    rw [Subtype.isCompact_iff]
    have himg : ((↑) : c.times → ℝ) '' T = Icc t₀ t₁ := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro ht
        exact ⟨⟨t, hsub ht⟩, ht, rfl⟩
    rw [himg]
    exact isCompact_Icc
  have hG : IsOpen (c.toSpaceTime ⁻¹' D) :=
    hD.preimage c.isOpenEmbedding_toSpaceTime.continuous
  obtain ⟨U, V, hU, -, hKU, hTV, hUV⟩ := generalized_tube_lemma hK hTc hG
    (fun p hp => hdom p.2 hp.2 p.2.2 p.1 hp.1)
  obtain ⟨K', hK'c, hKK', hK'U⟩ := exists_compact_between hK hU hKU
  exact ⟨K', hK'c, hKK', fun t ht htc q hq =>
    hUV ⟨hK'U hq, hTV (show (⟨t, htc⟩ : c.times) ∈ T from ht)⟩⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(P1), `Thm1560RowTransplantPinchSliceStatement`** (see the module docstring). -/
theorem thm1560RowTransplantPinchSlice : Thm1560RowTransplantPinchSliceStatement.{u} E := by
  intro _ Y Z hlim _ φ R C hZ a M hlt hS hI hIn hcompat κ hκ A _ α β c₁ c₀ s₁ s₀ _ v _ hvc L δ
    hL _ htimes hWα hWβ
  have hT₁ : Icc (s₁ - δ) (s₁ + δ) ⊆ c₁.times := by
    intro t ht
    obtain ⟨σ, rfl⟩ : ∃ σ, t = σ + (s₁ - s₀) := ⟨t - (s₁ - s₀), by ring⟩
    exact interior_subset (htimes σ ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have hT₀ : Icc (s₀ - δ) (s₀ + δ) ⊆ c₀.times := fun σ hσ => interior_subset (htimes σ hσ).1
  have hd₁ : ∀ t ∈ Icc (s₁ - δ) (s₁ + δ), ∀ ht : t ∈ c₁.times, ∀ q ∈ L,
      c₁.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α := by
    intro t ht htc q hq
    obtain ⟨σ, rfl⟩ : ∃ σ, t = σ + (s₁ - s₀) := ⟨t - (s₁ - s₀), by ring⟩
    exact hWα σ ⟨by linarith [ht.1], by linarith [ht.2]⟩ htc q hq
  obtain ⟨L₁, hL₁c, hLL₁, hL₁d⟩ :=
    thm1560Pinch_exists_compact_tube c₁ (A.dom_open α) hL hT₁ hd₁
  obtain ⟨L₀, hL₀c, hvL₀, hL₀d⟩ :=
    thm1560Pinch_exists_compact_tube c₀ (A.dom_open β) hvc.isCompact hT₀ hWβ
  have hi₁ := limitRowLocalChartsSliceImmersion Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ
    A α c₁ L₁ (s₁ - δ) (s₁ + δ) hL₁c hT₁ hL₁d
  have hi₀ := limitRowLocalChartsSliceImmersion Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ
    A β c₀ L₀ (s₀ - δ) (s₀ + δ) hL₀c hT₀ hL₀d
  filter_upwards [hi₁, hi₀, A.eventually_slice_smooth α, A.eventually_slice_smooth β,
    A.eventually_injOn α, A.eventually_injOn β] with k hb₁ hb₀ hsm₁ hsm₀ hin₁ hin₀ σ hσ
  have hσt : σ + (s₁ - s₀) ∈ Icc (s₁ - δ) (s₁ + δ) :=
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hm₁ : σ + (s₁ - s₀) ∈ c₁.times := hT₁ hσt
  have hm₀ : σ ∈ c₀.times := hT₀ hσ
  have hf₁ : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) =
      fun y => A.map α k (c₁.toSpaceTime (y, ⟨σ + (s₁ - s₀), hm₁⟩)) :=
    funext (thm1560RowSliceMap_of_mem _ _ _ hm₁)
  have hf₀ : thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ =
      fun y => A.map β k (c₀.toSpaceTime (y, ⟨σ, hm₀⟩)) :=
    funext (thm1560RowSliceMap_of_mem _ _ _ hm₀)
  have hD₁ : ∀ q ∈ interior L₁, c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hm₁⟩) ∈ A.dom α :=
    fun q hq => hL₁d _ hσt hm₁ q (interior_subset hq)
  have hD₀ : ∀ p ∈ interior L₀, c₀.toSpaceTime (p, ⟨σ, hm₀⟩) ∈ A.dom β :=
    fun p hp => hL₀d σ hσ hm₀ p (interior_subset hp)
  rw [hf₁, hf₀]
  refine ⟨⟨interior L₁, isOpen_interior, hLL₁, (hsm₁ c₁ _ hm₁).mono hD₁, ?_,
      fun q hq => hb₁ _ hσt hm₁ q (interior_subset hq)⟩,
    ⟨interior L₀, isOpen_interior, hvL₀, (hsm₀ c₀ _ hm₀).mono hD₀, ?_,
      fun p hp => hb₀ σ hσ hm₀ p (interior_subset hp)⟩⟩
  · intro q₁ hq₁ q₂ hq₂ h12
    have hx := hin₁ _ (hD₁ q₁ hq₁) _ (hD₁ q₂ hq₂) rfl h12
    exact congrArg Prod.fst (c₁.isOpenEmbedding_toSpaceTime.injective hx)
  · intro q₁ hq₁ q₂ hq₂ h12
    have hx := hin₀ _ (hD₀ q₁ hq₁) _ (hD₀ q₂ hq₂) rfl h12
    exact congrArg Prod.fst (c₀.isOpenEmbedding_toSpaceTime.injective hx)

end RicciFlow.Bamler.Structure
