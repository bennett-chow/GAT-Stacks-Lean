/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactChildren

/-! # Child (β3): compactness of the fiber from a link map

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7144 (the flow-out `Σ⁰∞(t) ≅ ℛ'⁰_t × {0}` of the complete level set `Σ⁰∞`).

`fiberCompactOfLinkMap` proves the frozen generic child `FiberCompactOfLinkMapStatement`
(`CentredLimitWindowFiberCompactChildren.lean`). For `K = Fb ∩ closure B(x₀, r)` with a point
`x₁`, `F '' K` lies in the compact `L' = Lv ∩ closure B(q, d(q, F x₁) + max R_b 0 + 1)`; the set
`A = L' ∩ Cp ∩ closure (F '' Fb)` is compact and contained in `F '' Fb`. The map `F` is injective
on `Fb` (reflection along a constant sequence), its inverse on `A` is sequentially continuous,
hence continuous (`N` is first countable, being charted on a Euclidean space), so `K` is a closed
subset of the compact image of `A`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Manifold ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (β3) of (α3b′)** (Bamler III lines 7140–7144): a closed fiber `Fb` carried by a
convergence-reflecting link map `F` with bounded images into a set `Lv` with compact balls has
compact intersections with closed balls. -/
theorem fiberCompactOfLinkMap : FiberCompactOfLinkMapStatement.{u} := by
  intro d d' M N _ _ _ _ _ _ _ _ g G Fb hFb Lv Cp hCp q hLv F hF hrefl hclos hbd x₀ r
  let _ : FirstCountableTopology N :=
    ⟨fun y => by
      rw [← (chartAt (EuclideanSpace ℝ (Fin d')) y).symm_map_nhds_eq (mem_chart_source _ y)]
      infer_instance⟩
  rcases (Fb ∩ closure (riemannianBallOf g x₀ r)).eq_empty_or_nonempty with hK | ⟨x₁, hx₁⟩
  · rw [hK]
    exact isCompact_empty
  obtain ⟨Rb, hRb⟩ := hbd x₀ r
  set t₁ : ℝ := (riemannianEDistOf G q (F x₁)).toReal
  set ρ : ℝ := t₁ + max Rb 0 + 1
  have hρpos : 0 < ρ := by
    have h1 : 0 ≤ t₁ := ENNReal.toReal_nonneg
    have h2 : 0 ≤ max Rb 0 := le_max_right _ _
    linarith
  set A : Set N := Lv ∩ closure (riemannianBallOf G q ρ) ∩ Cp ∩ closure (F '' Fb)
  have hAc : IsCompact A := ((hLv ρ).inter_right hCp).inter_right isClosed_closure
  -- injectivity of `F` on `Fb`
  have hinj : ∀ a ∈ Fb, ∀ b ∈ Fb, F a = F b → a = b := by
    intro a ha b hb hab
    have h := hrefl (fun _ => a) b (fun _ => ha) hb (by
      show Tendsto (fun _ : ℕ => F a) atTop (𝓝 (F b))
      rw [hab]
      exact tendsto_const_nhds)
    exact tendsto_nhds_unique tendsto_const_nhds h
  -- the inverse of `F` on `A`
  have hex : ∀ z : A, ∃ x ∈ Fb, F x = z := fun z =>
    hclos z z.2.1.1.1 z.2.1.2 z.2.2
  choose Ginv hGFb hGF using hex
  have hGc : Continuous Ginv := by
    rw [continuous_iff_seqContinuous]
    intro zs z hz
    refine hrefl (fun n => Ginv (zs n)) (Ginv z) (fun n => hGFb _) (hGFb z) ?_
    simp only [hGF]
    exact (continuous_subtype_val.tendsto z).comp hz
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  -- the fiber ball lies in the image of the inverse
  have hsub : Fb ∩ closure (riemannianBallOf g x₀ r) ⊆ range Ginv := by
    intro x hx
    have hdist : riemannianEDistOf G q (F x) < ENNReal.ofReal ρ := by
      calc riemannianEDistOf G q (F x)
          ≤ riemannianEDistOf G q (F x₁) + riemannianEDistOf G (F x₁) (F x) :=
            riemannianEDistOf_triangle _ _ _ _
        _ ≤ ENNReal.ofReal t₁ + ENNReal.ofReal (max Rb 0) := by
            refine add_le_add (ENNReal.ofReal_toReal (hF x₁ hx₁.1).2.2).ge ?_
            exact (hRb x₁ hx₁.1 x hx.1 hx₁.2 hx.2).trans
              (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        _ = ENNReal.ofReal (t₁ + max Rb 0) :=
            (ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_right _ _)).symm
        _ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρpos).2 (by linarith)
    have hball : F x ∈ riemannianBallOf G q ρ := hdist
    have hxA : F x ∈ A :=
      ⟨⟨⟨(hF x hx.1).1, subset_closure hball⟩, (hF x hx.1).2.1⟩, subset_closure ⟨x, hx.1, rfl⟩⟩
    exact ⟨⟨F x, hxA⟩, hinj _ (hGFb _) x hx.1 (hGF _)⟩
  exact (isCompact_range hGc).of_isClosed_subset (hFb.inter isClosed_closure) hsub

end RicciFlow.Bamler.Structure
