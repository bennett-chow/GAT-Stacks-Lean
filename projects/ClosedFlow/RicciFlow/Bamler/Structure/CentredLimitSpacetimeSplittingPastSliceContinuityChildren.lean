/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSplittingActionChildren

/-! # Children of (S3′-b): joint continuity of the past slice action

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The frozen (S3′-b) `PastSliceActionContinuityStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`) is closed by
`pastSliceActionContinuity'_of_children` over one child with the binders of (S3′-b):

* (b-i) `PastSliceChartFlowStatement'`: in a regular chart `c`, near an open time `τ₀ < -1/2`
  and a carrier point `b₀`, the action is a chart flow: there are `ε > 0`, open `U ∋ b₀`, open
  `J ∋ τ₀` and `Φ`, jointly continuous on `J × B(0, ε) × U`, with
  `Ψ_τ(w, c(b, τ)) = c(Φ(τ, w, b), τ)` for `τ ∈ J`, `|w| < ε`, `b ∈ U`.

## The closer

`pastSliceActionLocal'` turns (b-i) into local joint continuity: every `y₀ ∈ ℛ_{<-1/2}` has
`ε > 0` and an open `N ∋ y₀` (the chart image of `U × J`, open since `c` is an open
embedding) such that the action is continuous at every `(u, y)` with `|u| < ε`, `y ∈ N`. The
globalization is a connectedness argument along the ray `s ↦ s v₀`: the set of `s ∈ ℝ` at which
the action is continuous at `(s v₀, x₀)` contains `0`, and is open and closed, by the action
law `Ψ(w, x) = Ψ(w - a, Ψ(a, x))` (`continuousWithinAt_add_of_continuousWithinAt`). Closedness
uses the continuity of `u ↦ Ψ(u, y)` at `0`, which the local statement contains.

## Refutation pass (checked by hand)

* (b-i) True. By slice smoothness `y∞ ∘ c_τ` is smooth, and by the `HasDerivAt … 0` clause it
  does not depend on `τ` on an open interval `J ∋ τ₀` of open times `< -1/2`; as `g_τ` is a
  smooth Ricci flow, the slice fields `X^τ_w = Σ wₐ ∇^{g_τ}(y∞ₐ ∘ c_τ)` are smooth in the carrier
  and jointly continuous in `(τ, w, b)` (in fact independent of `τ`, as `Ric(∇y∞) = 0` from
  `∇²y∞ = 0`). Orthonormality gives `|X^τ_w| = |w|`, so for `U` a small ball and `ε` small the
  time-`1` flow `Φ(τ, w, b)` of `X^τ_w` exists in the carrier, jointly continuous (continuous
  dependence on parameters and initial data). The identity with `Ψ` is a continuation argument
  in `σ ∈ [0, 1]` for `σ ↦ Ψ(σ w, c(b, τ))`: open by the chart characterization of
  `PastSliceActionCore` at `c(Φ_σ(b), τ)`, the action law and uniqueness of integral curves of
  the smooth field; closed since both sides are continuous into `(X_τ, d_τ)` (the `lipschitz`
  field, and the local isometry of the chart slice) and `X_τ` is Hausdorff.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (b-i): the slice action is a chart flow** (Theorem 15.50, line 5343). With the
binders of (S3′-b): in a regular chart `c`, near an open time `τ₀ < -1/2` and `b₀`, there are
`ε > 0`, open `U ∋ b₀`, open `J ∋ τ₀` and `Φ`, jointly continuous on `J × B(0, ε) × U`, with
`Ψ_τ(w, c(b, τ)) = c(Φ(τ, w, b), τ)` for chart times `τ ∈ J`, `|w| < ε`, `b ∈ U`. -/
def PastSliceChartFlowStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (τ₀ : ℝ), τ₀ ∈ c.openTimes → τ₀ < -1 / 2 →
      ∀ b₀ : c.Carrier, ∃ (ε : ℝ) (U : Set c.Carrier) (J : Set ℝ)
        (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → c.Carrier → c.Carrier),
        0 < ε ∧ IsOpen U ∧ b₀ ∈ U ∧ IsOpen J ∧ τ₀ ∈ J ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × c.Carrier => Φ p.1 p.2.1 p.2.2)
          (J ×ˢ ball 0 ε ×ˢ U) ∧
        ∀ (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ J → ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ∀ b ∈ U, pastSliceActionPoint Ψ w (c.toSpaceTime (b, ⟨τ, hτ⟩)) =
            c.toSpaceTime (Φ τ w b, ⟨τ, hτ⟩)

section Closer

variable {I : Set ℝ} {F : MetricFlow.{u} I} {yinf : Fin 2 → F.SpaceTime → ℝ}
  {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t}

/-- The action point of a past regular point is past regular. -/
theorem PastSliceActionCore.mem_past (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) (v : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionPoint Ψ v x ∈ pastRegularPart F :=
  ⟨hΨ.regular x hx v, hx.2⟩

/-- The action law for action points. -/
theorem PastSliceActionCore.point_add (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) (v w : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionPoint Ψ (v + w) x =
      pastSliceActionPoint Ψ v (pastSliceActionPoint Ψ w x) := by
  simp only [pastSliceActionPoint, hΨ.add x hx]

/-- The action law at `0` for action points. -/
theorem PastSliceActionCore.point_zero (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) : pastSliceActionPoint Ψ 0 x = x := by
  have h := hΨ.zero x hx
  obtain ⟨t, p⟩ := x
  simp only [pastSliceActionPoint] at h ⊢
  rw [h]

/-- **Translating a continuity point by the action law**: continuity at `(a, x₀)` and at
`(u, Ψ(a, x₀))` give continuity at `(a + u, x₀)`, since `Ψ(w, x) = Ψ(w - a, Ψ(a, x))`. -/
theorem PastSliceActionCore.continuousWithinAt_add (hΨ : PastSliceActionCore F yinf Ψ)
    {a u : EuclideanSpace ℝ (Fin 2)} {x₀ : F.SpaceTime} (hx₀ : x₀ ∈ pastRegularPart F)
    (ha : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) (a, x₀))
    (hu : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F)
        (u, pastSliceActionPoint Ψ a x₀)) :
    ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) (a + u, x₀) := by
  set P := pastRegularPart F
  have hpair : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      (a, q.2)) (univ ×ˢ P) (a + u, x₀) :=
    (continuous_const.prodMk continuous_snd).continuousWithinAt
  have hsnd : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ a q.2) (univ ×ˢ P) (a + u, x₀) :=
    ContinuousWithinAt.comp_of_eq (g := fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (f := fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      (a, q.2)) ha hpair (fun q hq => ⟨mem_univ _, hq.2⟩) rfl
  have hg : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      (q.1 - a, pastSliceActionPoint Ψ a q.2)) (univ ×ˢ P) (a + u, x₀) :=
    ((continuous_fst.sub continuous_const).continuousWithinAt).prodMk hsnd
  have hcomp := hu.comp_of_eq hg (fun q hq => ⟨mem_univ _, hΨ.mem_past hq.2 a⟩)
    (by simp)
  refine hcomp.congr_of_mem (fun q hq => ?_) ⟨mem_univ _, hx₀⟩
  simp only [Function.comp_apply]
  rw [← hΨ.point_add hq.2, sub_add_cancel]

/-- **Globalization**: local joint continuity near every past regular point gives joint
continuity on `ℝ² × ℛ_{<-1/2}`, by connectedness of the ray `s ↦ s v₀`. -/
theorem PastSliceActionCore.continuousOn_of_local (hΨ : PastSliceActionCore F yinf Ψ)
    (hloc : ∀ y₀ ∈ pastRegularPart F, ∃ ε > (0 : ℝ), ∃ N : Set F.SpaceTime, IsOpen N ∧
      y₀ ∈ N ∧ ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε, ∀ y ∈ N ∩ pastRegularPart F,
        ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
          pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) (u, y)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) := by
  set P := pastRegularPart F
  set A := fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime => pastSliceActionPoint Ψ q.1 q.2
  rintro ⟨v₀, x₀⟩ ⟨-, hx₀⟩
  set S : Set ℝ := {s | ContinuousWithinAt A (univ ×ˢ P) (s • v₀, x₀)}
  have hT : ∀ s : ℝ, Tendsto (fun s' : ℝ => (s' - s) • v₀) (𝓝 s) (𝓝 0) := fun s => by
    have h : Tendsto (fun s' : ℝ => (s' - s) • v₀) (𝓝 s) (𝓝 ((s - s) • v₀)) :=
      (tendsto_id.sub tendsto_const_nhds).smul_const v₀
    rwa [sub_self, zero_smul] at h
  have hy : ∀ s : ℝ, pastSliceActionPoint Ψ (s • v₀) x₀ ∈ P := fun s => hΨ.mem_past hx₀ _
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    obtain ⟨ε, hε, N, -, hyN, hN⟩ := hloc _ (hy s)
    filter_upwards [(hT s).eventually (ball_mem_nhds 0 hε)] with s' hs'
    have h := hΨ.continuousWithinAt_add hx₀ hs (hN _ hs' _ ⟨hyN, hy s⟩)
    have he : s • v₀ + (s' - s) • v₀ = s' • v₀ := by rw [sub_smul]; abel
    rwa [he] at h
  have hclosed : IsClosed S := by
    refine closure_subset_iff_isClosed.1 fun s hs => ?_
    obtain ⟨ε, hε, N, hNo, hyN, hN⟩ := hloc _ (hy s)
    set y := pastSliceActionPoint Ψ (s • v₀) x₀
    have h0 : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) => pastSliceActionPoint Ψ u y)
        (𝓝 0) (𝓝 y) := by
      have hc := hN 0 (mem_ball_self hε) y ⟨hyN, hy s⟩
      have hm : ContinuousWithinAt (fun u : EuclideanSpace ℝ (Fin 2) => ((u, y) :
          EuclideanSpace ℝ (Fin 2) × F.SpaceTime)) univ 0 :=
        (continuous_id.prodMk continuous_const).continuousWithinAt
      have h := ContinuousWithinAt.comp_of_eq (g := A) hc hm
        (fun u _ => ⟨mem_univ _, hy s⟩) rfl
      rw [continuousWithinAt_univ] at h
      have hz : pastSliceActionPoint Ψ 0 y = y := hΨ.point_zero (hy s)
      have h' := h.tendsto
      simp only [Function.comp_def, A] at h'
      rwa [hz] at h'
    have hev : ∀ᶠ s' in 𝓝 s, pastSliceActionPoint Ψ ((s' - s) • v₀) y ∈ N ∧
        (s - s') • v₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      filter_upwards [(hT s).eventually (h0.eventually (hNo.mem_nhds hyN)),
        (hT s).eventually (ball_mem_nhds 0 hε)] with s' h₁ h₂
      refine ⟨h₁, ?_⟩
      rw [mem_ball_zero_iff, ← neg_sub, neg_smul, norm_neg]
      rwa [dist_zero_right] at h₂
    obtain ⟨s', ⟨hs'N, hs'ε⟩, hs'S⟩ :=
      (hev.and_frequently (mem_closure_iff_frequently.1 hs)).exists
    have hy' : pastSliceActionPoint Ψ (s' • v₀) x₀ =
        pastSliceActionPoint Ψ ((s' - s) • v₀) y := by
      rw [← hΨ.point_add hx₀, ← add_smul, sub_add_cancel]
    have hc := hN _ hs'ε _ ⟨hy' ▸ hs'N, hy s'⟩
    have h := hΨ.continuousWithinAt_add hx₀ hs'S hc
    have he : s' • v₀ + (s - s') • v₀ = s • v₀ := by rw [← add_smul, add_sub_cancel]
    rw [he] at h
    exact h
  have h0S : (0 : ℝ) ∈ S := by
    obtain ⟨ε, hε, N, -, hxN, hN⟩ := hloc _ hx₀
    have h := hN 0 (mem_ball_self hε) x₀ ⟨hxN, hx₀⟩
    simpa [S] using h
  have hS : S = univ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0S⟩)
  have h1 : (1 : ℝ) ∈ S := hS ▸ mem_univ _
  simpa [S] using h1

end Closer

/-- **Local joint continuity from (b-i)**: every `y₀ ∈ ℛ_{<-1/2}` has `ε > 0` and an open
`N ∋ y₀` (the chart image of `U × J`) such that the action is continuous at every `(u, y)` with
`|u| < ε` and `y ∈ N ∩ ℛ_{<-1/2}`. -/
theorem pastSliceActionLocal' (hB : PastSliceChartFlowStatement'.{u})
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {H : ℝ≥0} (hconc : R.flow.IsHConcentrated H)
    (htimes : R.times = Iic 0) {yinf : Fin 2 → R.flow.SpaceTime → ℝ}
    (hids : PastChartIdentities' R.flow yinf)
    (hcont : ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow))
    (hlines : PastSliceLines R.flow yinf)
    {Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t}
    (hΨ : PastSliceActionCore R.flow yinf Ψ) :
    ∀ y₀ ∈ pastRegularPart R.flow, ∃ ε > (0 : ℝ), ∃ N : Set R.flow.SpaceTime, IsOpen N ∧
      y₀ ∈ N ∧ ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
        ∀ y ∈ N ∩ pastRegularPart R.flow,
          ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime =>
            pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart R.flow) (u, y) := by
  intro y₀ hy₀
  obtain ⟨c, hct, ⟨⟨b₀, τ₀⟩, rfl⟩⟩ := hy₀.1
  have hτo : (τ₀ : ℝ) ∈ c.openTimes := ⟨τ₀.2, hct⟩
  have hτlt : (τ₀ : ℝ) < -1 / 2 := hy₀.2
  obtain ⟨ε, U, J, Φ, hε, hU, hb₀, hJ, hτJ, hΦc, hΦ⟩ :=
    hB R hconc htimes yinf hids hcont hlines Ψ hΨ c τ₀ hτo hτlt b₀
  have e := c.isOpenEmbedding_toSpaceTime
  have : Nonempty (c.Carrier × c.times) := ⟨(b₀, τ₀)⟩
  set V : Set (c.Carrier × c.times) := U ×ˢ (Subtype.val ⁻¹' J)
  have hV : IsOpen V := hU.prod (hJ.preimage continuous_subtype_val)
  refine ⟨ε, hε, c.toSpaceTime '' V, e.isOpenMap _ hV, ⟨(b₀, τ₀), ⟨hb₀, hτJ⟩, rfl⟩, ?_⟩
  rintro u hu y ⟨hyN, -⟩
  set W : Set (EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime) :=
    ball (0 : EuclideanSpace ℝ (Fin 2)) ε ×ˢ (c.toSpaceTime '' V)
  have hW : IsOpen W := isOpen_ball.prod (e.isOpenMap _ hV)
  have hWq : (u, y) ∈ W := ⟨hu, hyN⟩
  set σ : EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime → c.Carrier × c.times :=
    fun q => (e.toOpenPartialHomeomorph c.toSpaceTime).symm q.2
  have hσV : ∀ q ∈ W, σ q ∈ V ∧ c.toSpaceTime (σ q) = q.2 := by
    rintro q ⟨-, p, hp, hpq⟩
    have hσp : σ q = p := by
      simp only [σ, ← hpq]
      exact e.toOpenPartialHomeomorph_left_inv c.toSpaceTime
    rw [hσp]
    exact ⟨hp, hpq⟩
  have hσc : ContinuousOn σ W := by
    refine (e.toOpenPartialHomeomorph c.toSpaceTime).continuousOn_symm.comp
      continuous_snd.continuousOn fun q hq => ?_
    obtain ⟨-, p, -, hpq⟩ := hq
    rw [e.toOpenPartialHomeomorph_target]
    exact ⟨p, hpq⟩
  have hkc : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime =>
      ((Φ (σ q).2 q.1 (σ q).1, (σ q).2) : c.Carrier × c.times)) W := by
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn hσc)
    have hin : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime =>
        (((σ q).2 : ℝ), q.1, (σ q).1)) W :=
      ((continuous_subtype_val.comp continuous_snd).comp_continuousOn hσc).prodMk
        (continuous_fst.continuousOn.prodMk (continuous_fst.comp_continuousOn hσc))
    exact hΦc.comp hin fun q hq => by
      obtain ⟨⟨h1, h2⟩, -⟩ := hσV q hq
      exact ⟨h2, hq.1, h1⟩
  have hA : ∀ q ∈ W, c.toSpaceTime ((Φ (σ q).2 q.1 (σ q).1, (σ q).2)) =
      pastSliceActionPoint Ψ q.1 q.2 := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hσV q hq
    have h := hΦ (σ q).2 (σ q).2.2 h2 q.1 hq.1 (σ q).1 h1
    rw [← h3]
    exact h.symm
  have hk : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime =>
      c.toSpaceTime ((Φ (σ q).2 q.1 (σ q).1, (σ q).2))) (u, y) :=
    e.continuous.continuousAt.comp (hkc.continuousAt (hW.mem_nhds hWq))
  refine (hk.congr ?_).continuousWithinAt
  filter_upwards [hW.mem_nhds hWq] with q hq using hA q hq

/-- **(S3′-b) over (b-i)**: the slice action is jointly continuous on `ℝ² × ℛ_{<-1/2}`. -/
theorem pastSliceActionContinuity'_of_children (hB : PastSliceChartFlowStatement'.{u}) :
    PastSliceActionContinuityStatement'.{u} := by
  intro R H hconc htimes yinf hids hcont hlines Ψ hΨ
  exact hΨ.continuousOn_of_local (pastSliceActionLocal' hB hconc htimes hids hcont hlines hΨ)


end RicciFlow.Bamler.Structure
