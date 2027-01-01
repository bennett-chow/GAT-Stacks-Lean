/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastSplittingActionGenSplit
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceContinuityChildren

/-! # (S3′-b-Gen): joint continuity of the past slice action with `k` coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The frozen (S3′-b-Gen) `PastSliceActionContinuityStatementGen'`
(`PastSplittingActionGenSplit.lean`, job J106) is closed by
`pastSliceActionContinuityGen'_of_chartFlow`, the port (`Fin 2 ↦ Fin k`) of the `n = 4` closer
`pastSliceActionContinuity'_of_children`
(`CentredLimitSpacetimeSplittingPastSliceContinuityChildren.lean:271`), over one child with the
binders of (S3′-b-Gen):

* (b-i-Gen) `PastSliceChartFlowStatementGen'`: in a regular chart `c`, near an open time
  `τ₀ < -1/2` and a carrier point `b₀`, the action is a chart flow: there are `ε > 0`, open
  `U ∋ b₀`, open `J ∋ τ₀` and `Φ`, jointly continuous on `J × B(0, ε) × U`, with
  `Ψ_τ(w, c(b, τ)) = c(Φ(τ, w, b), τ)` for `τ ∈ J`, `|w| < ε`, `b ∈ U`
  (port of `PastSliceChartFlowStatement'`, :59 there).

The closer is generic in `k`: `PastSliceActionCoreGen.continuousOn_of_local` (globalization along
the ray `s ↦ s v₀` by the action law) and `pastSliceActionLocalGen'` (local continuity from
(b-i-Gen) through the open embedding `c.toSpaceTime`).

## The `n = 4` leaf from the Gen leaf

At `k = 2` the vocabularies agree definitionally (`pastSliceActionPointGen`,
`pastChartSliceFieldGen`, `PastChartIdentitiesGen'`, `PastSliceLinesGen` are the `Fin k` copies of
the `Fin 2` definitions). `PastSliceActionCore.toGen` converts the core, and
`pastSliceChartFlow'_of_gen` derives the open `n = 4` leaf `PastSliceChartFlowStatement'` from
(b-i-Gen): filling (b-i-Gen) closes (S3′-b) at `n = 4` too
(`pastSliceActionContinuity'_of_chartFlowGen`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (b-i-Gen): the slice action is a chart flow** (Bamler III Theorem 15.50, line 5343;
line 7131; port of `PastSliceChartFlowStatement'`, `Fin 2 ↦ Fin k`). With the binders of
(S3′-b-Gen): in a regular chart `c`, near an open time `τ₀ < -1/2` and `b₀`, there are `ε > 0`,
open `U ∋ b₀`, open `J ∋ τ₀` and `Φ`, jointly continuous on `J × B(0, ε) × U`, with
`Ψ_τ(w, c(b, τ)) = c(Φ(τ, w, b), τ)` for chart times `τ ∈ J`, `|w| < ε`, `b ∈ U`.

*Why true.* By slice smoothness (third clause of `PastChartIdentitiesGen'`) `y∞ₐ ∘ c_τ` is
smooth, and by the `HasDerivAt … 0` clause its chart value does not depend on `τ` on an open
interval `J ∋ τ₀` of open times `< -1/2`; as `g_τ` is a smooth Ricci flow and `∇²y∞ₐ = 0`
(so `∂_τ g_τ(∇y∞ₐ, ·) = -2 Ric(∇y∞ₐ, ·) = 0`), the slice fields
`X^τ_w = Σₐ wₐ ∇^{g_τ}(y∞ₐ ∘ c_τ)` are smooth on the carrier and jointly continuous in
`(τ, w, b)`. Orthonormality gives `|X^τ_w| = |w|`, so for `U` a small ball and `ε` small the
time-`1` flow `Φ(τ, w, b)` of `X^τ_w` stays in the carrier and is jointly continuous (continuous
dependence of ODE solutions on parameters `(τ, w) ∈ ℝ × ℝᵏ` and initial data). The identity with
`Ψ` is a continuation argument in `σ ∈ [0, 1]` for `σ ↦ Ψ(σ w, c(b, τ))`: open by the chart
characterization `integralCurve` of `PastSliceActionCoreGen` at `c(Φ_σ(b), τ)`, the action law
and uniqueness of integral curves of the smooth field; closed since both sides are continuous
into `(X_τ, d_τ)` (`lipschitz`, and the chart slice is a local isometry) and `X_τ` is Hausdorff.
`k` enters only as the dimension of the parameter `w`.
*Check.* `k = 0`: `ball 0 ε = {0}` in `ℝ⁰`; take `U = univ`, `J = c.openTimes ∩ (-∞, -1/2)`,
`Φ(τ, w, b) = b` (continuous); `Ψ_τ(0, c(b, τ)) = c(b, τ)` is `zero`, as `c(b, τ)` lies in
`ℛ_{<-1/2}`. `k = 1`: `Φ(τ, w, ·)` is the time-`w` flow of the single parallel unit field
`∇^{g_τ}(y∞ ∘ c_τ)`, independent of `τ`, continuous by ODE theory.
*`n = 4` counterpart.* `PastSliceChartFlowStatement'`
(`CentredLimitSpacetimeSplittingPastSliceContinuityChildren.lean:59`), OPEN; it follows from this
child by `pastSliceChartFlow'_of_gen`. -/
def PastSliceChartFlowStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (τ₀ : ℝ), τ₀ ∈ c.openTimes → τ₀ < -1 / 2 →
      ∀ b₀ : c.Carrier, ∃ (ε : ℝ) (U : Set c.Carrier) (J : Set ℝ)
        (Φ : ℝ → EuclideanSpace ℝ (Fin k) → c.Carrier → c.Carrier),
        0 < ε ∧ IsOpen U ∧ b₀ ∈ U ∧ IsOpen J ∧ τ₀ ∈ J ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin k) × c.Carrier => Φ p.1 p.2.1 p.2.2)
          (J ×ˢ ball 0 ε ×ˢ U) ∧
        ∀ (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ J → ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε,
          ∀ b ∈ U, pastSliceActionPointGen Ψ w (c.toSpaceTime (b, ⟨τ, hτ⟩)) =
            c.toSpaceTime (Φ τ w b, ⟨τ, hτ⟩)

section Closer

variable {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} {yinf : Fin k → F.SpaceTime → ℝ}
  {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t}

/-- The action point of a past regular point is past regular. -/
theorem PastSliceActionCoreGen.mem_past (hΨ : PastSliceActionCoreGen F yinf Ψ)
    {x : F.SpaceTime} (hx : x ∈ pastRegularPart F) (v : EuclideanSpace ℝ (Fin k)) :
    pastSliceActionPointGen Ψ v x ∈ pastRegularPart F :=
  ⟨hΨ.regular x hx v, hx.2⟩

/-- The action law for action points. -/
theorem PastSliceActionCoreGen.point_add (hΨ : PastSliceActionCoreGen F yinf Ψ)
    {x : F.SpaceTime} (hx : x ∈ pastRegularPart F) (v w : EuclideanSpace ℝ (Fin k)) :
    pastSliceActionPointGen Ψ (v + w) x =
      pastSliceActionPointGen Ψ v (pastSliceActionPointGen Ψ w x) := by
  simp only [pastSliceActionPointGen, hΨ.add x hx]

/-- The action law at `0` for action points. -/
theorem PastSliceActionCoreGen.point_zero (hΨ : PastSliceActionCoreGen F yinf Ψ)
    {x : F.SpaceTime} (hx : x ∈ pastRegularPart F) : pastSliceActionPointGen Ψ 0 x = x := by
  have h := hΨ.zero x hx
  obtain ⟨t, p⟩ := x
  simp only [pastSliceActionPointGen] at h ⊢
  rw [h]

/-- **Translating a continuity point by the action law**: continuity at `(a, x₀)` and at
`(u, Ψ(a, x₀))` give continuity at `(a + u, x₀)`, since `Ψ(w, x) = Ψ(w - a, Ψ(a, x))`. -/
theorem PastSliceActionCoreGen.continuousWithinAt_add (hΨ : PastSliceActionCoreGen F yinf Ψ)
    {a u : EuclideanSpace ℝ (Fin k)} {x₀ : F.SpaceTime} (hx₀ : x₀ ∈ pastRegularPart F)
    (ha : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) (a, x₀))
    (hu : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F)
        (u, pastSliceActionPointGen Ψ a x₀)) :
    ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) (a + u, x₀) := by
  set P := pastRegularPart F
  have hpair : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      (a, q.2)) (univ ×ˢ P) (a + u, x₀) :=
    (continuous_const.prodMk continuous_snd).continuousWithinAt
  have hsnd : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ a q.2) (univ ×ˢ P) (a + u, x₀) :=
    ContinuousWithinAt.comp_of_eq (g := fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (f := fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      (a, q.2)) ha hpair (fun q hq => ⟨mem_univ _, hq.2⟩) rfl
  have hg : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      (q.1 - a, pastSliceActionPointGen Ψ a q.2)) (univ ×ˢ P) (a + u, x₀) :=
    ((continuous_fst.sub continuous_const).continuousWithinAt).prodMk hsnd
  have hcomp := hu.comp_of_eq hg (fun q hq => ⟨mem_univ _, hΨ.mem_past hq.2 a⟩)
    (by simp)
  refine hcomp.congr_of_mem (fun q hq => ?_) ⟨mem_univ _, hx₀⟩
  simp only [Function.comp_apply]
  rw [← hΨ.point_add hq.2, sub_add_cancel]

/-- **Globalization**: local joint continuity near every past regular point gives joint
continuity on `ℝᵏ × ℛ_{<-1/2}`, by connectedness of the ray `s ↦ s v₀`. -/
theorem PastSliceActionCoreGen.continuousOn_of_local (hΨ : PastSliceActionCoreGen F yinf Ψ)
    (hloc : ∀ y₀ ∈ pastRegularPart F, ∃ ε > (0 : ℝ), ∃ N : Set F.SpaceTime, IsOpen N ∧
      y₀ ∈ N ∧ ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε, ∀ y ∈ N ∩ pastRegularPart F,
        ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
          pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) (u, y)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F) := by
  set P := pastRegularPart F
  set A := fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime => pastSliceActionPointGen Ψ q.1 q.2
  rintro ⟨v₀, x₀⟩ ⟨-, hx₀⟩
  set S : Set ℝ := {s | ContinuousWithinAt A (univ ×ˢ P) (s • v₀, x₀)}
  have hT : ∀ s : ℝ, Tendsto (fun s' : ℝ => (s' - s) • v₀) (𝓝 s) (𝓝 0) := fun s => by
    have h : Tendsto (fun s' : ℝ => (s' - s) • v₀) (𝓝 s) (𝓝 ((s - s) • v₀)) :=
      (tendsto_id.sub tendsto_const_nhds).smul_const v₀
    rwa [sub_self, zero_smul] at h
  have hy : ∀ s : ℝ, pastSliceActionPointGen Ψ (s • v₀) x₀ ∈ P := fun s => hΨ.mem_past hx₀ _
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
    set y := pastSliceActionPointGen Ψ (s • v₀) x₀
    have h0 : Tendsto (fun u : EuclideanSpace ℝ (Fin k) => pastSliceActionPointGen Ψ u y)
        (𝓝 0) (𝓝 y) := by
      have hc := hN 0 (mem_ball_self hε) y ⟨hyN, hy s⟩
      have hm : ContinuousWithinAt (fun u : EuclideanSpace ℝ (Fin k) => ((u, y) :
          EuclideanSpace ℝ (Fin k) × F.SpaceTime)) univ 0 :=
        (continuous_id.prodMk continuous_const).continuousWithinAt
      have h := ContinuousWithinAt.comp_of_eq (g := A) hc hm
        (fun u _ => ⟨mem_univ _, hy s⟩) rfl
      rw [continuousWithinAt_univ] at h
      have hz : pastSliceActionPointGen Ψ 0 y = y := hΨ.point_zero (hy s)
      have h' := h.tendsto
      simp only [Function.comp_def, A] at h'
      rwa [hz] at h'
    have hev : ∀ᶠ s' in 𝓝 s, pastSliceActionPointGen Ψ ((s' - s) • v₀) y ∈ N ∧
        (s - s') • v₀ ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε := by
      filter_upwards [(hT s).eventually (h0.eventually (hNo.mem_nhds hyN)),
        (hT s).eventually (ball_mem_nhds 0 hε)] with s' h₁ h₂
      refine ⟨h₁, ?_⟩
      rw [mem_ball_zero_iff, ← neg_sub, neg_smul, norm_neg]
      rwa [dist_zero_right] at h₂
    obtain ⟨s', ⟨hs'N, hs'ε⟩, hs'S⟩ :=
      (hev.and_frequently (mem_closure_iff_frequently.1 hs)).exists
    have hy' : pastSliceActionPointGen Ψ (s' • v₀) x₀ =
        pastSliceActionPointGen Ψ ((s' - s) • v₀) y := by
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

/-- **Local joint continuity from (b-i-Gen)** (port of `pastSliceActionLocal'`): every
`y₀ ∈ ℛ_{<-1/2}` has `ε > 0` and an open `N ∋ y₀` (the chart image of `U × J`) such that the
action is continuous at every `(u, y)` with `|u| < ε` and `y ∈ N ∩ ℛ_{<-1/2}`. -/
theorem pastSliceActionLocalGen' (hB : PastSliceChartFlowStatementGen'.{u}) {k : ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {H : ℝ≥0} (hconc : R.flow.IsHConcentrated H)
    (htimes : R.times = Iic 0) {yinf : Fin k → R.flow.SpaceTime → ℝ}
    (hids : PastChartIdentitiesGen' R.flow yinf)
    (hcont : ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow))
    (hlines : PastSliceLinesGen R.flow yinf)
    {Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t}
    (hΨ : PastSliceActionCoreGen R.flow yinf Ψ) :
    ∀ y₀ ∈ pastRegularPart R.flow, ∃ ε > (0 : ℝ), ∃ N : Set R.flow.SpaceTime, IsOpen N ∧
      y₀ ∈ N ∧ ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε,
        ∀ y ∈ N ∩ pastRegularPart R.flow,
          ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime =>
            pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart R.flow) (u, y) := by
  intro y₀ hy₀
  obtain ⟨c, hct, ⟨⟨b₀, τ₀⟩, rfl⟩⟩ := hy₀.1
  have hτo : (τ₀ : ℝ) ∈ c.openTimes := ⟨τ₀.2, hct⟩
  have hτlt : (τ₀ : ℝ) < -1 / 2 := hy₀.2
  obtain ⟨ε, U, J, Φ, hε, hU, hb₀, hJ, hτJ, hΦc, hΦ⟩ :=
    hB k R hconc htimes yinf hids hcont hlines Ψ hΨ c τ₀ hτo hτlt b₀
  have e := c.isOpenEmbedding_toSpaceTime
  have : Nonempty (c.Carrier × c.times) := ⟨(b₀, τ₀)⟩
  set V : Set (c.Carrier × c.times) := U ×ˢ (Subtype.val ⁻¹' J)
  have hV : IsOpen V := hU.prod (hJ.preimage continuous_subtype_val)
  refine ⟨ε, hε, c.toSpaceTime '' V, e.isOpenMap _ hV, ⟨(b₀, τ₀), ⟨hb₀, hτJ⟩, rfl⟩, ?_⟩
  rintro u hu y ⟨hyN, -⟩
  set W : Set (EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime) :=
    ball (0 : EuclideanSpace ℝ (Fin k)) ε ×ˢ (c.toSpaceTime '' V)
  have hW : IsOpen W := isOpen_ball.prod (e.isOpenMap _ hV)
  have hWq : (u, y) ∈ W := ⟨hu, hyN⟩
  set σ : EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime → c.Carrier × c.times :=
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
  have hkc : ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime =>
      ((Φ (σ q).2 q.1 (σ q).1, (σ q).2) : c.Carrier × c.times)) W := by
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn hσc)
    have hin : ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime =>
        (((σ q).2 : ℝ), q.1, (σ q).1)) W :=
      ((continuous_subtype_val.comp continuous_snd).comp_continuousOn hσc).prodMk
        (continuous_fst.continuousOn.prodMk (continuous_fst.comp_continuousOn hσc))
    exact hΦc.comp hin fun q hq => by
      obtain ⟨⟨h1, h2⟩, -⟩ := hσV q hq
      exact ⟨h2, hq.1, h1⟩
  have hA : ∀ q ∈ W, c.toSpaceTime ((Φ (σ q).2 q.1 (σ q).1, (σ q).2)) =
      pastSliceActionPointGen Ψ q.1 q.2 := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hσV q hq
    have h := hΦ (σ q).2 (σ q).2.2 h2 q.1 hq.1 (σ q).1 h1
    rw [← h3]
    exact h.symm
  have hk : ContinuousAt (fun q : EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime =>
      c.toSpaceTime ((Φ (σ q).2 q.1 (σ q).1, (σ q).2))) (u, y) :=
    e.continuous.continuousAt.comp (hkc.continuousAt (hW.mem_nhds hWq))
  refine (hk.congr ?_).continuousWithinAt
  filter_upwards [hW.mem_nhds hWq] with q hq using hA q hq

/-- **(S3′-b-Gen) over (b-i-Gen)** (port of `pastSliceActionContinuity'_of_children`,
`Fin 2 ↦ Fin k`): the slice action is jointly continuous on `ℝᵏ × ℛ_{<-1/2}`. -/
theorem pastSliceActionContinuityGen'_of_chartFlow (hB : PastSliceChartFlowStatementGen'.{u}) :
    PastSliceActionContinuityStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ
  exact hΨ.continuousOn_of_local (pastSliceActionLocalGen' hB hconc htimes hids hcont hlines hΨ)

/-! ## The `n = 4` leaf from the Gen leaf -/

/-- The `n = 4` slice action core is the Gen core at `k = 2` (the vocabularies agree
definitionally). -/
theorem PastSliceActionCore.toGen {I : Set ℝ} {F : MetricFlow.{u} I}
    {yinf : Fin 2 → F.SpaceTime → ℝ}
    {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t}
    (hΨ : PastSliceActionCore F yinf Ψ) : PastSliceActionCoreGen F yinf Ψ :=
  ⟨hΨ.regular, hΨ.zero, hΨ.add, hΨ.lipschitz, hΨ.shift, hΨ.integralCurve⟩

/-- **The open `n = 4` leaf (b-i) from (b-i-Gen)** at `k = 2`. -/
theorem pastSliceChartFlow'_of_gen (hB : PastSliceChartFlowStatementGen'.{u}) :
    PastSliceChartFlowStatement'.{u} := by
  intro R H hconc htimes yinf hids hcont hlines Ψ hΨ c τ₀ hτ₀ hτlt b₀
  exact hB 2 R hconc htimes yinf hids hcont hlines Ψ hΨ.toGen c τ₀ hτ₀ hτlt b₀

/-- **(S3′-b) at `n = 4` over (b-i-Gen)**. -/
theorem pastSliceActionContinuity'_of_chartFlowGen (hB : PastSliceChartFlowStatementGen'.{u}) :
    PastSliceActionContinuityStatement'.{u} :=
  pastSliceActionContinuity'_of_children (pastSliceChartFlow'_of_gen hB)

/-! ## (b-i-Gen) over two children

(b-i-Gen) splits into an ODE statement about the chart slice fields alone and an identification
of their integral curves with the action:

* (b-i-1-Gen) `PastChartSliceFlowStatementGen'`: a jointly continuous local flow `Φ` of the chart
  slice fields `X^τ_w = pastChartSliceFieldGen … τ w` near `(τ₀, 0, b₀)`, with
  `s ↦ Φ(τ, s w, b)` an integral curve of `X^τ_w` through `b` while `|s w| < ε`.
* (b-i-2-Gen) `PastSliceActionChartCurveStatementGen'`: along any integral curve `γ` of `X^τ_w`
  through `b` on an open preconnected `S ∋ 0`, `Ψ_τ(s w, c(b, τ)) = c(γ(s), τ)` for `s ∈ S`.

`pastSliceChartFlowGen'_of_children` evaluates (b-i-2-Gen) at `s = 1` on
`S = {s | s w ∈ B(0, ε)}` (open, convex, contains `0` and `1`). -/

/-- **Child (b-i-1-Gen): the chart slice fields have a jointly continuous local flow** (Bamler III
Theorem 15.50, line 5343; line 7131). With the binders of (S3′-b-Gen) that concern `y∞` only: in a
regular chart `c`, near an open time `τ₀ < -1/2` and `b₀`, there are `ε > 0`, open `U ∋ b₀`, open
`J ∋ τ₀` inside the open chart times `< -1/2`, and `Φ`, jointly continuous on
`J × B(0, ε) × U`, with `Φ(τ, 0, b) = b` and `s ↦ Φ(τ, s w, b)` an integral curve of
`X^τ_w = Σₐ wₐ ∇^{g_τ}(y∞ₐ ∘ c_τ)` on `{s | |s w| < ε}`.

*Why true.* `Φ(τ, w, ·)` is the time-`1` flow of `X^τ_w`; as `X^τ_{s w} = s X^τ_w`, the time-`1`
flow of `X^τ_{s w}` is the time-`s` flow of `X^τ_w`, an integral curve in `s`. The field is
smooth on the carrier (third clause of `PastChartIdentitiesGen'` and smoothness of `g_τ`), depends
continuously on `τ` (in fact not at all: `∂_τ y∞ = 0` and `Ric(∇y∞) = 0`), and
`|X^τ_w|_{g_τ} = |w|` by orthonormality, so for `U` a small `g_{τ₀}`-ball, `ε` small and `J` a
short interval (the open chart times `< -1/2` form a neighbourhood of `τ₀`, since
`R.times = Iic 0`) the flow lines of length `< ε` stay in a compact part of the carrier; joint
continuity is continuous dependence of ODE solutions on parameters `(τ, w)` and initial data.
*Check.* `k = 0`: `B(0, ε) = {0}`, `U = univ`, `J = c.openTimes ∩ (-∞, -1/2)`, `Φ(τ, w, b) = b`;
the field is the empty sum `0` and the constant curve is integral. `k = 1`: the flow of one smooth
unit field, with the scalar parameter `w`. -/
def PastChartSliceFlowStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf →
    ∀ (c : R.flow.RegularChart) (τ₀ : ℝ), τ₀ ∈ c.openTimes → τ₀ < -1 / 2 →
    ∀ b₀ : c.Carrier, ∃ (ε : ℝ) (U : Set c.Carrier) (J : Set ℝ)
      (Φ : ℝ → EuclideanSpace ℝ (Fin k) → c.Carrier → c.Carrier),
      0 < ε ∧ IsOpen U ∧ b₀ ∈ U ∧ IsOpen J ∧ τ₀ ∈ J ∧ J ⊆ c.openTimes ∩ Iio (-1 / 2) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin k) × c.Carrier => Φ p.1 p.2.1 p.2.2)
        (J ×ˢ ball 0 ε ×ˢ U) ∧
      ∀ (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ J → ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε,
        ∀ b ∈ U, Φ τ 0 b = b ∧
          IsMIntegralCurveOn (fun s : ℝ => Φ τ (s • w) b)
            (pastChartSliceFieldGen R.flow yinf c hτ w)
            {s : ℝ | s • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε}

/-- **Child (b-i-2-Gen): integral curves of the chart slice field are action orbits** (Bamler III
Theorem 15.50, line 5343; line 7131). With the binders of (S3′-b-Gen): in a regular chart `c` at
an open time `τ < -1/2`, if `γ` is an integral curve of `X^τ_w = pastChartSliceFieldGen … τ w` on
an open preconnected `S ∋ 0` with `γ(0) = b`, then `Ψ_τ(s w, c(b, τ)) = c(γ(s), τ)` for `s ∈ S`.

*Why true.* Continuation in `s ∈ S`: the agreement set contains `0` (`zero`; `c(b, τ)` is a past
regular point). It is open in `S`: at an agreement point `s`, the `integralCurve` field of
`PastSliceActionCoreGen` at `γ(s)` gives an integral curve `γ'` through `γ(s)` with
`Ψ_τ(r w, c(γ(s), τ)) = c(γ'(r), τ)` near `r = 0`; by the action law the left side is
`Ψ_τ((s + r) w, c(b, τ))`, and `γ' = γ(s + ·)` near `0` by uniqueness of integral curves of the
smooth field `X^τ_w` on the Hausdorff carrier. It is closed in `S`: `s ↦ Ψ_τ(s w, c(b, τ))` is
`|w|`-Lipschitz into `(X_τ, d_τ)` (`lipschitz`), `s ↦ c(γ(s), τ)` is continuous into `X_τ`
(the chart slice is a local isometry), and `X_τ` is Hausdorff. `S` is preconnected.
*Check.* `k = 0`: `X^τ_0 = 0`, so `γ ≡ b` on the preconnected `S`, and `Ψ_τ(0, c(b, τ)) =
c(b, τ)` is `zero`. `k = 1`: the orbit of the one-parameter action is the flow line of the single
field `w ∇y∞`. -/
def PastSliceActionChartCurveStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c.openTimes), τ < -1 / 2 →
      ∀ (b : c.Carrier) (w : EuclideanSpace ℝ (Fin k)) (γ : ℝ → c.Carrier) (S : Set ℝ),
        IsOpen S → IsPreconnected S → (0 : ℝ) ∈ S → γ 0 = b →
        IsMIntegralCurveOn γ (pastChartSliceFieldGen R.flow yinf c hτ.1 w) S →
        ∀ s ∈ S, pastSliceActionPointGen Ψ (s • w) (c.toSpaceTime (b, ⟨τ, hτ.1⟩)) =
          c.toSpaceTime (γ s, ⟨τ, hτ.1⟩)

/-- **(b-i-Gen) over (b-i-1-Gen) and (b-i-2-Gen)**: the flow of (b-i-1-Gen), read at `s = 1`
through (b-i-2-Gen) on `S = {s | s w ∈ B(0, ε)}`. -/
theorem pastSliceChartFlowGen'_of_children (hF : PastChartSliceFlowStatementGen'.{u})
    (hI : PastSliceActionChartCurveStatementGen'.{u}) : PastSliceChartFlowStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ c τ₀ hτ₀ hlt b₀
  obtain ⟨ε, U, J, Φ, hε, hU, hb₀, hJ, hτJ, hJsub, hΦc, hΦ⟩ :=
    hF k R hconc htimes yinf hids c τ₀ hτ₀ hlt b₀
  refine ⟨ε, U, J, Φ, hε, hU, hb₀, hJ, hτJ, hΦc, ?_⟩
  intro τ hτ hτJ' w hw b hb
  have hτo : τ ∈ c.openTimes := (hJsub hτJ').1
  have hτl : τ < -1 / 2 := (hJsub hτJ').2
  obtain ⟨h0, hcurve⟩ := hΦ τ hτ hτJ' w hw b hb
  set S : Set ℝ := {s : ℝ | s • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε} with hSdef
  have hSo : IsOpen S := isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hSc : Convex ℝ S := by
    intro s₁ h₁ s₂ h₂ a₁ a₂ ha₁ ha₂ ha
    change (a₁ • s₁ + a₂ • s₂) • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε
    rw [add_smul, smul_assoc, smul_assoc]
    exact convex_ball (0 : EuclideanSpace ℝ (Fin k)) ε h₁ h₂ ha₁ ha₂ ha
  have h0S : (0 : ℝ) ∈ S := by
    change (0 : ℝ) • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε
    rw [zero_smul]
    exact mem_ball_self hε
  have h1S : (1 : ℝ) ∈ S := by
    change (1 : ℝ) • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε
    rwa [one_smul]
  have hγ0 : (fun s : ℝ => Φ τ (s • w) b) 0 = b := by
    simp only [zero_smul, h0]
  have h := hI k R hconc htimes yinf hids hcont hlines Ψ hΨ c τ hτo hτl b w _ S hSo
    hSc.isPreconnected h0S hγ0 hcurve 1 h1S
  simpa only [one_smul] using h

/-- **(S3′-b-Gen) over (b-i-1-Gen) and (b-i-2-Gen)**. -/
theorem pastSliceActionContinuityGen'_of_children (hF : PastChartSliceFlowStatementGen'.{u})
    (hI : PastSliceActionChartCurveStatementGen'.{u}) :
    PastSliceActionContinuityStatementGen'.{u} :=
  pastSliceActionContinuityGen'_of_chartFlow (pastSliceChartFlowGen'_of_children hF hI)

/-- **(S3′-b) at `n = 4` over (b-i-1-Gen) and (b-i-2-Gen)**. -/
theorem pastSliceActionContinuity'_of_genChildren (hF : PastChartSliceFlowStatementGen'.{u})
    (hI : PastSliceActionChartCurveStatementGen'.{u}) :
    PastSliceActionContinuityStatement'.{u} :=
  pastSliceActionContinuity'_of_chartFlowGen (pastSliceChartFlowGen'_of_children hF hI)

end RicciFlow.Bamler.Structure
