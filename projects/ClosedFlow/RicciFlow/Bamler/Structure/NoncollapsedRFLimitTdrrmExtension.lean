/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmExists
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmUnique
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # The extension child of `Lem_tdrrm`, over two local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4815 (the countable
set `Q`) and l.4834–4860 (the extension claim). `NoncollapsedRFLimitTdrrmExtensionStatement` is
closed over the smooth child `NoncollapsedRFLimitTdrrmSmoothStatement` (taken as a hypothesis,
proved elsewhere) and two local children:

* `NoncollapsedRFLimitTdrrmRadiusModulusStatement` (l.4836–4846): at a point of `ℛ*(κ)`, the
  radii along a converging family are uniformly close to those along any family converging to a
  nearby point (`r_Rm` is `1`-Lipschitz in space with `|∂_t r_Rm²| ≤ C(n)`, and the maps `ψ_i`
  are almost isometric near the point);
* `NoncollapsedRFLimitTdrrmNeighbourhoodStatement` (l.4848–4859, Bamler II `SYNConvParabNbhd`):
  near a point `x ∈ ℛ`, a converging family of radius `> ε` at a nearby point yields row points
  converging to `x` with a positive `liminf` of radii.

Proved here: the choice of `Q` countable and dense in `ℛ` (`ℛ` is second countable,
`secondCountableTopology_regularPart_of_ordConnected`), the limit at points of `ℛ*(κ)` (the
modulus child against a nearby point of `Q`, then the proved uniqueness child), and the value
`0` off `ℛ*(κ)` (a further subsequence `η` with radii `> ε` puts `x ∈ ℛ*(κ ∘ η) ⊆ ℛ`; a nearby
`q ∈ Q` then has hereditary value `> ε / 2`, and the neighbourhood child with the smooth child
put `x ∈ ℛ*(κ)`).

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement` and `ℛ = ℛ*` are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child: the radius modulus at a point of `ℛ*(κ)`** (l.4836–4846). Along a strict
subsequence `κ`, let `x ∈ ℛ*(κ)` and let row points `ys` converge to `x` along `κ`. For every
`ε > 0` there is a neighbourhood `U` of `x` such that, for every `q ∈ U` and every family `zs`
converging to `q` along `κ`, eventually `|r_Rm(ys_k) - r_Rm(zs_k)| ≤ ε` (in `[0, ∞]`).

*Why true.* By Lemma 9.23 (the uniform chart clause used in `noncollapsedRFLimitTdrrmUnique`) a
fixed neighbourhood `W` of `x` is covered, along a further subsequence of every subsequence, by a
convergence chart whose maps `ψ_k` are eventually `2`-Lipschitz (Bamler II, Theorem 9.21 (a)).
Take `U ⊆ W` of small chart diameter and time width. Families converging to `x` and `q ∈ U` are
eventually close to `ψ_k` of chart points (`convergesIff_self`); the row charts keep their points
of `M_i` on time windows (`row_chart_worldline`), so the row distance at one time is eventually
`< 2 diam U + o(1)` and the time gap is `< width U + o(1)`. `r_Rm` is `1`-Lipschitz in space with
`|∂_t r_Rm²| ≤ C(n)` (`curvatureRadius_liminf_limsup_eq_of_tendsto`), which gives the bound for
`U` small; by the sub-subsequence principle it holds along `κ`. If a row is flat all its radii
are `⊤`, and both inequalities hold trivially. -/
def NoncollapsedRFLimitTdrrmRadiusModulusStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ), StrictMono κ → ∀ x ∈ L.tdrrmSmoothSet hS hIn κ,
    ∀ ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
    L.TdrrmConverges κ x ys → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U ∈ 𝓝 x, ∀ q ∈ U,
      ∀ zs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
      L.TdrrmConverges κ q zs →
      ∀ᶠ k in atTop, L.rowRadius (κ k) (ys k) ≤ L.rowRadius (κ k) (zs k) + ε ∧
        L.rowRadius (κ k) (zs k) ≤ L.rowRadius (κ k) (ys k) + ε

/-- **Child: smooth parabolic neighbourhoods near a regular point** (l.4848–4859, Bamler II
`SYNConvParabNbhd`, Theorem 9.24). Along a strict subsequence `κ`, let `x ∈ ℛ*(κ ∘ η)` for a
further strict subsequence `η` (so `x ∈ ℛ`), and `ε > 0`.
There is a neighbourhood `U` of `x` such that, if some family `zs` converges along `κ` to a point
`q ∈ U` with eventually `r_Rm(zs_k) > ε`, then some family `ws` converges to `x` along `κ` with
`liminf_k r_Rm(ws_k) > 0`.

*Why true.* Take `U` a product chart neighbourhood of `x` in `ℛ` of spatial diameter and time
width small compared with `ε`. The rows are compact smooth Ricci flows, so `P(zs_k; ε)` is
unscathed with `|Rm| ≤ ε⁻²`, and with the noncollapsing (2.13) Theorem 9.24 gives smooth
convergence on the limit neighbourhood `P*(q; c ε)`, which contains `x` (it is near `q` in a
chart of `ℛ`, and the worldline of `q` survives across the chart's time window). The images
`ws_k` of `x` under the convergence maps converge to `x` and lie in `P(zs_k; ε / 2)`, so
`r_Rm(ws_k) ≥ ε / 4` for large `k`. -/
def NoncollapsedRFLimitTdrrmNeighbourhoodStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (_hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (_hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ η : ℕ → ℕ), StrictMono κ → StrictMono η → ∀ x ∈ L.tdrrmSmoothSet _hS _hIn (κ ∘ η),
    ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U ∈ 𝓝 x, ∀ q ∈ U,
      ∀ zs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
      L.TdrrmConverges κ q zs → (∀ᶠ k in atTop, ε < L.rowRadius (κ k) (zs k)) →
      ∃ ws : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
        L.TdrrmConverges κ x ws ∧ 0 < liminf (fun k => L.rowRadius (κ k) (ws k)) atTop

/-! ## Two lemmas -/

/-- **`ℛ*(κ) ⊆ ℛ`**: the domain clause of Lemma 9.23 (`lemma923_chart_uniform_bounded`), as in
`noncollapsedRFLimitTdrrmUnique`. -/
theorem tdrrmSmoothSet_subset_regularPart
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {x : L.flow.SpaceTime}
    (hx : x ∈ L.tdrrmSmoothSet hS hIn κ) : x ∈ L.flow.regularPart := by
  have hS' := hS.comp_strictMono hκ
  have htL : (x.time : ℝ) ∈ limitTimes Tinf := L.limit.subset x.time.2
  exact (lemma923_chart_uniform_bounded hS' _ _ _ x hx (limitTimes_exists_gt htL)).1

/-- **A countable set dense in `ℛ`** (l.4815): `ℛ` is second countable. -/
theorem exists_countable_dense_regularPart
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    ∃ Q : Set L.flow.SpaceTime, Q.Countable ∧ L.flow.regularPart ⊆ closure Q := by
  have : SecondCountableTopology L.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected L.ordConnected L.nontrivial
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense L.flow.regularPart
  refine ⟨Subtype.val '' D, hDc.image _, fun x hx => ?_⟩
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hDd ⟨x, hx⟩, rfl⟩

/-! ## The assembly -/

/-- **`NoncollapsedRFLimitTdrrmExtensionStatement` over the smooth child and two local
children.** `Q` is countable and dense in `ℛ`. At `x ∈ ℛ*(κ)` the modulus child against a nearby
`q ∈ Q` gives `limsup ≤ liminf + ε` for one converging family, and the uniqueness child carries
the limit to every family. Off `ℛ*(κ)` the limit is `0`: otherwise a further subsequence `η` has
radii `> e`, so `x ∈ ℛ*(κ ∘ η) ⊆ ℛ` (smooth child); a nearby `q ∈ Q` has hereditary value `> e/2`
(modulus child along `κ ∘ η`), and the neighbourhood child with the smooth child put
`x ∈ ℛ*(κ)`. -/
theorem noncollapsedRFLimitTdrrmExtension_of_children
    (hsm : NoncollapsedRFLimitTdrrmSmoothStatement)
    (hmod : NoncollapsedRFLimitTdrrmRadiusModulusStatement)
    (hnb : NoncollapsedRFLimitTdrrmNeighbourhoodStatement) :
    NoncollapsedRFLimitTdrrmExtensionStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense_regularPart L
  refine ⟨Q, hQc, fun κ hκ hQ => ?_⟩
  have hnear : ∀ x ∈ L.flow.regularPart, ∀ U ∈ 𝓝 x, ∃ q ∈ U,
      ∃ v : ℝ≥0∞, Hered (RadiusConvergesAlong L.C ∅ L.rowRadius) κ q v := by
    intro x hx U hU
    obtain ⟨q, hqU, hqQ⟩ := mem_closure_iff_nhds.mp (hQd hx) U hU
    exact ⟨q, hqU, hQ q hqQ⟩
  have key : ∀ x, ∃ v : ℝ≥0∞, RadiusConvergesAlong L.C ∅ L.rowRadius κ x v := by
    intro x
    by_cases hx : x ∈ L.tdrrmSmoothSet hS hIn κ
    · -- the limit at a point of `ℛ*(κ)`
      obtain ⟨ys, hys⟩ := noncollapsedRFLimitTdrrmExists L hS hIn κ hκ x
      have hxR := tdrrmSmoothSet_subset_regularPart L hS hIn hκ hx
      have hle : limsup (fun k => L.rowRadius (κ k) (ys k)) atTop ≤
          liminf (fun k => L.rowRadius (κ k) (ys k)) atTop := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
          ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')
        obtain ⟨U, hU, hUb⟩ := hmod L hS hIn κ hκ x hx ys hys _ hδ
        obtain ⟨q, hqU, v, hv⟩ := hnear x hxR U hU
        obtain ⟨zs, hzs⟩ := noncollapsedRFLimitTdrrmExists L hS hIn κ hκ q
        have hzt : Tendsto (fun k => L.rowRadius (κ k) (zs k)) atTop (𝓝 v) := hv.self zs hzs
        have hb := hUb q hqU zs hzs
        have h1 : limsup (fun k => L.rowRadius (κ k) (ys k)) atTop ≤ v + (ε : ℝ≥0∞) / 2 := by
          rw [← (hzt.add_const ((ε : ℝ≥0∞) / 2)).limsup_eq]
          exact limsup_le_limsup (hb.mono fun k hk => hk.1)
        have h2 : v ≤ liminf (fun k => L.rowRadius (κ k) (ys k)) atTop + (ε : ℝ≥0∞) / 2 := by
          rw [← hzt.liminf_eq, ← liminf_add_const atTop (fun k => L.rowRadius (κ k) (ys k))
            ((ε : ℝ≥0∞) / 2) (by isBoundedDefault) (by isBoundedDefault)]
          exact liminf_le_liminf (hb.mono fun k hk => hk.2)
        calc limsup (fun k => L.rowRadius (κ k) (ys k)) atTop
            ≤ v + (ε : ℝ≥0∞) / 2 := h1
          _ ≤ liminf (fun k => L.rowRadius (κ k) (ys k)) atTop + (ε : ℝ≥0∞) / 2
              + (ε : ℝ≥0∞) / 2 := by gcongr
          _ = liminf (fun k => L.rowRadius (κ k) (ys k)) atTop + ε := by
              rw [add_assoc, ENNReal.add_halves]
      have ht : Tendsto (fun k => L.rowRadius (κ k) (ys k)) atTop
          (𝓝 (liminf (fun k => L.rowRadius (κ k) (ys k)) atTop)) :=
        tendsto_of_liminf_eq_limsup rfl (le_antisymm hle liminf_le_limsup)
      exact ⟨_, fun ys' hys' =>
        noncollapsedRFLimitTdrrmUnique L hS hIn κ hκ x hx ys ys' _ hys hys' ht⟩
    · -- the value `0` off `ℛ*(κ)`
      refine ⟨0, fun ys hys => ?_⟩
      by_contra hnt
      rw [ENNReal.tendsto_nhds_zero] at hnt
      push Not at hnt
      obtain ⟨ε, hε, hfr⟩ := hnt
      have hfr' : ∃ᶠ k in atTop, ε < L.rowRadius (κ k) (ys k) := hfr
      obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      have hepos : 0 < e := ENNReal.ofReal_pos.mp he
      obtain ⟨η, hη, hηε⟩ := extraction_of_frequently_atTop hfr'
      have hY : L.TdrrmConverges (κ ∘ η) x (fun k => ys (η k)) :=
        pointConvergesWithin_reindex_comp (σ := κ) hη hys
      have hlim : 0 < liminf (fun k => L.rowRadius (κ (η k)) (ys (η k))) atTop :=
        hε.trans_le (le_liminf_of_le (by isBoundedDefault)
          (Eventually.of_forall fun k => (hηε k).le))
      have hxη := hsm L hS hIn (κ ∘ η) (hκ.comp hη) x _ hY hlim
      have hxR := tdrrmSmoothSet_subset_regularPart L hS hIn (hκ.comp hη) hxη
      have hq4 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 4) := ENNReal.ofReal_pos.mpr (by linarith)
      have hq2 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 2) := ENNReal.ofReal_pos.mpr (by linarith)
      obtain ⟨U₁, hU₁, hb₁⟩ := hmod L hS hIn (κ ∘ η) (hκ.comp hη) x hxη _ hY _ hq4
      obtain ⟨U₂, hU₂, hb₂⟩ := hnb L hS hIn κ η hκ hη x hxη _ hq2
      obtain ⟨q, ⟨hq₁, hq₂⟩, v, hv⟩ := hnear x hxR _ (inter_mem hU₁ hU₂)
      obtain ⟨zs, hzs⟩ := noncollapsedRFLimitTdrrmExists L hS hIn κ hκ q
      have hzη : L.TdrrmConverges (κ ∘ η) q (fun k => zs (η k)) :=
        pointConvergesWithin_reindex_comp (σ := κ) hη hzs
      have hzt : Tendsto (fun k => L.rowRadius (κ (η k)) (zs (η k))) atTop (𝓝 v) :=
        hv η hη _ hzη
      have hge : ENNReal.ofReal e ≤ v + ENNReal.ofReal (e / 4) := by
        refine ge_of_tendsto (hzt.add_const _) ?_
        filter_upwards [hb₁ q hq₁ _ hzη] with k hk
        exact (heε.trans (hηε k)).le.trans hk.1
      have hv2 : ENNReal.ofReal (e / 2) < v := by
        by_contra hcon
        push Not at hcon
        have h3 : v + ENNReal.ofReal (e / 4) ≤ ENNReal.ofReal (e / 2 + e / 4) := by
          rw [ENNReal.ofReal_add (by linarith) (by linarith)]
          gcongr
        have hlt : ENNReal.ofReal (e / 2 + e / 4) < ENNReal.ofReal e :=
          (ENNReal.ofReal_lt_ofReal_iff hepos).mpr (by linarith)
        exact absurd (hge.trans h3) (not_le.mpr hlt)
      obtain ⟨ws, hws, hwl⟩ := hb₂ q hq₂ zs hzs
        ((hv.self zs hzs).eventually (lt_mem_nhds hv2))
      exact hx (hsm L hS hIn κ hκ x ws hws hwl)
  choose rad hrad using key
  exact ⟨rad, hrad⟩

end RicciFlow.Bamler.Structure
