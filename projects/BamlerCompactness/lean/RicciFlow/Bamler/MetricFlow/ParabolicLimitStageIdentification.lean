/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentification
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingSup
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionBasic
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity

/-!
# Theorem 9.24: B8's stage identification from Claim 9.24.1 (a), (b) (the SI bridge)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`): the stage of
Hamilton's limit and the identification `χ` of Claim 9.24.1 (`Cl_Pp_Pinfty`, TeX l.6236–6256)
are the inputs of the proof of (b) (TeX l.6275–6287). The SI bridge of scout S-924D (§2; probe
`S924DProbe.lean`, the glue l.494 and the bridge l.538) packages Claim 9.24.1 (a), (b) on a
reindexed stage (B4ab, `ParabolicStage.claim9241_ab`) as lane B8's hypothesis bundle
`StageIdentification`, which `b8_core` and the assembly of Theorem 9.24 consume.

## Main results

- `RicciFlowSpacetime.mem_openParabolicNbhd_and_time_eq_iff` (the slice bridge, review R-AIR24's
  U4): the slice of `P°(z; ρ, -T⁻, T⁺)` at time `t(z) + σ` consists of the survivals of the
  points of `B(z, ρ)` to `t(z) + σ`.
- `exists_survivesTo_iff_of_image_eq`: with an image clause onto `P°` and the time formula, the
  survivals to `t(z) + σ` are the values of `X(σ, ·)` (the field `slice_eq`).
- `ParabolicStage.pointConvergesWithin_reindex_reindex` (the tendsto glue): Claim 9.24.1(b)
  along `κ` in the own setting of `St.reindex θ` is the field `tendsto_within` at
  `St.reindex (θ ∘ κ)`.
- `exists_stageIdentification` (the SI bridge): from B6.S's data at one radius `D'` (a stage, a
  subsequence `θ`, `P°(x_∞; D', a', T*)` unscathed and in `R*` along `St.sub ∘ θ`), a further
  subsequence `κ` and B8's bundle on `St.reindex (θ ∘ κ)` (the proof takes
  `Y = Y₀ = B_{g′_0}(x′, D')` and `χ` = B4ab's `X`; the `Nonempty` conclusion does not export
  them).

## Route (S-924D §2)

`claim9241_ab` runs on the own stage `(St.reindex θ hθ).ownStage` (B6-1), with `ns = id`, `D₁ = D'`,
`T₁⁻ = -a'`, `T₁⁺ = T*`: its `hR` is `R*` of the base family of its stage (review R-AIR24 A3),
here `St.sub ∘ θ`. Its output gives `χ`, `mem_regularPart` (image clause), `injOn` (`InjOn`,
sliced), `tendsto_within` (the glue), `slice_eq` (the slice bridge with the image clause and the
time formula of `limitIdentification_properties` (2)), and the chartwise isometry. `mem_smoothSet`
is the image clause with `hR` and B6-1's `smoothSet_reindex_subset_comp`; the dimension conjunct
`φ.dim = St.dim` of `isometry` is B6-1's `ParabolicStage.dim_eq_of_pointConvergesWithin` with
`μ = id` (review R-B8P, item 2, A1, A3). `isCompact_closure_Y` is the stage field `ball` at
`D' < r` (review R-AIR24 A6). The bundle lives on `St.reindex (θ ∘ κ)`, the stage on which
`b8_core` applies B4c.3 and B4c.5 (review R-B4C A3). V-9's correction applies through `htop`
(the window lies below a time of `I^∞`; `hbot` is its lower analogue, B4ab's restriction).

## Labels

Every declaration is **P** (S-924D's statements, proved as stated). Cited as Claim 9.24.1, the
bridge carries B4ab's statement-level grounds (C): `χ` and (b) along a further subsequence `κ`,
the chartwise atlas form of the isometry, V-9's window below a time of `I^∞`. No D, no K.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace RicciFlow.Geometry.RicciFlowSpacetime

/-- **The slice bridge** (Theorem 9.24, Claim 9.24.1, TeX l.6244–6248, for the field `slice_eq`
of `StageIdentification`; moved from review R-AIR24's consumer U4 `rair24SliceEq`, which is
credited for the statement and the proof). For `σ ∈ (-T⁻, T⁺)`, a point `v` lies in
`P°(z; ρ, -T⁻, T⁺)` at time `t(z) + σ` if and only if it is the survival to `t(z) + σ` of a point
of the slice ball `B(z, ρ)`. -/
theorem mem_openParabolicNbhd_and_time_eq_iff {I : Set ℝ} {M : Type*} [TopologicalSpace M]
    (𝓢 : RicciFlowSpacetime I M) (z v : M) {ρ Tm Tp σ : ℝ} (hσ : σ ∈ Ioo (-Tm) Tp) :
    (v ∈ 𝓢.openParabolicNbhd z ρ Tm Tp ∧ 𝓢.time v = 𝓢.time z + σ) ↔
      ∃ w ∈ 𝓢.sliceBall z ρ, 𝓢.SurvivesTo w (𝓢.time z + σ) v := by
  constructor
  · rintro ⟨⟨hv, -⟩, ht⟩
    obtain ⟨w, hw, s, -, hs⟩ := 𝓢.mem_parabolicNbhd.1 hv
    have hst : s = 𝓢.time z + σ := hs.time_eq.symm.trans ht
    exact ⟨w, hw, by rwa [hst] at hs⟩
  · rintro ⟨w, hw, hs⟩
    have ht := hs.time_eq
    refine ⟨⟨𝓢.mem_parabolicNbhd.2 ⟨w, hw, _, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hs⟩,
      ?_⟩, ht⟩
    change 𝓢.time v ∈ Ioo (𝓢.time z - Tm) (𝓢.time z + Tp)
    rw [ht]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **The slice identity of the identification** (Theorem 9.24, Claim 9.24.1, TeX l.6244–6248;
the field `slice_eq` of `StageIdentification`, scout S-924D §2). Let `X : ℝ × N → X^∞` map
`(a', T⁺) × B` onto `P°(z; ρ, a', T⁺)` of `R^∞` (B4ab's image clause, written with `a' = -T⁻`
as in the bundle) with the time formula `t(X p) = t(z) + p.1` there
(`ParabolicStage.limitIdentification_properties` (2)). Then for `σ ∈ (a', T⁺)` the survivals of
the points of `B(z, ρ)` to `t(z) + σ` are exactly the values `X(σ, y)`, `y ∈ B`. Route: the slice
bridge `RicciFlowSpacetime.mem_openParabolicNbhd_and_time_eq_iff`; the time formula pins the time
coordinate of a preimage. -/
theorem exists_survivesTo_iff_of_image_eq {N : Type*} {X : ℝ × N → (P none).flow.SpaceTime}
    {B : Set N} {z : (P none).flow.regularPart} {ρ a' Tp : ℝ}
    (himage : X '' (Ioo a' Tp ×ˢ B) =
      Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ (-a') Tp)
    (htime : ∀ p ∈ Ioo a' Tp ×ˢ B,
      ((X p).time : ℝ) = ((z : (P none).flow.SpaceTime).time : ℝ) + p.1)
    {σ : ℝ} (hσ : σ ∈ Ioo a' Tp) (v : (P none).flow.regularPart) :
    (∃ w ∈ (regularSpacetime hI hIn hcompat none).sliceBall z ρ,
      (regularSpacetime hI hIn hcompat none).SurvivesTo w
        (((z : (P none).flow.SpaceTime).time : ℝ) + σ) v) ↔
      ∃ y ∈ B, X (σ, y) = v := by
  have hσ' : σ ∈ Ioo (-(-a')) Tp := by rwa [neg_neg]
  refine ((regularSpacetime hI hIn hcompat none).mem_openParabolicNbhd_and_time_eq_iff z v
    hσ').symm.trans ⟨fun ⟨hv, ht⟩ => ?_, fun ⟨y, hy, hyv⟩ => ?_⟩
  · obtain ⟨⟨σ', y⟩, hp, hpv⟩ := himage.symm.subset (mem_image_of_mem Subtype.val hv)
    have h1 : ((X (σ', y)).time : ℝ) = ((z : (P none).flow.SpaceTime).time : ℝ) + σ' :=
      htime _ hp
    rw [hpv] at h1
    have h2 : ((v : (P none).flow.SpaceTime).time : ℝ) =
        ((z : (P none).flow.SpaceTime).time : ℝ) + σ := ht
    obtain rfl : σ' = σ := by linarith
    exact ⟨y, hp.2, hpv⟩
  · obtain ⟨w, hw, hwX⟩ := himage.subset (mem_image_of_mem X (mk_mem_prod hσ hy))
    obtain rfl : w = v := Subtype.ext (hwX.trans hyv)
    have h1 : ((X (σ, y)).time : ℝ) = ((z : (P none).flow.SpaceTime).time : ℝ) + σ :=
      htime _ (mk_mem_prod hσ hy)
    rw [hyv] at h1
    exact ⟨hw, h1⟩

/-- **The tendsto glue** (Theorem 9.24, Claim 9.24.1(b), TeX l.6248; scout S-924D §2, probe
`example` l.494, as a named lemma). Claim 9.24.1(b) on the own stage of `St.reindex θ hθ` along a
further subsequence `κ` is within-convergence in the nested correspondence
`(C.reindex (Option.map (St.reindex θ hθ).sub)).reindex (Option.map κ)` of every chart line of the
stage through `(σ, y)`; it is the field `tendsto_within` of `StageIdentification` at the stage
`St.reindex (θ ∘ κ)`, in the flat correspondence `C.reindex (Option.map (St.sub ∘ θ ∘ κ))`.
Route: `pointConvergesWithin_reindex_map_map` (R3, IC-129); the chart lines agree by definition
of `ParabolicStage.reindex`. -/
theorem ParabolicStage.pointConvergesWithin_reindex_reindex
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {θ κ : ℕ → ℕ} (hθ : StrictMono θ)
    (hκ : StrictMono κ) {σ : ℝ} {y : St.domain} {w : (P none).flow.SpaceTime}
    (h : ∀ ys : ∀ k, (P (some ((St.reindex θ hθ).sub (κ k)))).flow.SpaceTime,
      (∀ k (h : ((xs ((St.reindex θ hθ).sub (κ k))).time : ℝ) + σ ∈
          ((St.reindex θ hθ).chart (κ k)).times),
        ys k = ((St.reindex θ hθ).chart (κ k)).toSpaceTime
          ((St.reindex θ hθ).toCarrier (κ k) y, ⟨_, h⟩)) →
      ((C.reindex (Option.map (St.reindex θ hθ).sub)).reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P ((o.map κ).map (St.reindex θ hθ).sub)) w ys o).time)
        (fun o => (extend (P := fun o => P ((o.map κ).map (St.reindex θ hθ).sub)) w ys o).point)
        J) :
    ∀ ys : ∀ k, (P (some ((St.reindex (θ ∘ κ) (hθ.comp hκ)).sub k))).flow.SpaceTime,
      (∀ k (h : ((xs ((St.reindex (θ ∘ κ) (hθ.comp hκ)).sub k)).time : ℝ) + σ ∈
          ((St.reindex (θ ∘ κ) (hθ.comp hκ)).chart k).times),
        ys k = ((St.reindex (θ ∘ κ) (hθ.comp hκ)).chart k).toSpaceTime
          ((St.reindex (θ ∘ κ) (hθ.comp hκ)).toCarrier k y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.reindex (θ ∘ κ) (hθ.comp hκ)).sub)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.reindex (θ ∘ κ) (hθ.comp hκ)).sub))
          w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.reindex (θ ∘ κ) (hθ.comp hκ)).sub))
          w ys o).point) J :=
  fun ys hys => pointConvergesWithin_reindex_map_map (σ := (St.reindex θ hθ).sub) (κ := κ) w ys
    (h ys hys)

/-- **The SI bridge** (Theorem 9.24, Claim 9.24.1 (a), (b), TeX l.6236–6256, for the proof of (b),
TeX l.6275–6287; scout S-924D §2, probe l.538, statement verbatim). From B6.S's data at one radius:
a stage `St` with `a ≤ a' < 0 < T* ≤ b` and `0 < D' < r`, a subsequence `θ` with
`P°(x_∞; D', a', T*)` unscathed, in `R*` of the subsequence `St.sub ∘ θ`, and with its window
between two times of `I^∞` (V-9's correction: below a time of `I^∞`). Then along a further
subsequence `κ` there is B8's bundle `StageIdentification` on `St.reindex (θ ∘ κ)`. The proof
takes `Y = Y₀ = B_{g′_0}(x′, D')` and `χ` = B4ab's `X`; the `Nonempty` conclusion does not export
them. Route: `claim9241_ab` on
the own stage `(St.reindex θ hθ).ownStage` (B6-1; review R-AIR24 A3) with `ns = id`, `D₁ = D'`,
`T₁⁻ = -a'`, `T₁⁺ = T*`; the time formula of `limitIdentification_properties` (2); the fields as in
the module docstring (B6-1's `smoothSet_reindex_subset_comp` and
`ParabolicStage.dim_eq_of_pointConvergesWithin` with `μ = id`, review R-B8P). The stage
`St.reindex (θ ∘ κ)` is the one on which `b8_core` applies B4c.3 and B4c.5 (review R-B4C A3). -/
theorem exists_stageIdentification {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {D' a' Tstar : ℝ} (hD' : 0 < D') (hD'r : D' < r) (ha : a ≤ a') (ha'0 : a' < 0)
    (hT0 : 0 < Tstar) (hTb : Tstar ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) + a')
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + Tstar ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D' (-a') Tstar)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D' (-a') Tstar ⊆
      smoothSet (P := fun o => P (o.map (St.sub ∘ θ))) (C.reindex (Option.map (St.sub ∘ θ))) J
        (fun o => hI (o.map (St.sub ∘ θ))) (fun o => hIn (o.map (St.sub ∘ θ)))
        (fun o => hcompat (o.map (St.sub ∘ θ)))) :
    ∃ κ : ℕ → ℕ, ∃ hκ : StrictMono κ,
      Nonempty (StageIdentification C J (St.reindex (θ ∘ κ) (hθ.comp hκ)) xInf hx D' a' Tstar) := by
  -- Claim 9.24.1 (a), (b) on the own stage of `St.reindex θ hθ`, along `ns = id`
  obtain ⟨κ, hκ, X, -, hinj, himage, hiso, hb, -⟩ := ParabolicStage.claim9241_ab
    (hS.comp_strictMono (St.reindex θ hθ).strictMono_sub)
    ((St.reindex θ hθ).ownStage_pointConvergesWithin hconv) (St.reindex θ hθ).ownStage
    strictMono_id hx hD' (neg_pos.2 ha'0) hT0 hD'r.le (by rwa [neg_neg]) hTb
    (by obtain ⟨s, hs, h⟩ := hbot; exact ⟨s, hs, by rwa [sub_neg_eq_add]⟩) htop hU hR
  -- the time formula, `limitIdentification_properties` (2) at `σ₀ = 0`, `τ∞ = t(x_∞)`
  obtain ⟨-, htime, -, -, -⟩ := (St.reindex θ hθ).ownStage.limitIdentification_properties
    (σ₀ := 0) (τInf := (xInf.time : ℝ)) (y₀ := ⟨St.center, St.center_mem⟩) (X := X)
    (by rwa [zero_sub, zero_add])
    (by rwa [zero_sub, zero_add]) hR
  rw [zero_sub, zero_add, neg_neg] at htime
  rw [neg_neg] at hinj himage hiso hb
  -- the image clause and the time formula in the base family
  have himage' :
      X '' (Ioo a' Tstar ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D') =
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
          D' (-a') Tstar := himage
  have htime' : ∀ p ∈ Ioo a' Tstar ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D',
      ((X p).time : ℝ) = (xInf.time : ℝ) + p.1 := htime
  -- `R*` along the stage's own sequence `St.sub ∘ θ ∘ κ` (B6-1, 0b)
  have hsm := fun σ (hσ : σ ∈ Ioo a' Tstar) y
      (hy : y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D') =>
    smoothSet_reindex_subset_comp (σ := St.sub ∘ θ) hκ
      (hR (himage'.subset (mem_image_of_mem X (mk_mem_prod hσ hy))))
  -- Claim 9.24.1(b) at `St.reindex (θ ∘ κ)` (the glue)
  have htw := fun σ (hσ : σ ∈ Ioo a' Tstar) y
      (hy : y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D') =>
    ParabolicStage.pointConvergesWithin_reindex_reindex St hθ hκ (σ := σ) (y := y)
      (w := X (σ, y)) (hb (σ, y) (mk_mem_prod hσ hy))
  -- the stage ball `B_{g′_0}(x′, D')`, open, with compact closure (`D' < r`)
  have hYo : IsOpen (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D') :=
    LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _
  refine ⟨κ, hκ, ⟨{
    Y := (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D' : Set St.domain)
    isOpen_Y := hYo
    isCompact_closure_Y := (St.ball D' hD'r).1
    χ := X
    mem_regularPart := fun σ hσ y hy => by
      obtain ⟨w, -, hw⟩ := himage'.subset (mem_image_of_mem X (mk_mem_prod hσ hy))
      exact hw ▸ w.2
    mem_smoothSet := hsm
    injOn := fun σ hσ y hy y' hy' h =>
      congrArg Prod.snd (hinj (mk_mem_prod hσ hy) (mk_mem_prod hσ hy') h)
    Y₀ := (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D' : Set St.domain)
    isOpen_Y₀ := hYo
    Y₀_subset := subset_rfl
    slice_eq := fun σ hσ z =>
      exists_survivesTo_iff_of_image_eq himage' htime' (σ := σ) ⟨by linarith [hσ.1], hσ.2⟩ z
    tendsto_within := htw
    isometry := fun p hp => ?_ }⟩⟩
  -- the chartwise isometry, with `φ.dim = St.dim` from B6-1 (`μ = id`, review R-B8P)
  obtain ⟨φ, W, hW, hpW, hWY, δ, hδ, hδw, ι, hι, hX⟩ := hiso p hp
  obtain ⟨hσ, hW'⟩ := hX p.1 ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hTs⟩ := htop
  have ht : ((X (p.1, p.2)).time : ℝ) = (xInf.time : ℝ) + p.1 := htime' p hp
  refine ⟨φ, ParabolicStage.dim_eq_of_pointConvergesWithin hS (St.reindex (θ ∘ κ) (hθ.comp hκ))
    strictMono_id ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ (hsm p.1 hp.1 p.2 hp.2)
    ⟨s, hs, (ht.trans_lt (by linarith [hp.1.2])).trans_le hTs⟩ (htw p.1 hp.1 p.2 hp.2) φ (ι p.2)
    ⟨_, hσ⟩ (hW' p.2 hpW).1.symm, W, hW, hpW, hWY, δ, hδ, hδw, ι, hι, hX⟩

end Bamler.MetricFlow.SmoothConvergence
