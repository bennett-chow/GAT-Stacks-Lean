/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFamilyTransferSplit

/-! # b1 over the row floor and the away-from-the-pole comparison alone

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the Claim `eq_tdrrm_q_bound`
(l.5803–5838) and `Lem_tdrrm` (a) (l.4743); Bamler II Theorem 9.31 (b), (c).

The chain b1-ii → `Thm1560SlabRadiusSubseqToFullStatement` →
`Thm1560SlabRadiusFamilyTransferStatement` was split at the pole time
(`Thm1560SlabRadiusFamilyTransferSplit.lean`) into `Thm1560SlabRadiusCompareAwayStatement`
(`t(z) + r²/4 < 0`) and `Thm1560SlabRadiusCompareNearStatement` (`-r²/4 ≤ t(z) < 0`). The
near case needs pseudolocality and Shi's estimates. This file shows that b1 never needs it.

The assembly of b1 (`weakBckwdsDevSliceRadiusFloorPosQ_of_children`) applies b1-ii at points
`z` with `t(z) ≤ t₂ < 0`, with the radius `c` of the row floor. Replacing `c` by the uniform
`r := min(c, √(-t₂))` (fixed by `c` and `t₂`, independent of `z`) keeps the slab radii
`≥ c ≥ r` along the band family, and gives `t(z) + r²/4 ≤ t₂ - t₂/4 < 0`, so only the away
case is used. The floor of b1 becomes `ρ = r/2 > 0`, still uniform in `z`.

**Frozen here (add-only siblings, each the unprimed statement plus `t(z) + r²/4 < 0`).**

* `Thm1560SlabRadiusFamilyFloorStatement'` (b1-ii′);
* `Thm1560SlabRadiusSubseqToFullStatement'`;
* `Thm1560SlabRadiusFamilyTransferStatement'`.

**Proved here.**

* `thm1560SlabRadiusFamilyTransfer'_of_away`: FamilyTransfer′ over CompareAway alone;
* `thm1560SlabRadiusSubseqToFull'_of_transfer'`, `thm1560SlabRadiusFamilyFloor'_of_full'`;
* `weakBckwdsDevSliceRadiusFloorPosQ_of_children'`: the frozen, unchanged
  `WeakBckwdsDevSliceRadiusFloorPosQStatement` (b1) over the row floor and b1-ii′;
* `weakBckwdsDevSliceRadiusFloorPosQ_of_rowFloor_away`: b1 over the row floor and
  `Thm1560SlabRadiusCompareAwayStatement`.

*Refute verdict on b1-ii′.* Each primed statement is its unprimed sibling with one more
hypothesis, so it is implied by it (`…'_of_…` below), and is no harder. It is not vacuous: in
static flat rows every `z` and every `r > 0` with `t(z) < -r²/4` qualifies.

No `Thm214Nash`, `hBoot`, `Box210` nullity, all-`φ`/all-`Δ` hypothesis, `ℛ = ℛ*`, survival,
`SurvivalFloorExit`, endpoint floor or static-limit times clause is a binder here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The primed statements -/

variable (E) in
/-- **b1-ii′: `Thm1560SlabRadiusFamilyFloorStatement` away from the pole time.** The same
statement with the extra hypothesis `t(z) + r²/4 < 0`. -/
def Thm1560SlabRadiusFamilyFloorStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (a : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
        Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (x : ∀ m, (Z (φ (κ m))).M)
        (z : R.flow.SpaceTime), z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioo a 0 →
        LimitRowPointsConvergeWithin C κ s x z →
      ∀ r : ℝ, 0 < r → (z.time : ℝ) + r ^ 2 / 4 < 0 →
        (∀ᶠ m in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (κ m)) (x m) (s m)) →
        ENNReal.ofReal (r / 2) ≤ Rad z

variable (E) in
/-- **`Thm1560SlabRadiusSubseqToFullStatement` away from the pole time** (extra hypothesis
`t(z) + r²/4 < 0`). -/
def Thm1560SlabRadiusSubseqToFullStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (x : ∀ m, (Z (φ (κ m))).M)
        (z : R.flow.SpaceTime), z ∈ R.flow.regularPart → (z.time : ℝ) < 0 →
        LimitRowPointsConvergeWithin C κ s x z →
      ∀ r : ℝ, 0 < r → (z.time : ℝ) + r ^ 2 / 4 < 0 →
        (∀ᶠ m in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (κ m)) (x m) (s m)) →
        ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C z a ∧
          ∀ᶠ k in atTop,
            ENNReal.ofReal (r / 2) < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time

variable (E) in
/-- **`Thm1560SlabRadiusFamilyTransferStatement` away from the pole time** (extra hypothesis
`t(z) + r²/4 < 0`). -/
def Thm1560SlabRadiusFamilyTransferStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (x : ∀ m, (Z (φ (κ m))).M)
        (z : R.flow.SpaceTime), z ∈ R.flow.regularPart → (z.time : ℝ) < 0 →
        LimitRowPointsConvergeWithin C κ s x z →
      ∀ r : ℝ, 0 < r → (z.time : ℝ) + r ^ 2 / 4 < 0 →
        (∀ᶠ m in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (κ m)) (x m) (s m)) →
        ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C z a →
          ∀ᶠ k in atTop,
            ENNReal.ofReal (r / 2) < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time

/-! ## Refute check: each primed statement follows from its unprimed sibling -/

/-- b1-ii implies b1-ii′. -/
theorem thm1560SlabRadiusFamilyFloor'_of_unprimed
    (h : Thm1560SlabRadiusFamilyFloorStatement.{u} E) :
    Thm1560SlabRadiusFamilyFloorStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad a M hM hS κ hκ s x z hz hzt hconv r hr _ hev
  exact h Y Z hlim φ R C hZ ψ Rad hRad a M hM hS κ hκ s x z hz hzt hconv r hr hev

/-- The unprimed whole-sequence statement implies the primed one. -/
theorem thm1560SlabRadiusSubseqToFull'_of_unprimed
    (h : Thm1560SlabRadiusSubseqToFullStatement.{u} E) :
    Thm1560SlabRadiusSubseqToFullStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr _ hev
  exact h Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hev

/-- The unprimed transfer statement implies the primed one. -/
theorem thm1560SlabRadiusFamilyTransfer'_of_unprimed
    (h : Thm1560SlabRadiusFamilyTransferStatement.{u} E) :
    Thm1560SlabRadiusFamilyTransferStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr _ hev
  exact h Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hev

/-! ## The primed chain over the away comparison -/

/-- **FamilyTransfer′ over `Thm1560SlabRadiusCompareAwayStatement` alone.** The proof of
`thm1560SlabRadiusFamilyTransfer_of_compare`, in which only the away case occurs. -/
theorem thm1560SlabRadiusFamilyTransfer'_of_away
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) :
    Thm1560SlabRadiusFamilyTransferStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hrt hev a ha
  obtain ⟨ψ₁, Rad₁, hRad₁⟩ :=
    thm1560_exists_slabWindowRadius hlim (isLimitRowSlabLimit_subseq hZ hκ)
  obtain ⟨xs, hxs, hxconv⟩ := hconv
  have hxs' := limitRowPointConverges_of_pointsConvergeWithin C κ z xs hxconv
  have hR₁ : ENNReal.ofReal r ≤ Rad₁ z := by
    refine le_of_forall_lt fun c hc => ?_
    have hcne : c ≠ ⊤ := ne_top_of_lt hc
    have hcr : c.toReal < r := by
      have := (ENNReal.toReal_lt_toReal hcne ENNReal.ofReal_ne_top).2 hc
      rwa [ENNReal.toReal_ofReal hr.le] at this
    set θ : ℝ := (c.toReal + r) / 2 with hθ
    have hθr : θ < r := by linarith
    have hcθ : c < ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_toReal hcne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := c)])).2
        (by linarith)
    refine hcθ.trans_le (thm1560_ofReal_le_slabRadius_of_eventually hlim
      (isLimitRowSlabLimit_subseq hZ hκ) hRad₁ hzt hxs' ?_)
    filter_upwards [hev] with m hm
    have h1 := (hxs m).1
    have h2 := (hxs m).2
    change ENNReal.ofReal θ < selbrSlabRadius Z R (φ (κ m)) (xs m).point.val (xs m).time
    rw [h1, h2]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hθr).trans_le hm
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨σ, hσ, hσP⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨ψ₂, Rad₂, hRad₂⟩ :=
    thm1560_exists_slabWindowRadius hlim (isLimitRowSlabLimit_subseq hZ hσ)
  have hR₂ : ENNReal.ofReal (r / 2) < Rad₂ z :=
    haway Y Z hlim φ R C hZ κ hκ ψ₁ Rad₁ hRad₁ σ hσ ψ₂ Rad₂ hRad₂ z hz r hr hrt hR₁
  have hfreq := thm1560WindowRadiusFrequent Y Z hlim (φ ∘ σ) R
    (thm1528SubseqCorrespondence Z φ R C σ) (isLimitRowSlabLimit_subseq hZ hσ) ψ₂ Rad₂ hRad₂ z
    hzt (r / 2) hR₂ (fun k => a (σ k)) (limitRowPointConverges_subseq ha hσ)
  obtain ⟨k, hk⟩ := hfreq.exists
  exact hσP k hk

/-- **SubseqToFull′ over FamilyTransfer′** (`exists_limitRowPointConverges`). -/
theorem thm1560SlabRadiusSubseqToFull'_of_transfer'
    (htr : Thm1560SlabRadiusFamilyTransferStatement'.{u} E) :
    Thm1560SlabRadiusSubseqToFullStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hrt hev
  obtain ⟨a, ha, -⟩ := exists_limitRowPointConverges hZ z
  exact ⟨a, ha, htr Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hrt hev a ha⟩

/-- **b1-ii′ over SubseqToFull′** (`thm1560_ofReal_le_slabRadius_of_eventually`). -/
theorem thm1560SlabRadiusFamilyFloor'_of_full'
    (hfull : Thm1560SlabRadiusSubseqToFullStatement'.{u} E) :
    Thm1560SlabRadiusFamilyFloorStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad a M _ _ κ hκ s x z hz hzt hconv r hr hrt hev
  obtain ⟨b, hb, hbev⟩ := hfull Y Z hlim φ R C hZ κ hκ s x z hz hzt.2 hconv r hr hrt hev
  exact thm1560_ofReal_le_slabRadius_of_eventually hlim hZ hRad hzt.2 hb hbev

/-! ## b1 over the row floor and b1-ii′ -/

/-- **b1 over the row floor and b1-ii′.** As `weakBckwdsDevSliceRadiusFloorPosQ_of_children`,
with the uniform radius `r = min(c, √(-t₂))` in place of `c`: the band family has slab radii
eventually `≥ c ≥ r`, and `t(z) + r²/4 ≤ t₂ - t₂/4 < 0`. The floor is `ρ = r/2`. -/
theorem weakBckwdsDevSliceRadiusFloorPosQ_of_children'
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement.{u} E)
    (htr : Thm1560SlabRadiusFamilyFloorStatement'.{u} E) :
    WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS κ Rad hRad q₀ G t₂ hq₀ ht₂
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD R q₀ G (t₂ / 2) hq₀ (by linarith)
  set r : ℝ := min c (Real.sqrt (-t₂)) with hr_def
  have hr : 0 < r := lt_min hc (Real.sqrt_pos.2 (by linarith))
  have hr2 : r ^ 2 ≤ -t₂ := by
    calc r ^ 2 ≤ Real.sqrt (-t₂) ^ 2 := pow_le_pow_left₀ hr.le (min_le_right _ _) 2
      _ = -t₂ := Real.sq_sqrt (by linarith)
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro z hz hzt hband
  obtain ⟨κb, s, p, hκb, hconv, hbev⟩ := hband
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hφκ : Tendsto (fun m => φ (κb m)) atTop atTop := (hZ.1.comp hκb).tendsto_atTop
  have hlo : ∀ᶠ m in atTop, -4 < s m := hs.eventually (lt_mem_nhds (by linarith [hzt.1]))
  have hhi : ∀ᶠ m in atTop, s m < t₂ / 2 := hs.eventually (gt_mem_nhds (by linarith [hzt.2]))
  refine htr Y _ ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD)
    φ R C hZ κ Rad hRad (-3) M hshift hS κb hκb s p z hz ⟨hzt.1, by linarith [hzt.2]⟩ hconv r hr
    (by linarith [hzt.2]) ?_
  filter_upwards [hφκ.eventually hev, hbev, hlo, hhi] with m h1 h2 h3 h4
  exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
    (h1 (p m) (s m) ⟨h3.le, h4.le⟩ (by linarith [h2.1]) (by linarith [h2.2]))

/-- **b1 over the row floor and the away comparison alone.** -/
theorem weakBckwdsDevSliceRadiusFloorPosQ_of_rowFloor_away
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement.{u} E)
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E) :
    WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E :=
  weakBckwdsDevSliceRadiusFloorPosQ_of_children' hrow
    (thm1560SlabRadiusFamilyFloor'_of_full'
      (thm1560SlabRadiusSubseqToFull'_of_transfer'
        (thm1560SlabRadiusFamilyTransfer'_of_away haway)))

end RicciFlow.Bamler.Structure
