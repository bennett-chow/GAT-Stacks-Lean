/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560NodesOverGlue
import RicciFlow.Bamler.Structure.LimitRowRegularStarGoodPiece
import RicciFlow.Bamler.Structure.LimitRowWindowStarCoverGood
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed

/-! # Regular times are dense below `0`, without fixed-time nullity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit`
(b) **for almost every time at `Δ = 1`** (l.4996, proof l.5017), and the proof of
`Thm_limit_from_static`, l.5512–5517, which only needs a worldline `γ₀` on some
`[t'', t'' + a₀] ⊂ (t*, 0)`.

* `Thm1560RegularTimesDenseStatement E` (primed sibling of `Thm1560RegularSliceStatement E`):
  every interval `(a, b)`, `b ≤ 0`, contains the time of a regular point.
* `thm1560RegularTimesDense` (**proved**): pass to a good subsequence (`thm1528RadiusSelection`),
  take its `Δ = 1` space-time cover of `𝒮*` on the window `(a, 0)`
  (`limitRowWindowStarSpaceTimeCoverGood`, from `thm1528StarCoverPoleOne`) and the a.e. slice
  nullity (`limitRowWindowNullAeAt_of_cover`, with `limitRowWindowPoleMass`); a time
  `s ∈ (a, (a + b)/2)` with `ν_{z;s}(𝒮*_s) = 0` has a point of the smooth set, which is regular
  (`lemma923_chart_uniform_bounded`, i.e. `ℛ* ⊂ ℛ`), and regularity passes to `R`.
* `thm1560NoEarlyDeath_of_dense`: `Thm1560NoEarlyDeathStatement E` over the translation identity
  and the dense sibling (the base point `x₀` is taken at any regular time in `(T, 0)`).
* `thm1560NoEarlyDeath_of_translation`, `thm1560LocalSurvival_of_leaves'`,
  `codimTwoRegularWorldlineComplete_of_leaves'`, `codimTwoRegularPointStaticChart_of_leaves'`:
  the consumers with the `Thm1560RegularSliceStatement` leaf removed.

No fixed-time nullity, `Box210NullEvery`, `WindowNull`, `ℛ ⊆ ℛ*`, Nash transfer or
`NoncollapsedRFLimit*` statement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Regular times are dense below `0`** (primed sibling of `Thm1560RegularSliceStatement`):
for an `𝔽`-limit of limit rows with tolerances tending to zero, every interval `(a, b)` with
`b ≤ 0` contains the time of a point of `ℛ`. -/
def Thm1560RegularTimesDenseStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ a b : ℝ, a < b → b ≤ 0 →
        ∃ x ∈ R.flow.regularPart, a < (x.time : ℝ) ∧ (x.time : ℝ) < b

/-- **Regular times are dense below `0`**, from the `Δ = 1` space-time cover of `𝒮*` on a good
subsequence and the a.e. slice nullity it implies. -/
theorem thm1560RegularTimesDense : Thm1560RegularTimesDenseStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a b hab hb0
  obtain ⟨ψ, hψ, rad', hrad'⟩ := thm1528RadiusSelection (E := E) Y Z hlim φ R C hZ
  have hZ' : IsLimitRowSlabLimit Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) :=
    isLimitRowSlabLimit_subseq hZ hψ
  have hnull := limitRowWindowNullAeAt_of_cover hlim hZ'
    (limitRowWindowStarSpaceTimeCoverGood (E := E) Y Z hlim (φ ∘ ψ) R _ hZ' ⟨rad', hrad'⟩)
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hcw : (a + b) / 2 ∈ Ioo a 0 := ⟨by linarith, by linarith⟩
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ ψ) R N a o).times.Nontrivial := by
    intro o
    refine hS.nontrivial_times o ⟨(a + b) / 2, hS.fullyDefined o ?_⟩
    cases o with
    | none => exact ⟨hcw.2.le, hcw⟩
    | some k => exact ⟨⟨(hlt k).le.trans hcw.1.le, hcw.2.le⟩, hcw⟩
  let z : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime :=
    limitRowWindowPoint Z (φ ∘ ψ) R N a (hmem _ hcw.2.le) hcw
      (R.nonempty_slice ⟨(a + b) / 2, hmem _ hcw.2.le⟩).some
  have hae := hnull a N hlt hS hIn z
  have hpos : volume (Ioo a ((a + b) / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have _ : (ae (volume.restrict (Ioo a ((a + b) / 2)))).NeBot := ae_restrict_neBot.2 hpos
  obtain ⟨s, hP, hs⟩ := ((ae_restrict_of_ae (s := Ioo a ((a + b) / 2)) hae).and
    (ae_restrict_mem (measurableSet_Ioo (a := a) (b := (a + b) / 2)))).exists
  have hsw : s ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).times :=
    ⟨⟨show s ≤ 0 by linarith [hs.2], hs.1, by linarith [hs.2]⟩, hmem s (by linarith [hs.2])⟩
  have h0 := hP hsw (show s < (a + b) / 2 from hs.2)
  obtain ⟨y, hy⟩ : ∃ y, (⟨⟨s, hsw⟩, y⟩ : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime) ∈
      smoothSet (limitRowWindowCorrespondence Z (φ ∘ ψ) R
        (thm1528SubseqCorrespondence Z φ R C ψ) N a) (∅ ∩ Ioo a 0)
        hS.ordConnected_times hIn hS.regularPartsCompatible' := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hu := measure_mono_null (fun y (_ : y ∈ univ) => hcon y) h0
    have := ((limitRowWindow Z (φ ∘ ψ) R N a none).flow.markov ⟨s, hsw⟩ z.time
      (show s ≤ (z.time : ℝ) from hs.2.le)).isProbabilityMeasure z.point
    rw [measure_univ] at hu
    exact one_ne_zero hu
  let w : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime := ⟨⟨s, hsw⟩, y⟩
  have hregW : w ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS _ _ _ w hy (limitRowWindow_htop w)).1
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    w).mp hregW
  exact ⟨_, h, hs.1, show s < b by linarith [hs.2]⟩

/-- **`Thm1560NoEarlyDeathStatement` over the translation identity and dense regular times.**
The proof of `thm1560NoEarlyDeath_of_children`, with the base point `x₀` taken at any regular
time `τ ∈ (T, 0)` instead of at `T / 2`. -/
theorem thm1560NoEarlyDeath_of_dense
    (htr : Thm1560KernelTranslationStatement.{u} E)
    (hreg : Thm1560RegularTimesDenseStatement.{u} E) :
    Thm1560NoEarlyDeathStatement.{u} E := by
  intro _ hRic hK Y Z hlim hB φ R C hZ hI hIn hcompat y T hyT hT0 hsurv hvan
  set S := thm1560Spacetime R.flow hI hIn hcompat with hSdef
  set ty : ℝ := ((y : R.flow.SpaceTime).time : ℝ) with hty
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  -- a regular point at a time `τ ∈ (T, 0)` and its short chart survival
  obtain ⟨x, hxreg, hτ1, hτ2⟩ := hreg Y Z hlim φ R C hZ T 0 hT0 le_rfl
  set τ : ℝ := (x.time : ℝ) with hτ
  let x₀ : R.flow.regularPart := ⟨x, hxreg⟩
  have hx₀t : S.time x₀ = τ := rfl
  obtain ⟨_, -, hts, hmemr, ε, hε, hεs⟩ :=
    S.exists_chartSlice_survival_near (⟨x₀, rfl⟩ : S.slice (S.time x₀))
  have hx₀s : ∀ s, τ - ε < s → s < τ + ε → s ≤ 0 → s ∈ S.survivalTimes x₀ :=
    fun s h1 h2 h3 => hεs _ hmemr ⟨⟨by rw [hx₀t]; exact h1, by rw [hx₀t]; exact h2⟩, hmem s h3⟩
  -- the step `b`
  set b : ℝ := min (ε / 2) (min ((T - ty) / 2) (-τ / 2)) with hbdef
  have hb0 : 0 < b := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hb1 : b ≤ ε / 2 := min_le_left _ _
  have hb2 : b ≤ (T - ty) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hb3 : b ≤ -τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hx₀surv : Icc (S.time x₀) (S.time x₀ + b) ⊆ S.survivalTimes x₀ := fun s hs => by
    rw [hx₀t] at hs
    exact hx₀s s (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.2])
  have hysurv : ∀ s, ty ≤ s → s < T → s ∈ S.survivalTimes y := fun s h1 h2 => hsurv ⟨h1, h2⟩
  -- positivity at `z = y(T - b)`
  have hTb : T - b ∈ S.survivalTimes y := hysurv _ (by linarith) (by linarith)
  have hzt : S.time (S.survivalPoint y (T - b)) = T - b := S.time_survivalPoint hTb
  have hzpos : 0 < R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
      (S.survivalPoint y (T - b) : R.flow.SpaceTime) := by
    refine R.regularPartHeatKernel_pos hI hIl (S.survivalPoint y (T - b)).2 ?_
    change S.time (S.survivalPoint y (T - b)) < S.time x₀
    rw [hzt, hx₀t]
    linarith
  set κ := R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
    (S.survivalPoint y (T - b) : R.flow.SpaceTime) with hκ
  -- continuity of `K(x₀; ·)` along `y` at `T - b`
  have hcont := thm1560_continuousAt_kernel_survivalPoint hI hIn hIl hcompat
    (x₀ : R.flow.SpaceTime) y (σ₁ := ty) (σ₀ := T - b) (σ₂ := T - b / 2)
    (fun s hs => hysurv s hs.1 (by linarith [hs.2])) (by linarith) (by linarith)
    (by change T - b / 2 < S.time x₀; rw [hx₀t]; linarith)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (lt_mem_nhds (half_lt_self hzpos)))
  -- vanishing of `K(x₀(τ + b); y(σ))` as `σ ↗ T`
  have hx''t : S.time (S.survivalPoint x₀ (S.time x₀ + b)) = S.time x₀ + b :=
    S.time_survivalPoint (hx₀surv ⟨by linarith, le_rfl⟩)
  obtain ⟨δ, hδ, hδv⟩ := hvan (S.survivalPoint x₀ (S.time x₀ + b) : R.flow.SpaceTime)
    (by change T < S.time (S.survivalPoint x₀ (S.time x₀ + b)); rw [hx''t, hx₀t]; linarith)
    (by change S.time (S.survivalPoint x₀ (S.time x₀ + b)) < 0; rw [hx''t, hx₀t]; linarith)
    (κ / 2) (half_pos hzpos)
  set m : ℝ := min δ (min η (b / 2)) with hmdef
  have hm0 : 0 < m := lt_min hδ (lt_min hη (by linarith))
  have hm1 : m ≤ δ := min_le_left _ _
  have hm2 : m ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set σ : ℝ := T - m / 2 with hσ
  have hσS : σ ∈ S.survivalTimes y := hysurv σ (by linarith) (by linarith)
  have hlt1 := hδv σ ⟨by linarith, by linarith⟩ y rfl (S.survivalPoint y σ)
    (S.survivesTo_survivalPoint hσS)
  have heq := htr hRic hK Y Z hlim hB φ R C hZ hI hIn hcompat x₀ y b σ hb0.le
    (by change S.time x₀ + b < 0; rw [hx₀t]; linarith) hx₀surv
    (fun s hs => hysurv s (by linarith [hs.1]) (by linarith [hs.2]))
    (by change σ < S.time x₀; rw [hx₀t]; linarith)
  have hlt2 := hηball (y := σ - b) (by
    rw [Real.dist_eq, show σ - b - (T - b) = -(m / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith)
  change κ / 2 < R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
    (S.survivalPoint y (σ - b) : R.flow.SpaceTime) at hlt2
  change R.flow.regularPartHeatKernel
    (S.survivalPoint x₀ (S.time x₀ + b) : R.flow.SpaceTime)
    (S.survivalPoint y σ : R.flow.SpaceTime) < κ / 2 at hlt1
  change R.flow.regularPartHeatKernel
    (S.survivalPoint x₀ (S.time x₀ + b) : R.flow.SpaceTime)
    (S.survivalPoint y σ : R.flow.SpaceTime) = _ at heq
  linarith

/-- **`Thm1560NoEarlyDeathStatement` over the translation identity alone.** -/
theorem thm1560NoEarlyDeath_of_translation (htr : Thm1560KernelTranslationStatement.{u} E) :
    Thm1560NoEarlyDeathStatement.{u} E :=
  thm1560NoEarlyDeath_of_dense htr thm1560RegularTimesDense

/-- **Theorem 15.60, local survival, without the regular-slice leaf.** -/
theorem thm1560LocalSurvival_of_leaves' {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hnull : Thm1560WindowNullStatement.{u} E n Δ)
    (htr : Thm1560KernelTranslationStatement.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_children hrad hnull (thm1560NoEarlyDeath_of_translation htr)

/-- **Worldline completeness of the static codimension-two limit, without the regular-slice
leaf**: over the gluing core, the weak kernel form and the endpoint radius floor. -/
theorem codimTwoRegularWorldlineComplete_of_leaves' {n : ℕ}
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : Thm1560KernelWeakLeftStatement.{u} E)
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n) :
    CodimTwoRegularWorldlineCompleteStatementGen.{u} E n :=
  codimTwoRegularWorldlineComplete_of_children (thm1560RicciFlat_of_glueCore hcore)
    (thm1560KernelIdentity_of_glueCore hcore hW)
    (thm1560NoEarlyDeath_of_translation thm1560KernelTranslation)
    (codimTwoWorldlineBackward_of_radiusFloor hfloor)
    (codimTwoWorldlineForwardDeath_of_radiusFloor hfloor thm1560SlabRadiusDeath)

/-- **The static chart child, without the regular-slice leaf.** -/
theorem codimTwoRegularPointStaticChart_of_leaves' {n : ℕ}
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : Thm1560KernelWeakLeftStatement.{u} E)
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n) :
    CodimTwoRegularPointStaticChartStatementGen.{u} E n :=
  codimTwoRegularPointStaticChart_of_worldlineComplete
    (codimTwoRegularWorldlineComplete_of_leaves' hcore hW hfloor)

end RicciFlow.Bamler.Structure
