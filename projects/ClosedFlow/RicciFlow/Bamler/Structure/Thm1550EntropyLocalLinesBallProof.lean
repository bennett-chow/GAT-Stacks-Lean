/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesScale
import RicciFlow.Bamler.Structure.Thm1560LocalSurvivalProof
import RicciFlow.Bamler.Structure.Nash1545Closed
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Bamler.Spacetime.RegularPartDistance

/-! # A compact regular ball at an entropy floor (Theorem 15.50 (v))

Proof of the child `Thm1550EntropyBallStatement` (`Thm1550EntropyLocalLinesChildren.lean`),
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX line 5396,
with Theorem 15.45(b) (`Thm_NN_in_limit_b`, l.5254) and Lemma 15.16(g) (`Lem_tdrrm`, l.4760).

* `thm1550Ball_continuousOn_point`, `thm1550Ball_compact` (generic): the time-`t` points of the
  regular part, read in the slice `𝒳_t`, depend continuously on the space-time point (in a
  regular chart they are `φ_t ∘ pr₁ ∘ φ⁻¹`); so a compact closure of a slice ball of the
  regular-part space-time gives a compact `K ⊆ ℛ_t` containing the `d_{g_t}`-ball
  (`regularPartSpacetime_sliceEDist`).
* `thm1550EntropyBall`: as in `thm1560LocalSurvival_of_children`, pass to the subsequence of
  `thm1560WindowRadius` (radius `r̃`) and a window `(a, 0)` of a far tail. With `σ = r²`, the
  null condition for `𝒮*` follows from `ν(𝒮) = 0` and `ℛ ⊆ ℛ*` (`limitRowRegularStar`), and
  `𝒩` is the same in the window (`limitPointedNashRestrict`). Theorem 15.45(b)′ (`thm1545b'`)
  gives `z ∈ ℛ*` and `r̃(z) ≥ ε₀ r`; Lemma 15.16(g) (`lem1516g`) gives a compact closure of the
  slice ball of radius `ε₀ r / 2 < r̃(z)`. Journal Proposition 9.17(c)
  (`regularBallsAgree_of_isHConcentrated`, the window flow being `H`-concentrated and almost
  always intrinsic) turns the `d_{g_t}`-ball into the `d_t`-ball. The window slice is the slice
  of `R.flow` with the same metric, and its regular points are those of `R.flow`
  (`isRegularPoint_restrict_iff`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Compact sets of regular slice points -/

open scoped Classical in
/-- The point of a space-time point read in the slice `𝒳_t` (junk `x₀` at other times). -/
def thm1550BallPoint {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x₀ : F.Slice t)
    (y : F.SpaceTime) : F.Slice t :=
  if h : y.time = t then cast (congrArg F.Slice h) y.point else x₀

/-- At a space-time point of time `t`, `thm1550BallPoint` recovers the point. -/
theorem thm1550BallPoint_mk {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x₀ p : F.Slice t) :
    thm1550BallPoint F t x₀ ⟨t, p⟩ = p := by
  unfold thm1550BallPoint
  simp

/-- `⟨t, thm1550BallPoint y⟩ = y` at points of time `t`. -/
theorem thm1550BallPoint_spec {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x₀ : F.Slice t)
    (y : F.SpaceTime) (hy : y.time = t) :
    (⟨t, thm1550BallPoint F t x₀ y⟩ : F.SpaceTime) = y := by
  obtain ⟨τ, p⟩ := y
  change τ = t at hy
  subst hy
  rw [thm1550BallPoint_mk]

/-- **Regular points of time `t` depend continuously on the space-time point.** -/
theorem thm1550Ball_continuousOn_point {I : Set ℝ} (F : MetricFlow.{u} I) (t : I)
    (x₀ : F.Slice t) :
    ContinuousOn (thm1550BallPoint F t x₀) {y | y ∈ F.regularPart ∧ y.time = t} := by
  intro y₀ hy₀
  obtain ⟨c, -, p₀, rfl⟩ := hy₀.1
  have hs : (t : ℝ) ∈ c.times := by
    have h : ((p₀.2 : ℝ)) = t := congrArg Subtype.val hy₀.2
    exact h ▸ p₀.2.2
  have heq : ∀ p ∈ c.toSpaceTime ⁻¹' {y | y ∈ F.regularPart ∧ y.time = t},
      thm1550BallPoint F t x₀ (c.toSpaceTime p) = c.slice ⟨t, hs⟩ p.1 := by
    rintro ⟨q, s⟩ ⟨-, hst⟩
    have h' : ((c.toSpaceTime (q, s)).time : ℝ) = t := congrArg Subtype.val hst
    have hsτ : s = ⟨t, hs⟩ := Subtype.ext h'
    subst hsτ
    exact thm1550BallPoint_mk F t x₀ _
  have hcont : ContinuousAt (fun p : c.Carrier × c.times => c.slice ⟨t, hs⟩ p.1) p₀ :=
    ((c.continuous_slice _).comp continuous_fst).continuousAt
  rw [ContinuousWithinAt, nhdsWithin, ← c.isOpenEmbedding_toSpaceTime.map_nhds_eq,
    ← Filter.map_inf_principal_preimage, tendsto_map'_iff]
  have h1 : Tendsto (fun p : c.Carrier × c.times => c.slice ⟨t, hs⟩ p.1)
      (𝓝 p₀ ⊓ 𝓟 (c.toSpaceTime ⁻¹' {y | y ∈ F.regularPart ∧ y.time = t}))
      (𝓝 (thm1550BallPoint F t x₀ (c.toSpaceTime p₀))) := by
    rw [heq p₀ hy₀]
    exact hcont.tendsto.mono_left inf_le_left
  exact h1.congr' (eventually_inf_principal.2 (Eventually.of_forall fun p hp => (heq p hp).symm))

/-- **A compact closure of a slice ball of the regular-part space-time** gives a compact set of
regular points of `𝒳_t` containing the `d_{g_t}`-ball. -/
theorem thm1550Ball_compact {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (t : I) (x : F.Slice t) (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) (r : ℝ)
    (hcomp : IsCompact (closure (((↑) : (F.regularPartSpacetime hI hIn hc).slice
        ((F.regularPartSpacetime hI hIn hc).time ⟨⟨t, x⟩, hx⟩) → F.regularPart) ⁻¹'
        (F.regularPartSpacetime hI hIn hc).sliceBall ⟨⟨t, x⟩, hx⟩ r))) :
    ∃ K : Set (F.Slice t), IsCompact K ∧ (∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ z, F.regularSliceEDist t x z < ENNReal.ofReal r → z ∈ K := by
  let ι : (F.regularPartSpacetime hI hIn hc).slice
      ((F.regularPartSpacetime hI hIn hc).time ⟨⟨t, x⟩, hx⟩) → F.SpaceTime :=
    fun y => ((y : F.regularPart) : F.SpaceTime)
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hmaps : ∀ y, ι y ∈ {w : F.SpaceTime | w ∈ F.regularPart ∧ w.time = t} := fun y =>
    ⟨(y : F.regularPart).2, Subtype.ext (by exact y.2)⟩
  have hG : Continuous (fun y => thm1550BallPoint F t x (ι y)) :=
    (thm1550Ball_continuousOn_point F t x).comp_continuous hι hmaps
  refine ⟨(fun y => thm1550BallPoint F t x (ι y)) '' closure (((↑) :
      (F.regularPartSpacetime hI hIn hc).slice
        ((F.regularPartSpacetime hI hIn hc).time ⟨⟨t, x⟩, hx⟩) → F.regularPart) ⁻¹'
        (F.regularPartSpacetime hI hIn hc).sliceBall ⟨⟨t, x⟩, hx⟩ r),
    hcomp.image hG, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    rw [thm1550BallPoint_spec F t x (ι y) (hmaps y).2]
    exact (hmaps y).1
  · intro z hz
    have hzr : (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart :=
      F.mem_regularPart_of_regularSliceEDist_ne_top (y := x)
        (by rw [F.regularSliceEDist_comm]; exact ne_top_of_lt hz)
    let y : (F.regularPartSpacetime hI hIn hc).slice
        ((F.regularPartSpacetime hI hIn hc).time ⟨⟨t, x⟩, hx⟩) := ⟨⟨⟨t, z⟩, hzr⟩, rfl⟩
    refine ⟨y, subset_closure ⟨rfl, ?_⟩, thm1550BallPoint_mk F t x z⟩
    change (F.regularPartSpacetime hI hIn hc).sliceEDist t ⟨⟨t, x⟩, hx⟩ ⟨⟨t, z⟩, hzr⟩ < _
    rw [F.regularPartSpacetime_sliceEDist hI hIn hc t x z hx hzr]
    exact hz

/-! ## The ball -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`Thm1550EntropyBallStatement`**, proved. -/
theorem thm1550EntropyBall : Thm1550EntropyBallStatement.{u} E := by
  intro _
  obtain ⟨ε₀, hε₀, h45'⟩ := thm1545b'.{u} E
  refine ⟨ε₀, hε₀, ?_⟩
  intro Y Z hlim φ R C hZ _ _ _ _ z hz σ hσ _ hs hnull hN
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have ht0 : (z.time : ℝ) < 0 := hz.2.2
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ σ = r ^ 2 :=
    ⟨Real.sqrt σ, Real.sqrt_pos.2 hσ, (Real.sq_sqrt hσ.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  obtain ⟨φ', C', hZ', rad, hrad'⟩ := thm1560WindowRadius.{u} (E := E) Y Z hlim φ R C hZ
  have hεr : 0 < ε₀ * r := mul_pos hε₀ hr
  have hr2 : 0 < r ^ 2 := by positivity
  set a : ℝ := (z.time : ℝ) - r ^ 2 - 1 with ha
  have ha0 : a < 0 := by linarith
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hS
  have hsw : (z.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, ht0⟩
  -- the window as an open time restriction of `R.flow`
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, a < s → s < 0 → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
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
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a + t) / 2 < (t : ℝ) by linarith⟩
  -- the point `z` in the window
  let yw := limitRowWindowPoint Z φ' R N a z.time.2 hsw z.point
  have hyw : yw ∈ (limitRowWindow Z φ' R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z φ' R hZ'.2.1 N a _ hsw _ hz.1
  have hwin : Icc ((yw.time : ℝ) - r ^ 2) yw.time ⊆
      (limitRowWindow Z φ' R N a none).times := fun s hs' => by
    have h1 : (z.time : ℝ) - r ^ 2 ≤ s := hs'.1
    have h2 : s ≤ (z.time : ℝ) := hs'.2
    exact hJmem s (by linarith) (by linarith)
  have hbase : (yw.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    hwin ⟨le_rfl, sub_le_self _ hr2.le⟩
  have hNw : -ε₀ ≤ limitPointedNash (limitRowWindow Z φ' R N a none).flow
      (Module.finrank ℝ E) yw (r ^ 2) := by
    have heq := limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft
      (Module.finrank ℝ E) yw (r ^ 2) hbase
    exact hN.trans_eq heq.symm
  have hstar := limitRowRegularStar E Y Z hlim φ' R C' hZ' a N hS hS.ordConnected_times hInw
    hS.regularPartsCompatible'
  have hnullw : (limitRowWindow Z φ' R N a none).flow.kernel ⟨_, hbase⟩ yw.time
      (show (yw.time : ℝ) - r ^ 2 ≤ yw.time from sub_le_self _ (sq_nonneg r)) yw.point
      {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ' R N a none).flow.SpaceTime) ∉
        smoothSet (limitRowWindowCorrespondence Z φ' R C' N a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hInw hS.regularPartsCompatible'} = 0 := by
    refine measure_mono_null ?_ hnull
    intro w hw hreg
    apply hw
    exact hstar ((isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
      _).mpr hreg)
  -- the radius of 15.45(b)'
  let Rw : (limitRowWindow Z φ' R N a none).flow.SpaceTime → ℝ≥0∞ :=
    fun X => rad (R.flow.restrictSpaceTimeEquiv inter_subset_right X).val
  have hRw : ∀ X : ∀ o, (limitRowWindow Z φ' R N a o).flow.SpaceTime,
      (∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, ((X none).time : ℝ) < s) →
      (limitRowWindowCorrespondence Z φ' R C' N a).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
      Tendsto (fun k => (limitRowWindowNashSupportRow' Z φ' R N a k).radius (X (some k)))
        atTop (𝓝 (Rw (X none))) := fun X _ hc => hrad' a N hlt hS X hc
  obtain ⟨hsmooth, hRad⟩ := h45' (limitRowWindow Z φ' R N a)
    (limitRowWindowCorrespondence Z φ' R C' N a) (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ' R N a) ⟨0, fun _ => le_rfl⟩ Rw hRw yw r hr
    (limitRowWindow_htop yw) hwin hnullw hNw
  have hpos : 0 < Rw yw := (ENNReal.ofReal_pos.2 hεr).trans_le hRad
  -- Lemma 15.16(g): a compact closure of the slice ball of radius `ε₀ r / 2`
  obtain ⟨Tstar, -, -, -, hU, -⟩ := lem1516g.{u} (E := E) (limitRowWindow Z φ' R N a)
    (limitRowWindowCorrespondence Z φ' R C' N a) (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ' R N a) ⟨0, fun _ => le_rfl⟩
    ⟨0, fun s hs => hs.2.2.le⟩ Rw hRw yw hsmooth (limitRowWindow_htop yw) hpos hyw
  have hr' : 0 < ε₀ * r / 2 := by positivity
  have hlt' : ENNReal.ofReal (ε₀ * r / 2) < Rw yw :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hεr).2 (by linarith)) hRad
  have hcomp := hU.1 (ε₀ * r / 2) hr' hlt'
  obtain ⟨K, hK, hKreg, hKball⟩ := thm1550Ball_compact
    (F := (limitRowWindow Z φ' R N a none).flow) (hS.ordConnected_times none) (hInw none)
    (hS.regularPartsCompatible' none) yw.time yw.point hyw (ε₀ * r / 2) hcomp
  -- Proposition 9.17(c) on the window
  have hIlw : ∀ s ∈ (limitRowWindow Z φ' R N a none).times,
      ∃ s' ∈ (limitRowWindow Z φ' R N a none).times, s' < s := by
    intro s hs'
    have hs'' : s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times := hs'
    exact ⟨(a + s) / 2, hJmem _ (by linarith [hs''.1.2.1]) (by linarith [hs''.1.2.2]),
      by linarith [hs''.1.2.1]⟩
  have hagree := regularBallsAgree_of_isHConcentrated (hS.hConcentrated none)
    (hS.isAlmostAlwaysIntrinsic none) (hS.ordConnected_times none) hIlw
  refine ⟨K, hK, fun w hw => (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ
    hopen hleft _).mp (hKreg w hw), fun w _ hd => ?_⟩
  have h1 := ((hagree yw.time yw.point (ε₀ * r / 2) hr' hyw ⟨K, hK, hKreg, hKball⟩ w).1).2
    (edist_lt_ofReal.2 hd)
  exact hKball w h1

end RicciFlow.Bamler.Structure
