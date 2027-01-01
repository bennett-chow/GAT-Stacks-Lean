/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWorldlineRadiusFloor
import RicciFlow.Bamler.Structure.Thm1560LocalSurvivalProof

/-! # `Thm1560SlabRadiusDeathStatement`: the death clause of `Lem_tdrrm` (g) for `r̃`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (g), l.4752–4760, proof
l.4830–4844, via Bamler II Theorem 9.24 (`lem1516g_finite`).

## Proof

Let `t = 𝔱(x)`. Choose `r'` with `√(T - t) < r' < r`, so `T - t < r'²` and `r' < r̃(x)`, and
the height `T⁺ = min (r'²) (T/2 - t) > T - t` (as `T < 0`). On the window `(t - r'² - 1, 0)` of
a far tail of `φ ∘ ψ`, `lem1516g_finite` at radius `r'` and height `T⁺` returns `T' ≤ T⁺`.

* `T' < T - t` is impossible: the death clause would kill the centre at `t + T' ∈ [t, T)`.
* `T' > T - t` is impossible: unscathedness would keep the centre alive at `T`.

So `T' = T - t < T⁺`, and the kernel clause on `B(x, r'/2)` at time `t + T' = T`, transported
to `ℛ` of `R.flow` by `thm1560_supTendstoZero_restrict`, is the claim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Lem_tdrrm` (g), the death clause for the slab radius on `ℛ`** (Bamler III, l.4752–4760):
a worldline dying at `T` within `r̃²` of its start makes every later kernel vanish along it. -/
theorem thm1560SlabRadiusDeath : Thm1560SlabRadiusDeathStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x r T hr hrL hxT hT0 hTr hIco hTS
    x'' hx''1 hx''2
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with ht_def
  -- the radius `r'` and the height `T⁺`
  set q : ℝ := Real.sqrt (T - t) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqr : q < r := (Real.sqrt_lt' hr).2 hTr
  have hq2 : q ^ 2 = T - t := Real.sq_sqrt (by linarith)
  set r' : ℝ := (q + r) / 2 with hr'_def
  have hr' : 0 < r' := by positivity
  have hr'r : r' < r := by linarith
  have hqr' : q < r' := by linarith
  have hTr' : T - t < r' ^ 2 := by rw [← hq2]; nlinarith
  have hrL' : ENNReal.ofReal r' < Rad x.val :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 hr'r).trans_le hrL
  have hr2 : 0 < r' ^ 2 := pow_pos hr' 2
  set a : ℝ := t - r' ^ 2 - 1 with ha_def
  have hx0 : t < 0 := by linarith
  have ha0 : a < 0 := by linarith
  have hZ' := isLimitRowSlabLimit_subseq hZ hRad.1
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hSw⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hSw
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hx0⟩
  -- the window as an open time restriction of `R.flow`
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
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
  have hcJ := hSw.regularPartsCompatible' none
  -- the point `x` in the window, and a window family converging to it
  let xw := limitRowWindowPoint Z (φ ∘ ψ) R N a (x : R.flow.SpaceTime).time.2 hsw
    (x : R.flow.SpaceTime).point
  have hxw : xw ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z (φ ∘ ψ) R hZ'.2.1 N a _ hsw _ x.2
  obtain ⟨X, hX0, hXc, -⟩ := hSw.converges.exists_pointConvergesWithin_of_full_times
    (hSw.ordConnected none) (fun n => hSw.fullyDefined (some n))
    (fun n => (hInw (some n)).nonempty) hSw.hConcentrated xw
  have hxX : X none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart := hX0 ▸ hxw
  have hXt : ((X none).time : ℝ) = t := by rw [hX0]; rfl
  have hTconv := hRad.2 x.val a N hlt hSw X (by rw [hX0]; rfl) hXc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r' <
      (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)) :=
    hTconv.eventually (eventually_gt_nhds hrL')
  let SJ := (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJ (hInw none) hcJ
  let xr : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPart := ⟨X none, hxX⟩
  let e := restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJ hopen hleft
  have hex : (e xr).val = x := by
    apply Subtype.ext
    rw [restrictRegularPartHomeomorph_apply]
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = x.val
    rw [hX0]
    rfl
  have hxrt : ((xr.1.time : ℝ)) = t := hXt
  have hsurvJ :
      SJ.survivalTimes xr = S.survivalTimes x ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) := by
    have h : SJ.survivalTimes xr =
        S.survivalTimes (e xr).val ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :=
      survivalTimes_restrictRegularPart (F := R.flow) inter_subset_right hJ hopen hleft
        hI hIn (hInw none) hcompat hcJ xr
    rw [hex] at h
    exact h
  -- the finite-radius output at the height `T⁺`
  set Tp : ℝ := min (r' ^ 2) (T / 2 - t) with hTp_def
  have hTpr : Tp ≤ r' ^ 2 := min_le_left _ _
  have hTpT : Tp ≤ T / 2 - t := min_le_right _ _
  have hTlTp : T - t < Tp := lt_min hTr' (by linarith)
  have hTp : 0 < Tp := by linarith
  obtain ⟨T', hT', -, hU, hd⟩ := lem1516g_finite lem1516gRowGeometry hSw hInw one_pos
    (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a) ⟨0, fun _ => le_rfl⟩ X hXc hxX hr' hTp
    hTpr ⟨T / 4, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩ hev
  -- `T' = T - t`
  have hT'eq : T' = T - t := by
    rcases lt_trichotomy T' (T - t) with hlt' | heq | hgt
    · exfalso
      obtain ⟨hdie, -⟩ := hd (by linarith) ⟨T / 4, (hJmem _ (by linarith) (by linarith)).1,
        by rw [hXt]; linarith⟩
      refine hdie xr (mem_openParabolicNbhd_self hr' hr2 hT'.1) ?_
      change ((xr.1.time : ℝ)) + T' ∈ SJ.survivalTimes xr
      rw [hsurvJ, hxrt]
      exact ⟨hIco ⟨by linarith [hT'.1], by linarith⟩,
        hJmem _ (by linarith [hT'.1]) (by linarith)⟩
    · exact heq
    · exfalso
      have hTJ : T ∈ SJ.survivalTimes xr := hU.2 xr (SJ.mem_sliceBall_self hr')
        ⟨⟨by change (xr.1.time : ℝ) - r' ^ 2 < T; rw [hxrt]; linarith,
          by change T < (xr.1.time : ℝ) + T'; rw [hxrt]; linarith⟩,
          hJmem _ (by linarith) hT0⟩
      rw [hsurvJ] at hTJ
      exact hTS hTJ.1
  obtain ⟨-, hvan⟩ := hd (by linarith) ⟨T / 4, (hJmem _ (by linarith) (by linarith)).1,
    by rw [hXt]; linarith⟩
  -- the kernel clause at `x''`, transported to `ℛ`
  have hx''J : ((x''.time : ℝ)) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    hJmem _ (by linarith) hx''2
  let x''w := (R.flow.restrictSpaceTimeEquiv (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).symm ⟨x'', hx''J⟩
  have hv := hvan (r' / 2) (by linarith) x''w (by
    change ((X none).time : ℝ) + T' < (x''.time : ℝ)
    rw [hXt, hT'eq]; linarith)
  have hTeq : ((X none).time : ℝ) + T' = T := by rw [hXt, hT'eq]; ring
  rw [hTeq] at hv
  have htr := thm1560_supTendstoZero_restrict inter_subset_right hJ hopen hleft hI hIn hIl
    (hInw none) hcompat hcJ xr (by positivity : (0 : ℝ) < r' / 2)
    (by rw [hxrt]; exact hxT)
    (hJmem _ (by linarith) hT0) x''w hv
  rw [hex] at htr
  exact htr

end RicciFlow.Bamler.Structure
