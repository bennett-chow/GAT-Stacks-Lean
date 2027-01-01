/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWidePotentialProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloorUpperPass

/-! # (LR-U): upper bounds of the row pole kernels pass to `v^∞` at converging times, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c));
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`
(lines 7240–7294).

`limitRowUpperPassAlong : LimitRowUpperPassAlongStatement E` is the varying-time form of the
proved `weakBckwdsDevAnchorUpperPass`, with the same glue: the convergence within `C` along `κ`
is moved to `φ ∘ κ` (`centredLimitPointsConverge_toSubseq`, `isLimitRowSlabLimit_subseq`), then
to the window `(s₀ - 1, 0)` of a tail far enough that both the window setting holds and the
times `s k → s₀ < 0` lie in the window, and `limitRowWindowDensityPassUpper` (which reads the
row kernels at the varying times of the window points) gives `v^∞(x∞) ≤ c`. `x∞ ∈ ℛ` is moved
into `ℛ*` of the window only by `limitRowRegularStar`.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input; neither
`ℛ = ℛ*` nor `ℛ* ⊆ ℛ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (LR-U), proved**: `LimitRowUpperPassAlongStatement`. See the module docstring. -/
theorem limitRowUpperPassAlong : LimitRowUpperPassAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s s₀ x xinf hx htime hs₀ hs hconv c hup
  have hR : R.times = Iic 0 := hZ.2.1
  -- move to `φ ∘ κ`
  obtain ⟨xs, hxs, hb⟩ := centredLimitPointsConverge_toSubseq (Z := Z) (φ := φ) (R := R)
    (C := C) (ψ := κ) (s := s) (q := x) (p := xinf) hconv
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  -- the window `(s₀ - 1, 0)` of a far tail, far enough that the times `s k` lie in it
  set w : ℝ := s₀ - 1 with hwdef
  have hw0 : w < 0 := by linarith
  have hsW : ∀ᶠ k in atTop, s k ∈ Ioo w 0 :=
    hs.eventually (Ioo_mem_nhds (by linarith) hs₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsW
  obtain ⟨M₀, hM₀⟩ := hZ'.exists_setting_restrict hlim w
  set M : ℕ := max M₀ N with hMdef
  have hNM : N ≤ M := le_max_right _ _
  obtain ⟨hlt, hS⟩ := hM₀ M (le_max_left _ _)
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial hw0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hκM : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XB := limitRowFamilyPoint (Z := Z) (φ := (φ ∘ κ)) (R := R) xinf xs with hXB
  have htB : ∀ o : Option ℕ, ((XB (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (xinf.time : ℝ) ∈ Ioo w 0
      rw [htime]
      exact ⟨by linarith, hs₀⟩
    | some k =>
      change ((xs (k + M)).time : ℝ) ∈ Ioo w 0
      rw [(hxs (k + M)).1]
      exact hN _ (hNM.trans (Nat.le_add_left _ _))
  have hwB := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z (φ ∘ κ) R M)
    ((thm1528SubseqCorrespondence Z φ R C κ).reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).time) htB
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).point) ∅ (hb.comp_strictMono hκM)
  let WB : ∀ o, (limitRowWindow Z (φ ∘ κ) R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XB (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z (φ ∘ κ) R M o).subset (XB (o.map (fun k => k + M))).time.2, htB o⟩,
        (XB (o.map (fun k => k + M))).time.2⟩⟩, (XB (o.map (fun k => k + M))).point⟩
  have hWB : (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M w).PointConvergesWithin
      (fun o => (extend (WB none) (fun n => WB (some n)) o).time)
      (fun o => (extend (WB none) (fun n => WB (some n)) o).point) (∅ ∩ Ioo w 0) := by
    have he : WB = extend (WB none) (fun n => WB (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwB
  have hWBid := (pointConvergesWithin_congr
    (extend_comp (P := limitRowWindow Z (φ ∘ κ) R M w) id (WB none) (fun n => WB (some n)))
    _).mp (hWB.comp_strictMono strictMono_id)
  -- `x∞ ∈ ℛ ⊆ ℛ*` of the window (the only use of `ℛ ⊆ ℛ*`)
  have hy : WB none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M w) (∅ ∩ Ioo w 0) hI hIn hcompat :=
    limitRowRegularStar E Y Z hlim (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) hZ' w M hS
      hI hIn hcompat (limitRowWindowPoint_mem_regularPart Z (φ ∘ κ) R hR M w xinf.time.2
        (htB none) xinf.point hx)
  -- the kernel bounds at the varying times `s (k + M)`
  have hup' : ∀ᶠ k in atTop, (Z ((φ ∘ κ) (id k + M))).K (Z ((φ ∘ κ) (id k + M))).p
      (Z ((φ ∘ κ) (id k + M))).T (show (Z ((φ ∘ κ) (id k + M))).M from (WB (some k)).point.val)
      ((Z ((φ ∘ κ) (id k + M))).T + ((WB (some k)).time : ℝ)) ≤ c := by
    filter_upwards [(tendsto_add_atTop_nat M).eventually hup] with k hk
    have e1 := (hxs (k + M)).1
    have e2 := (hxs (k + M)).2
    change (Z ((φ ∘ κ) (k + M))).K (Z ((φ ∘ κ) (k + M))).p (Z ((φ ∘ κ) (k + M))).T
      (xs (k + M)).point.val
      ((Z ((φ ∘ κ) (k + M))).T + ((xs (k + M)).time : ℝ)) ≤ c
    rw [e1, e2]
    exact hk
  exact limitRowWindowDensityPassUpper hZ' hlt hS hIn strictMono_id (WB none)
    (fun k => WB (some k)) hWBid hy c hup'

/-- **(LR-PF) over (LR-P) alone**: (LR-U) is `limitRowUpperPassAlong`. -/
theorem limitRowRadiusW1PotentialFloor_of_pointLimit
    (hP : LimitRowRadiusW1PointLimitStatement.{u} E) :
    LimitRowRadiusW1PotentialFloorStatement.{u} E :=
  limitRowRadiusW1PotentialFloor_of_children hP limitRowUpperPassAlong

end RicciFlow.Bamler.Structure
