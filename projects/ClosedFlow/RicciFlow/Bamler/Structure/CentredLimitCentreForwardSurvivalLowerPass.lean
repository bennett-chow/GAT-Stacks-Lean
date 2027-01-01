/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedPass
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren

/-! # Lower bounds of the row pole kernels pass to `v^∞` at regular points

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.21(a),
density line, and (c)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7112–7118.

`limitRowRegularDensityLowerPass`: for an `𝔽`-limit `(φ, R, C)` of limit rows, row points
converging within `C` along `κ`, at a fixed shifted time `s₀ < 0`, to `x∞ ∈ ℛ` with
`𝔱x∞ = s₀`: if the pole kernels `K(p, T; x k, T + s₀)` are eventually `≥ c`, then
`v^∞(x∞) ≥ c`. The glue is that of `weakBckwdsDevAnchorUpperPass` (the move from `C` along `κ`
to the window `(s₀ - 1, 0)` of a far tail, `x∞ ∈ ℛ ⊆ ℛ*` only by `limitRowRegularStar`), with the
proved lower-bound pass `limitRowWindowDensityPass` in place of its mirror.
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

/-- **Lower bounds of the row pole kernels pass to `v^∞` at a regular limit point** (see the
module docstring). -/
theorem limitRowRegularDensityLowerPass [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {s₀ : ℝ} {x : ∀ k, (Z (φ (κ k))).M} {xinf : R.flow.SpaceTime}
    (hx : xinf ∈ R.flow.regularPart) (htime : (xinf.time : ℝ) = s₀) (hs₀ : s₀ < 0)
    (hconv : CentredLimitPointsConverge C κ (fun _ => s₀) x xinf) (c : ℝ)
    (hlow : ∀ᶠ k in atTop, c ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (x k)
      ((Z (φ (κ k))).T + s₀)) :
    c ≤ limitRowStarDensity R hZ.2.1 xinf := by
  have hR : R.times = Iic 0 := hZ.2.1
  -- move to `φ ∘ κ`
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  set φ' : ℕ → ℕ := φ ∘ κ with hφ'
  set C' := thm1528SubseqCorrespondence Z φ R C κ with hC'
  obtain ⟨xs, hxs, hb⟩ := centredLimitPointsConverge_toSubseq (Z := Z) (φ := φ) (R := R)
    (C := C) (ψ := κ) (s := fun _ => s₀) (q := x) (p := xinf) hconv
  -- the window `(s₀ - 1, 0)` of a far tail
  set w : ℝ := s₀ - 1 with hwdef
  have hw0 : w < 0 := by linarith
  obtain ⟨M, hM⟩ := hZ'.exists_setting_restrict hlim w
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial hw0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hκM : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XB := limitRowFamilyPoint (Z := Z) (φ := φ') (R := R) xinf xs with hXB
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
      exact ⟨by linarith, hs₀⟩
  have hwB := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ' R M)
    (C'.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).time) htB
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).point) ∅ (hb.comp_strictMono hκM)
  let WB : ∀ o, (limitRowWindow Z φ' R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XB (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ' R M o).subset (XB (o.map (fun k => k + M))).time.2, htB o⟩,
        (XB (o.map (fun k => k + M))).time.2⟩⟩, (XB (o.map (fun k => k + M))).point⟩
  have hWB : (limitRowWindowCorrespondence Z φ' R C' M w).PointConvergesWithin
      (fun o => (extend (WB none) (fun n => WB (some n)) o).time)
      (fun o => (extend (WB none) (fun n => WB (some n)) o).point) (∅ ∩ Ioo w 0) := by
    have he : WB = extend (WB none) (fun n => WB (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwB
  have hWBid := (pointConvergesWithin_congr
    (extend_comp (P := limitRowWindow Z φ' R M w) id (WB none) (fun n => WB (some n)))
    _).mp (hWB.comp_strictMono strictMono_id)
  -- `x∞ ∈ ℛ ⊆ ℛ*` of the window (the only use of `ℛ ⊆ ℛ*`)
  have hy : WB none ∈ smoothSet (limitRowWindowCorrespondence Z φ' R C' M w) (∅ ∩ Ioo w 0)
      hI hIn hcompat :=
    limitRowRegularStar E Y Z hlim φ' R C' hZ' w M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ' R hR M w xinf.time.2 (htB none) xinf.point hx)
  have hlow' : ∀ᶠ k in atTop, c ≤ (Z (φ' (id k + M))).K (Z (φ' (id k + M))).p
      (Z (φ' (id k + M))).T (show (Z (φ' (id k + M))).M from (WB (some k)).point.val)
      ((Z (φ' (id k + M))).T + ((WB (some k)).time : ℝ)) := by
    filter_upwards [(tendsto_add_atTop_nat M).eventually hlow] with k hk
    have e1 := (hxs (k + M)).1
    have e2 := (hxs (k + M)).2
    change c ≤ (Z (φ' (k + M))).K (Z (φ' (k + M))).p (Z (φ' (k + M))).T (xs (k + M)).point.val
      ((Z (φ' (k + M))).T + ((xs (k + M)).time : ℝ))
    rw [e1, e2]
    exact hk
  exact limitRowWindowDensityPass Y Z hlim φ' R C' hZ' w M hlt hS hIn id strictMono_id
    (WB none) (fun k => WB (some k)) hWBid hy c hlow'

end RicciFlow.Bamler.Structure
