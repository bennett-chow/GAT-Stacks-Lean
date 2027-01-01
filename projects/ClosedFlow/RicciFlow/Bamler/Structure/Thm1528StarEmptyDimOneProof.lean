/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528CoverViaPole
import RicciFlow.Bamler.Structure.LimitRowWindowRadiusTransferProof
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-! # `𝒮*` is empty in dimension one

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4991–4995), the child `Thm1528StarEmptyLargeDeltaStatement`
of `thm1528Cover_of_pole` at `n = 1`. For `n ≥ 2` and `Δ = 4` the child is
`thm1528StarEmptyLargeDelta_of_le`; `n = 1` is the only case it misses.

## Proof

On a one-dimensional manifold the Riemann tensor vanishes identically
(`metricRm04At_eq_zero_of_finrank_le_one`, foundation), so every row point has curvature radius
`⊤` (`curvatureRadius_eq_top_of_flat`). Every window point is the limit of a window family
(`exists_pointConvergesWithin_of_full_times`), along which the row radii tend to `r̃`; the
constant sequence `⊤` forces `r̃ = ⊤ ≠ 0`. So `𝒮* = {r̃ = 0}` is empty, for every `Δ` and
without using Assumption 15.6.

## Results

* `thm1528StarEmptyLargeDelta_dimOne` — the child at `n = 1`, for every `Δ`;
* `thm1528StarEmptyLargeDelta_dimOne_four` — the instance `hbig1` bound by the box closers of
  `BoxesTwoSixteenEighteenRebind.lean`;
* `thm1528Cover_dimOne` — `Thm1528CoverStatement E 1 Δ` for every `Δ`, unconditionally, through
  `thm1528Cover_of_pole` and the proved radius transfer `limitRowWindowRadiusTransfer`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Rows over a one-dimensional model are flat**: the Riemann tensor of every metric of the
row vanishes at every time and point. -/
theorem limitRow_rm04_eq_zero_of_finrank_le_one {Y : ℝ} (X : LimitRow.{u} E Y)
    (hE : Module.finrank ℝ E ≤ 1) (s : ℝ) (y : X.M) : X.S.base.rm04 s y = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  change metricRm04 (X.S.base.metric s) y = 0
  rw [metricRm04_apply]
  exact metricRm04At_eq_zero_of_finrank_le_one _ hE y

/-- **Rows over a one-dimensional model have infinite curvature radius** everywhere. -/
theorem limitRow_curvatureRadius_eq_top_of_finrank_le_one {Y : ℝ} (X : LimitRow.{u} E Y)
    (hE : Module.finrank ℝ E ≤ 1) (y : X.M) (t : ℝ) : curvatureRadius X.S y t = ⊤ :=
  curvatureRadius_eq_top_of_flat X.S
    (fun s _ y => limitRow_rm04_eq_zero_of_finrank_le_one X hE s y) y t

/-- **A window family through a window point of the limit** (Bamler II,
`SYNThmExistencConvSeq`, `exists_pointConvergesWithin_of_full_times`); the version of
`selbr_exists_window_family_at` without a subsequence. -/
theorem limitRowWindow_exists_family_at [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {a : ℝ} {M : ℕ}
    (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (w : (limitRowWindow Z φ R M a none).flow.SpaceTime) :
    ∃ X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime, X none = w ∧
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) := by
  have hsw : (w.time : ℝ) ∈ Ioo a 0 := w.time.2.1.2
  have hne : ∀ k, ((limitRowWindow Z φ R M a (some k)).times).Nonempty :=
    fun k => ⟨w.time, hS.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) hne hS.hConcentrated w
  exact ⟨X, hX, hconv⟩

/-- **`𝒮*` is empty in dimension one**, for every `Δ`: the child of `thm1528Cover_of_pole` at
`n = 1`. Every row radius is `⊤`, so the window radius `r̃` is `⊤` at every window point. -/
theorem thm1528StarEmptyLargeDelta_dimOne {Δ : ℕ} :
    Thm1528StarEmptyLargeDeltaStatement.{u} E 1 Δ := by
  intro _ hn _ _ Y Z _ φ R C _ a M hlt hS rad hrad
  have hE : Module.finrank ℝ E ≤ 1 := hn.le
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hsw, h0⟩
  obtain ⟨X, hX, hconv⟩ := limitRowWindow_exists_family_at hlt hS
    (limitRowWindowPoint Z φ R M a z.time.2 hsw z.point)
  have h := hrad z hsw X hX hconv
  have htop : (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k (X (some k)))
      ((Z (φ (k + M))).T + (X (some k)).time)) = fun _ => (⊤ : ℝ≥0∞) :=
    funext fun k => limitRow_curvatureRadius_eq_top_of_finrank_le_one _ hE _ _
  rw [htop] at h
  have heq : (⊤ : ℝ≥0∞) = rad z := tendsto_nhds_unique tendsto_const_nhds h
  rw [h0] at heq
  exact ENNReal.top_ne_zero heq

/-- **The binder `hbig1` of the 2.16′/2.18/2.18(e) box closers** (`n = 1`, `Δ = 4`). -/
theorem thm1528StarEmptyLargeDelta_dimOne_four :
    Thm1528StarEmptyLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4 :=
  thm1528StarEmptyLargeDelta_dimOne

/-- **Theorem 15.28(a) in dimension one, for every `Δ`**, unconditionally: `thm1528Cover_of_pole`
over `thm1528StarEmptyLargeDelta_dimOne` and the proved radius transfer. -/
theorem thm1528Cover_dimOne {Δ : ℕ} : Thm1528CoverStatement.{u} E 1 Δ :=
  thm1528Cover_of_pole thm1528StarEmptyLargeDelta_dimOne limitRowWindowRadiusTransfer

end RicciFlow.Bamler.Structure
