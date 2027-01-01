/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradWindowProof
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildrenPrime
import RicciFlow.Bamler.MetricFlow.NaturalFirstCountable

/-! # Children of (G′): Theorem 9.31(c) for moving points and for capture, and two proved steps

Bamler II, arXiv:2008.09298v2, `Thm_smooth_convergence` (Theorem 9.31(c)); Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (`Lem_conv_P_star`).

The primed tied compactness (G′) `LimitRowWindowTiedCompactnessStatement'`
(`CentredPastWindowTiedLimitChildrenPrime.lean`) is proved in
`LimitRowWindowTiedCompactnessProof.lean` over two named children, both Theorem 9.31(c) for the
glued maps `Dg` of `LimitRowSpacetimeMapsAlong''` (along the whole sequence):

* (G′-mv) `LimitRowGlueMovingPointStatement`: if `xₙ → x` in `ℛ*`, the row points
  `(Dg.map (σ n) xₙ, t(xₙ))` converge within `C` to `x` along `σ` (the field `point_tendsto` is
  the case of a constant sequence);
* (G′-conv) `LimitRowGlueCaptureStatement`: row points converging within `C` to `x ∈ ℛ*` along `σ`
  at times `sₙ` are eventually `Dg.map (σ n) x'ₙ` with `x'ₙ → x` and `t(x'ₙ) = sₙ`.

Proved here, with no further input:

* `lrwtk_C0`: the space-time bound of (G′) and (G′-mv) give the `C⁰` bound of the reads
  `y(Tₘ + t(x), Dg.map m x)` on compacta of `ℛ*` with times in `(a, b)` (by contradiction:
  bad points accumulate at some `x₀`, and (G′-mv) puts their images on a sequence converging within
  `C` to `x₀`, where (G′)'s hypothesis bounds them);
* `lrwtk_equicont`: with that bound, the reads are locally equicontinuous at every point of `ℛ*`
  with time in `(a, b)` (`limitRowHeatChartJetWindow` at order `1` and the mean value
  inequality on a chart ball, as `limitRowHeatReadEquicont_of_grad`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (G′-mv): Theorem 9.31(c) for moving points** (Bamler II Theorem 9.31(c)). For the
glued maps `Dg` along the whole sequence on the window `(a, 0)`, a subsequence `σ` and points
`xₙ → x` of `ℛ*` whose times lie in the row slabs, the row points `(Dg.map (σ n) xₙ, t(xₙ))`
converge within `C` to `x` along `σ`.

*Why true.* `{x} ∪ {xₙ}` is compact in `ℛ*`, so eventually in `U_{σ n}` (`exhausts`). The field
`point_tendsto` gives `(Dg.map (σ n) x, t(xₙ)) → x`; in a chart about `x` the maps are almost
isometric on the time slices (`slice_metric`) and almost static in time (`time_vector`), so the
row distance at time `T + t(xₙ)` between `Dg.map (σ n) xₙ` and `Dg.map (σ n) x` tends to `0`,
and within-`C` convergence is stable under such perturbations.

*Refute note.* Not vacuous: static flat rows with `Dg` the identity. The slab hypothesis on the
times is needed for the row points to be space-time points of the slab pairs. -/
def LimitRowGlueMovingPointStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id),
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat,
    ∀ xs : ℕ → R.flow.SpaceTime, Tendsto xs atTop (𝓝 x) →
    (∀ n, xs n ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
    (∀ n, ((xs n).time : ℝ) ∈ Ico (Z (φ (σ n))).shiftStart 0) →
    CentredLimitPointsConverge C σ (fun n => ((xs n).time : ℝ))
      (fun n => Dg.map (σ n) (xs n)) x

variable (E) in
/-- **Child (G′-conv): capture by the glued maps** (Bamler II Theorem 9.31(c): `xᵢ → x∞ ∈ ℛ*` within
`C` iff `xᵢ ∈ ψᵢ(U_i)` eventually and `ψᵢ⁻¹(xᵢ) → x∞`). For the glued maps `Dg` along the whole
sequence on the window `(a, 0)`, row points `xsₙ` of `Z (φ (σ n))` converging within `C` along
`σ` at times `sₙ → t(x)` to `x ∈ ℛ*` are eventually `Dg.map (σ n) x'ₙ` for points `x'ₙ → x` of
the limit with `t(x'ₙ) = sₙ`.

*Why true.* `Dg.map (σ n) x` at time `sₙ` also converges within `C` to `x` (`point_tendsto`), so
the row distance at time `T + sₙ` between it and `xsₙ` tends to `0`. On a compact chart
neighbourhood of `x` in `ℛ*`, eventually in `U_{σ n}`, the time-preserving maps are injective
(`injOn`) and almost isometric on slices (`slice_metric`), so the image of a slice ball of radius
`r` about `x` contains the row ball of radius `r/2` about `Dg.map (σ n) x` (lift a minimizing
geodesic); hence `xsₙ = Dg.map (σ n) x'ₙ` with `d(x'ₙ, x) ≲ 2 d(xsₙ, Dg.map (σ n) x) → 0` on
the slice `sₙ`, and `sₙ → t(x)`.

*Refute note.* Not vacuous (static flat rows, identity maps). Only an eventual identity is
claimed; `x ∈ ℛ*` is needed (at singular points there are no maps). -/
def LimitRowGlueCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id),
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat,
    ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 (x.time : ℝ)) → ∀ xs : ∀ n, (Z (φ (σ n))).M,
    CentredLimitPointsConverge C σ s xs x →
    ∃ x' : ℕ → R.flow.SpaceTime, Tendsto x' atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, ((x' n).time : ℝ) = s n ∧ Dg.map (σ n) (x' n) = xs n

/-! ## The `C⁰` bound -/

/-- **The `C⁰` bound of the reads from the space-time bound** (with (G′-mv)). -/
theorem lrwtk_C0 (hmov : LimitRowGlueMovingPointStatement.{u} E) [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit Z φ R C) {a b : ℝ} {M : ℕ} (ha : a < 0) (hb0 : b ≤ 0)
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id)
    {k : ℕ} (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ)
    (hbd : ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a b → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ s : ℕ → ℝ,
        Tendsto s atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ n, (Z (φ (κ n))).M,
        CentredLimitPointsConverge C κ s xs x' →
        ∀ᶠ n in atTop, ∀ j, |y (φ (κ n)) j ((Z (φ (κ n))).T + s n) (xs n)| ≤ Cb)
    (j : Fin k) (S : Set R.flow.SpaceTime) (hSc : IsCompact S)
    (hSs : S ⊆ limitRowStar Z φ R C M a hI hIn hcompat)
    (hSt : ∀ x ∈ S, (x.time : ℝ) ∈ Ioo a b) :
    ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
      |y (φ m) j ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ n : ℕ, ∃ᶠ m in atTop, M ≤ m ∧ ∃ x ∈ S,
      (n : ℝ) < |y (φ m) j ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| := fun n =>
    ((hcon n).and_eventually (eventually_ge_atTop M)).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨μ, hμ, hμP⟩ := extraction_forall_of_frequently hfr
  choose hμM xn hxnS hxnbig using hμP
  obtain ⟨x0, hx0S, ψ, hψ, hψt⟩ := hSc.tendsto_subseq hxnS
  have hσ : StrictMono (μ ∘ ψ) := hμ.comp hψ
  have htime : ∀ n, ((xn (ψ n)).time : ℝ) ∈ Ico (Z (φ ((μ ∘ ψ) n))).shiftStart 0 := fun n => by
    have h1 := hlt (μ (ψ n) - M)
    rw [Nat.sub_add_cancel (hμM (ψ n))] at h1
    have h2 := hSt _ (hxnS (ψ n))
    exact ⟨by simp only [Function.comp_apply]; linarith [h2.1], by linarith [h2.2]⟩
  have hconv := hmov Y Z htol φ R C hlim a M ha hlt hS hI hIn hcompat Dg (μ ∘ ψ) hσ x0
    (hSs hx0S) (xn ∘ ψ) hψt (fun n => hSs (hxnS _)) htime
  obtain ⟨U, hU, Cb, hCb⟩ := hbd x0 (Dg.star_subset_regular (hSs hx0S)) (hSt x0 hx0S)
  have hst : Tendsto (fun n => ((xn (ψ n)).time : ℝ)) atTop (𝓝 (x0.time : ℝ)) :=
    (R.flow.continuous_time.tendsto x0).comp hψt
  have hev := hCb (μ ∘ ψ) hσ x0 (mem_of_mem_nhds hU) _ hst _ hconv
  obtain ⟨n, hn, hnC⟩ := (hev.and (eventually_ge_atTop ⌈Cb⌉₊)).exists
  have h1 := hn j
  have h2 := hxnbig (ψ n)
  have h3 : (n : ℝ) ≤ (ψ n : ℝ) := Nat.cast_le.2 (hψ.id_le n)
  have h4 : Cb ≤ (n : ℝ) := (Nat.le_ceil Cb).trans (Nat.cast_le.2 hnC)
  simp only [Function.comp_apply] at h1
  linarith

/-! ## Local equicontinuity -/

/-- **The reads are locally equicontinuous** at points of `ℛ*` with times in `(w, b₀)`, from
`limitRowHeatChartJetWindow` at order `1` (as `limitRowHeatReadEquicont_of_grad`). -/
theorem lrwtk_equicont [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {w b₀ : ℝ} (hb₀ : b₀ ≤ 0) {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < w)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id)
    (u : ∀ m, ℝ → (Z (φ m)).M → ℝ)
    (hsm : ∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + w) ((Z (φ m)).T + b₀) ×ˢ univ))
    (hheat : ∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + w) ((Z (φ m)).T + b₀), ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + w) ((Z (φ m)).T + b₀)) s)
    (hC0 : ∀ S : Set R.flow.SpaceTime, IsCompact S →
      S ⊆ limitRowStar Z φ R C M w hI hIn hcompat → (∀ x ∈ S, (x.time : ℝ) ∈ Ioo w b₀) →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb)
    {y₀ : R.flow.SpaceTime} (hy₀ : y₀ ∈ limitRowStar Z φ R C M w hI hIn hcompat)
    (hy₀t : (y₀.time : ℝ) ∈ Ioo w b₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O ∈ 𝓝 y₀, ∀ᶠ m in atTop, ∀ y₁ ∈ O,
      |u m ((Z (φ m)).T + (y₁.time : ℝ)) (Dg.map m y₁) -
        u m ((Z (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀)| < δ := by
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hZ.2.1]
    exact Iic_mem_nhds ht
  have hy0 : (y₀.time : ℝ) < 0 := hy₀t.2.trans_le hb₀
  obtain ⟨c, q₀, hs, hint, hcp⟩ := MetricFlow.exists_regularChart_interior
    (Dg.star_subset_regular hy₀) (hkey _ hy0)
  -- the time window
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo)
    (y₀.time : ℝ) ⟨hint, hy₀t⟩
  have hIcc : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆
      interior c.times ∩ Ioo w b₀ := fun τ hτ => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2])
  have hab : (y₀.time : ℝ) - ε / 2 ≤ (y₀.time : ℝ) + ε / 2 := by linarith
  have hsub : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆ interior c.times :=
    fun τ hτ => (hIcc hτ).1
  have hwe : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆ Ioo w b₀ :=
    fun τ hτ => (hIcc hτ).2
  have hwin : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆ Ioo w 0 :=
    fun τ hτ => ⟨(hwe hτ).1, (hwe hτ).2.trans_le hb₀⟩
  -- the chart and the compact ball
  set ch := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hchdef
  have hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  set x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ := (ch q₀, (y₀.time : ℝ)) with hx₀
  have hx₀U : x₀ ∈ ch.target ×ˢ Ioo ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) :=
    ⟨ch.map_source (mem_chart_source _ q₀), by constructor <;> linarith⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (ch.open_target.prod isOpen_Ioo) x₀ hx₀U
  have hKU : Metric.closedBall x₀ (ρ / 2) ⊆
      ch.target ×ˢ Ioo ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρU
  obtain ⟨Cb, hCb₀⟩ := limitRowHeatChartJetWindow htol hZ hlt hS Dg u hsm hheat hC0 c hab hsub
    hwin hwe hch (isCompact_closedBall x₀ (ρ / 2)) hKU 1
  have hCb : ∀ᶠ m in atTop, ∀ x ∈ Metric.closedBall x₀ (ρ / 2),
      DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        u m ((Z (φ m)).T + x.2)
          (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x ∧
      ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        u m ((Z (φ m)).T + x.2)
          (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x‖ ≤ Cb :=
    hCb₀.mono fun m hm x hx => by
      refine ⟨(hm x hx).1.differentiableAt (by simp), ?_⟩
      have h1 := (hm x hx).2
      rwa [norm_iteratedFDeriv_one] at h1
  set r : ℝ := min (ρ / 2) (δ / (|Cb| + 1)) with hrdef
  have hr : 0 < r := lt_min (half_pos hρ) (div_pos hδ (by positivity))
  have hrK : Metric.ball x₀ r ⊆ Metric.closedBall x₀ (ρ / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  -- the neighbourhood
  set V : Set (c.Carrier × c.times) := (Prod.fst ⁻¹' ch.source) ∩
    (fun p : c.Carrier × c.times => (ch p.1, (p.2 : ℝ))) ⁻¹' Metric.ball x₀ r with hVdef
  have hVo : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (ch.open_source.preimage continuous_fst)
      Metric.isOpen_ball
    exact (ch.continuousOn.comp continuous_fst.continuousOn fun p hp => hp).prodMk
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have hp₀ : ((q₀, ⟨(y₀.time : ℝ), hs⟩) : c.Carrier × c.times) ∈ V :=
    ⟨mem_chart_source _ q₀, Metric.mem_ball_self hr⟩
  have hG : ∀ p ∈ V, stChartWindowPoint c hab hsub (ch.symm (ch p.1), (p.2 : ℝ)) =
      c.toSpaceTime p := by
    intro p hp
    have hτ : (p.2 : ℝ) ∈ Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) :=
      Ioo_subset_Icc_self (hKU (hrK hp.2)).2
    have htime : stChartWindowTime c hab hsub (p.2 : ℝ) = p.2 :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hτ)
    change c.toSpaceTime (ch.symm (ch p.1), stChartWindowTime c hab hsub (p.2 : ℝ)) =
      c.toSpaceTime p
    rw [ch.left_inv hp.1, htime]
  refine ⟨c.toSpaceTime '' V, c.isOpenEmbedding_toSpaceTime.isOpenMap V hVo |>.mem_nhds
    ⟨_, hp₀, hcp⟩, ?_⟩
  filter_upwards [hCb] with m hm y₁ hy₁
  obtain ⟨p, hpV, rfl⟩ := hy₁
  set f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := fun x =>
    u m ((Z (φ m)).T + x.2) (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))
    with hfdef
  have hxK : ((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈
      Metric.closedBall x₀ (ρ / 2) := hrK hpV.2
  have hx₀K : x₀ ∈ Metric.closedBall x₀ (ρ / 2) := Metric.mem_closedBall_self (by positivity)
  have hmvt := (convex_closedBall x₀ (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2) hx₀K hxK
  have e1 : f (ch p.1, (p.2 : ℝ)) =
      u m ((Z (φ m)).T + ((c.toSpaceTime p).time : ℝ)) (Dg.map m (c.toSpaceTime p)) := by
    simp only [hfdef, RegularChart.toSpaceTime_time]
    rw [hG p hpV]
  have e0 : f x₀ = u m ((Z (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀) := by
    have h0 := hG _ hp₀
    simp only [hfdef, hx₀]
    rw [h0, hcp]
  rw [← e1, ← e0, ← Real.norm_eq_abs]
  have hd : ‖((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) - x₀‖ < r := by
    rw [← dist_eq_norm]
    exact hpV.2
  have hr2 : r ≤ δ / (|Cb| + 1) := min_le_right _ _
  have hCr : |Cb| * r < δ := by
    have h1 : |Cb| * r ≤ |Cb| * (δ / (|Cb| + 1)) :=
      mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
    have h2 : |Cb| * (δ / (|Cb| + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg Cb]
    linarith
  calc ‖f (ch p.1, (p.2 : ℝ)) - f x₀‖
      ≤ Cb * ‖((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) - x₀‖ := hmvt
    _ ≤ |Cb| * ‖((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) - x₀‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |Cb| * r := mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
    _ < δ := hCr

end RicciFlow.Bamler.Structure
