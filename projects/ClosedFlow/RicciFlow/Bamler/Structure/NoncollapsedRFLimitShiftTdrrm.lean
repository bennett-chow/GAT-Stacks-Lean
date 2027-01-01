/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleDataProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmProved

/-! # `Lem_tdrrm` for truncated rows, by reuse through a shifted limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (a) (l.4741–4748) in the
setting of `subsec_setup_limit` (l.4471–4480), at a limit time `T` in place of `0`.

`noncollapsedRFLimitTruncTdrrm_of_children` proves `NoncollapsedRFLimitTruncTdrrmStatement`
from the proved `noncollapsedRFLimitTdrrm`, applied to a shifted limit, over two children.

* `NoncollapsedRFLimitShiftTransferStatement` (**the shifted limit**): for `L`, strict `κ` and a
  limit time `T`, there are a `NoncollapsedRFLimit` `L'` (rows `κ (k + N)` on
  `(-T_{κ (k + N)}, T)` shifted by `-T`, the pole kernels; limit the past of a pole `x₁` at `T`
  on `t < T`, shifted by `-T`; correspondence `𝔉` cut at `T` and shifted) and a point map
  `ι : 𝒳 → 𝒳'` transferring convergent families before `T`, with the row radii of `L'` equal to
  the row radii on the OPEN window `(-T_i, T)`.
* `NoncollapsedRFLimitOpenTruncRadiusStatement` (**the endpoint `T` does not matter**): for
  `t < T` with `T` interior to the row lifespan, the radius on `(-T_i, T)` equals the radius on
  `(-T_i, T]` (`truncRadius`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The radius of the `m`-th row on the open window `(-T_m, 0) ∩ (-∞, T)`.** After the shift
by `-T` this is the two-sided radius of a row of the shifted limit on `(-T'_m, 0)`. -/
def openTruncRadius (m : ℕ) (T : ℝ) (x : L.toSmoothSeq.M m) (t : ℝ) : ℝ≥0∞ :=
  parabolicBoundRadius (fun s => riemannianEDistOf ((L.rowSolution m).base.metric s))
    (fun s y => Real.sqrt (normSq0S ((L.rowSolution m).base.metric s) y 4
      ((L.rowSolution m).base.rm04 s y)))
    (limitTimes (L.toSmoothSeq.T m) ∩ Iio T) x t

end NoncollapsedRFLimit

/-! ## The children -/

/-- **Child: the shifted limit and its transfer.** For every `L`, strict `κ` and limit time `T`
there are `Y'`, `τ'`, `T'_∞`, a noncollapsed limit `L'`, a shift `N` and a point map `ι` such
that every family converging within `𝔉 ∘ (κ (ψ · + N))` to a point before `T` has a family
converging within `𝔉' ∘ ψ` to `ι` of its limit, with the `L'`-row radii eventually equal to the
open-window radii of the original rows.

*Source.* Bamler III, `subsec_setup_limit` (l.4471–4480), `Thm_more_general_F_limit`
(l.666–671); Bamler II, Def 6.22 (the pair of the past of a point) and the change of basepoints.

*Why true.* Pick a pole `x₁ ∈ 𝒳_T` and row points `(x_i, T) → x₁` within `𝔉`
(`exists_pointConvergesWithin_of_full_times`, eventually at time exactly `T`), and `N` with
`T ∈ (-T_{κ (k + N)}, 0)` and the poles at time `T` for all `k`. Row `k` of `L'` is
`(M_{κ (k+N)}, g_{κ (k+N), T + s})` on `(-(T_{κ (k+N)} + T), 0)` with the kernel flow of
`(x_{κ (k+N)}, T)` (positive, so full support; `Var → 0` by `H_n`-concentration as in
`SmoothSeq.RowChoice.variance_le`). The limit is the past pair of `x₁` restricted to `t < T` and
shifted (`MetricFlowPair.pointedPast`, `shiftRescale` at scale `1`), of full support
(`MetricFlowPair.kernel_support_eq_univ`). `𝔉'` is `𝔉` cut at `T`, shifted
(`Correspondence.parabolicRescale` at scale `1`) and transported along the slice identities
(`Correspondence.transportFlowIsometry`); the pole kernels converge on compact intervals by the
change of basepoints. Noncollapsing at `τ' < T'_∞` is `eventually_interior_nashFloor` with
`box27DiagonalRowNash`, after enlarging `N`. `ι` is the shift on `{t < T}`; points converging
within `𝔉` converge within `𝔉'` after the shift, because the kernels, embeddings and distances
are the same (`pointConvergesWithin_transportFlowIsometry_iff`). The row radius of `L'` at
`(x, t - T)` is the two-sided radius of `g_{κ (k+N), T + ·}` on `(-T', 0)`, i.e. the radius of
the original row on `(-T_{κ (k+N)}, T)` at `(x, t)`. -/
def NoncollapsedRFLimitShiftTransferStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (κ : ℕ → ℕ), StrictMono κ → ∀ T : ℝ, T ∈ L.limit.times →
    ∃ (Y' τ' : ℝ) (Tinf' : ℝ≥0∞) (L' : NoncollapsedRFLimit n Y' τ' Tinf') (N : ℕ)
      (ι : L.flow.SpaceTime → L'.flow.SpaceTime),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ X : ∀ o : Option ℕ,
          (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (ψ k + N))).flow.SpaceTime,
        ((X none).time : ℝ) < T →
        (L.C.reindex (Option.map fun k => κ (ψ k + N))).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) ∅ →
        ∃ X' : ∀ o : Option ℕ, (pairFamily L'.toSmoothSeq Tinf' L'.limit (o.map ψ)).flow.SpaceTime,
          (L'.C.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X' o).time)
            (fun o => (X' o).point) ∅ ∧
          X' none = ι (X none) ∧
          ∀ᶠ k in atTop, L'.rowRadius (ψ k) (X' (some k)) =
            L.openTruncRadius (κ (ψ k + N)) T (X (some k)).point.val (X (some k)).time

/-- **Child: the endpoint `T` does not change the radius.** If `T` lies in the row lifespan
`(-T_m, 0)` and `t < T`, the radius on `(-T_m, T)` equals the radius on `(-T_m, T]`.

*Why true.* The open-window radius is the larger one. Conversely let `r` be admissible on the
open window. Only `s = T` is new, and only when `T - t ≤ r²`. Then `[t - r², T) ∩ (-T_m, T)`
contains `(T - ε, T)` for small `ε`, where `|Rm|(s, y) ≤ r⁻²` for every `y` with
`d_t(x, y) < r`. The ball is taken at the fixed time `t`, and `s ↦ |Rm|_{g_s}(y)` is continuous
at the interior time `T` (`IsRicciFlowOn.metric_local_extension`, `continuousOn_normSq0S_family`),
so `|Rm|(T, y) ≤ r⁻²`. -/
def NoncollapsedRFLimitOpenTruncRadiusStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (m : ℕ) (T : ℝ), T ∈ limitTimes (L.toSmoothSeq.T m) →
    ∀ (x : L.toSmoothSeq.M m) (t : ℝ), t < T →
      L.openTruncRadius m T x t = L.truncRadius m T x t

/-! ## `Lem_tdrrm` for the truncated rows over the children -/

/-- **`Lem_tdrrm` (a) for the rows truncated at `T`, over the two children.** Apply the proved
`noncollapsedRFLimitTdrrm` to the shifted limit `L'`: it gives `ψ` and `r̃'`. Set
`φ = ψ + N` and `R₀ = r̃' ∘ ι`. A family converging within `𝔉 ∘ (κ ∘ φ)` to a point before `T`
transfers to `L'`; there the radii converge to `r̃' (ι z)`, and they are eventually the
open-window radii, which are the truncated radii once the row times are below `T`. -/
theorem noncollapsedRFLimitTruncTdrrm_of_children
    (hshift : NoncollapsedRFLimitShiftTransferStatement)
    (hend : NoncollapsedRFLimitOpenTruncRadiusStatement) :
    NoncollapsedRFLimitTruncTdrrmStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ T hT
  obtain ⟨Y', τ', Tinf', L', N, ι, htr⟩ := hshift L κ hκ T hT
  obtain ⟨ψ, hψ, rad, hrad, -⟩ :=
    noncollapsedRFLimitTdrrm L' (L'.toSetting (empty_subset L'.J)) L'.pairs_nontrivial
  refine ⟨fun k => ψ k + N, fun _ _ h => Nat.add_lt_add_right (hψ h) N, fun z => rad (ι z), ?_⟩
  intro X hXT hconv
  obtain ⟨X', hX'c, hX'0, hX'r⟩ := htr ψ hψ X hXT hconv
  have hlim := hrad X' hX'c
  rw [hX'0] at hlim
  refine hlim.congr' ?_
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [hX'r, htime.eventually (gt_mem_nhds hXT)] with k hk hkT
  rw [hk]
  refine hend L _ T ?_ _ _ hkT
  have hmem : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (κ (ψ k + N))) :=
    (X (some k)).time.2
  exact ⟨(L.limit.subset hT).1,
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hmem.2⟩

end RicciFlow.Bamler.Structure
