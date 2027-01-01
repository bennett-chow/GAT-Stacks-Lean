/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTransferNash
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTdrrm

/-! # The shifted limit and its transfer, over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `subsec_setup_limit` (l.4471–4480) and
`Thm_more_general_F_limit` (l.666–671); Bamler II, arXiv:2003.07708v2, Definition 6.22 and the
change of basepoint theorem (Theorem 6.18).

`noncollapsedRFLimitShiftTransfer_of_child` proves `NoncollapsedRFLimitShiftTransferStatement`
(`NoncollapsedRFLimitShiftTdrrm.lean`) over one child.

* `NoncollapsedRFLimitShiftLimitStatement` (**the shifted limit pair and correspondence**): for
  poles `(x_m, T) → x₁` within `𝔉` and the shifted pole rows `shiftRows` along `κ (· + N)`, there
  are a limit pair over `(-(T_∞ - |T|), 0)`, a correspondence, convergence on compacts, and a
  point map `ι` transferring every family converging along `κ (ψ · + N)` to a point before `T`
  to a family of the shifted rows, with the same points of `M` and times shifted by `-T`.

Proved here, with no further children:

* the poles: `exists_pointConvergesWithin_of_full_times` at a point of `𝒳_T`, at time exactly
  `T` eventually;
* the rows of `L'`: `SmoothSeq.shiftRows` (`NoncollapsedRFLimitShiftTransferRows.lean`), with
  lifespans `T_{κ (k + N)} - |T| → T_∞ - |T|`;
* noncollapsing of `L'` at `τ' = T - a'` (`a'` a limit time before `T`): the Nash entropy of a
  shifted row is the pointed Nash entropy of the pole (`shiftRows_rowNash`), bounded below by
  `eventually_interior_nashFloor`, after enlarging `N`;
* the radius identity: the `L'`-row radius at the shifted point is `openTruncRadius`
  (`shiftRows_radius`, from `rescaledMetricFamily g 1 = g (T + ·)` and the shift of the
  window).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The pole rows** along `κ (· + N)`: the row `κ (k + N)`, shifted by `-T`, with the pole
`y k` at time `T`. -/
def shiftPoleRow (κ : ℕ → ℕ) (N : ℕ) (T : ℝ)
    (hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))))
    (y : ∀ k, L.toSmoothSeq.M (κ (k + N))) : ℕ → L.toSmoothSeq.ShiftRow :=
  fun k => ⟨κ (k + N), T, hT k, y k⟩

end NoncollapsedRFLimit

/-! ## The child -/

/-- **Child: the shifted limit pair, its correspondence, and the transfer.** Let `κ` be strict,
and let `X₀` be points converging within `𝔉` to `x₁ = X₀ none` at the limit time `T`, with
`(X₀ m).time = T` for `m ≥ N`. Let `S'` be the shifted pole rows `(M_{κ (k + N)},
g_{κ (k + N), T + ·})` over `(-(T_{κ (k + N)} - |T|), 0)` with the backward kernels of the poles
`(x_{κ (k + N)}, T)`. Then there are a fully defined, future continuous, `H_n`-concentrated limit
pair `Q` over `(-(T_∞ - |T|), 0)`, a correspondence `𝔉'` with `J'` in which the pairs of `S'`
converge to `Q` on compact time-intervals, and `ι : 𝒳 → Q` such that every family converging
within `𝔉 ∘ κ (ψ · + N)` to a point before `T` has a family converging within `𝔉' ∘ ψ` to `ι` of
its limit, eventually at the same points of `M` and at the times shifted by `-T`.

*Source.* Bamler III, `subsec_setup_limit` (l.4471–4480), `Thm_more_general_F_limit`
(l.666–671); Bamler II, Definition 6.22 (the pair of the past of a point) and Theorem 6.18 (the
change of basepoint).

*Why true.* `Q` is the pointed past pair of `x₁` restricted to `t < T` and shifted by `-T`
(`MetricFlow.pointedPastPair`, `MetricFlowPair.parabolicRescale` at scale `1`): fully defined
because `𝒳` is defined on `(-T_∞, 0)`, future continuous and `H_n`-concentrated with `𝒳`, of
full support because the kernels of `𝒳` have full support (`MetricFlowPair.kernel_support_eq_univ`).
`𝔉'` is `𝔉 ∘ κ (· + N)` restricted to `t < T`, shifted (`Correspondence.parabolicRescale` at
scale `1`) and transported (`Correspondence.transportFlowIsometry`) along the identities of `M`
between the support slices of the original row pairs and of the shifted pole kernels (both are
all of `M`: compact connected Ricci flows have positive heat kernels). The pole kernels converge
because `(x_{κ (k + N)}, T) → x₁` within `𝔉` (Theorem 6.18 on compacts,
`ConvergesWithinOnCompacts.tendsto_fDistanceWithin_truncate`); the shift and the transport keep
kernels, embeddings and `W₁` distances. `ι` is the shift on `{t < T}` (junk elsewhere). A family
converging to a point before `T` has row times eventually below `T`; there the shifted points are
points of `S'` with the same backward kernels (the kernels of the support flows agree with the
row kernels), so they converge within `𝔉' ∘ ψ` (`pointConvergesWithin_transportFlowIsometry_iff`;
point convergence only depends on the tail). The finitely many other row points are arbitrary. -/
def NoncollapsedRFLimitShiftLimitStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (κ : ℕ → ℕ), StrictMono κ → ∀ (T : ℝ) (N : ℕ)
    (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime),
    L.C.PointConvergesWithin (fun o => (X₀ o).time) (fun o => (X₀ o).point) ∅ →
    ((X₀ none).time : ℝ) = T → (∀ m, N ≤ m → ((X₀ (some m)).time : ℝ) = T) →
    ∀ hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))),
    ∃ Q : MetricFlowPair.{0} (limitTimes (Tinf - ENNReal.ofReal (-T))),
      Q.IsFullyDefinedOn (limitTimes (Tinf - ENNReal.ofReal (-T))) ∧
      Q.flow.IsFutureContinuous ∧ Q.flow.IsHConcentrated (bamlerHn n) ∧
    ∃ (C' : Correspondence.{0, 0} (fun o => (pairFamily (L.toSmoothSeq.shiftRows
          (L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val))
          (Tinf - ENNReal.ofReal (-T)) Q o).flow) (limitTimes (Tinf - ENNReal.ofReal (-T))))
      (J' : Set ℝ),
      ConvergesWithinOnCompacts (pairFamily (L.toSmoothSeq.shiftRows
          (L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val))
          (Tinf - ENNReal.ofReal (-T)) Q) C' J' ∧
    ∃ ι : L.flow.SpaceTime → Q.flow.SpaceTime,
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ X : ∀ o : Option ℕ,
          (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (ψ k + N))).flow.SpaceTime,
        ((X none).time : ℝ) < T →
        (L.C.reindex (Option.map fun k => κ (ψ k + N))).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) ∅ →
        ∃ X' : ∀ o : Option ℕ, (pairFamily (L.toSmoothSeq.shiftRows
            (L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val))
            (Tinf - ENNReal.ofReal (-T)) Q (o.map ψ)).flow.SpaceTime,
          (C'.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X' o).time)
            (fun o => (X' o).point) ∅ ∧
          X' none = ι (X none) ∧
          ∀ᶠ k in atTop, ((X' (some k)).time : ℝ) = ((X (some k)).time : ℝ) - T ∧
            ((X' (some k)).point.val : L.toSmoothSeq.M (κ (ψ k + N))) =
              (X (some k)).point.val

/-! ## The shifted limit over the child -/

/-- **`NoncollapsedRFLimitShiftTransferStatement` over the shifted-limit child.** -/
theorem noncollapsedRFLimitShiftTransfer_of_child (hlim : NoncollapsedRFLimitShiftLimitStatement) :
    NoncollapsedRFLimitShiftTransferStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ T hT
  have hS := L.toSetting (empty_subset L.J)
  have hTL : T ∈ limitTimes Tinf := L.limit.subset hT
  have hne : Nonempty (L.flow.Slice ⟨T, hT⟩) :=
    nonempty_of_isProbabilityMeasure
      ((L.limit.conjugate.probability ⟨T, hT⟩ : ProbabilityMeasure _) : Measure _)
  -- The poles: points `(x_m, T) → x₁` within `𝔉`, at time exactly `T` eventually.
  obtain ⟨X₀, hX₀, hconv, htime⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated
    (⟨⟨T, hT⟩, Classical.arbitrary _⟩ : L.flow.SpaceTime)
  have hX₀T : ((X₀ none).time : ℝ) = T := by rw [hX₀]
  -- The anchor `a' < T`, the scale `τ' = T - a'` and the Nash floor of the poles.
  obtain ⟨a', ha', ha'T⟩ := limitTimes_leftOpen Tinf T hTL
  have hτ : 0 < T - a' := sub_pos.2 ha'T
  have hb : ((X₀ none).time : ℝ) - (T - a') ∈ L.limit.times := by
    rw [hX₀T, sub_sub_cancel]
    exact L.fullyDefined ha'
  obtain ⟨Y, hY⟩ := L.eventually_interior_nashFloor X₀ hconv hτ hb
  have hev_a : ∀ᶠ m in atTop, a' ∈ limitTimes (L.toSmoothSeq.T m) := by
    filter_upwards [L.T_tendsto.eventually (lt_mem_nhds ha'.2)] with m hm
    exact ⟨ha'.1, hm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htime.and (hY.and hev_a))
  have hNt : ∀ m, N ≤ m → ((X₀ (some m)).time : ℝ) = T := fun m hm => (hN m hm).1
  have hκN : ∀ k, N ≤ κ (k + N) := fun k => (Nat.le_add_left N k).trans (hκ.id_le _)
  have hTk : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))) := fun k => by
    rw [← hNt _ (hκN k)]
    exact (X₀ (some (κ (k + N)))).time.2
  -- The shifted limit pair and correspondence.
  obtain ⟨Q, hQfd, hQfc, hQH, C', J', hC', ι, htr⟩ := hlim L κ hκ T N X₀ hconv hX₀T hNt hTk
  let r := L.shiftPoleRow κ N T hTk fun k => (X₀ (some (κ (k + N)))).point.val
  have hTinf' : 0 < Tinf - ENNReal.ofReal (-T) := tsub_pos_iff_lt.2 hTL.2
  have hTt : Tendsto (L.toSmoothSeq.shiftRows r).T atTop (𝓝 (Tinf - ENNReal.ofReal (-T))) := by
    have h1 : Tendsto (fun k => L.toSmoothSeq.T (κ (k + N))) atTop (𝓝 Tinf) :=
      L.T_tendsto.comp (hκ.tendsto_atTop.comp (tendsto_add_atTop_nat N))
    exact ENNReal.Tendsto.sub h1 tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)
  have hτlt : ∀ k, ENNReal.ofReal (T - a') < (L.toSmoothSeq.shiftRows r).T k := by
    intro k
    change ENNReal.ofReal (T - a') < L.toSmoothSeq.T (κ (k + N)) - ENNReal.ofReal (-T)
    rw [lt_tsub_iff_right, ← ENNReal.ofReal_add hτ.le (by linarith [hTL.1])]
    have ha := (hN _ (hκN k)).2.2
    convert ha.2 using 2
    ring
  have hnash : ∀ k, -Y ≤ (L.toSmoothSeq.shiftRows r).rowNash k (T - a') := by
    intro k
    rw [SmoothSeq.shiftRows_rowNash _ r k _ hτ (hτlt k)]
    have h := (hN _ (hκN k)).2.1
    rw [hNt _ (hκN k)] at h
    exact h
  let L' : NoncollapsedRFLimit n Y (T - a') (Tinf - ENNReal.ofReal (-T)) :=
    { toSmoothSeq := L.toSmoothSeq.shiftRows r
      Tinf_pos := hTinf'
      T_tendsto := hTt
      limit := Q
      fullyDefined := hQfd
      futureContinuous := hQfc
      hConcentrated := hQH
      C := C'
      J := J'
      converges := hC'
      τ₀_pos := hτ
      τ₀_lt := hτlt
      noncollapsed := hnash }
  refine ⟨Y, T - a', Tinf - ENNReal.ofReal (-T), L', N, ι, ?_⟩
  intro ψ hψ X hXT hXc
  obtain ⟨X', hX'c, hX'0, hX'ev⟩ := htr ψ hψ X hXT hXc
  refine ⟨X', hX'c, hX'0, ?_⟩
  filter_upwards [hX'ev] with k hk
  obtain ⟨ht, hp⟩ := hk
  -- The radius identity.
  have e1 : curvatureRadius (L'.rowSolution (ψ k)) (X' (some k)).point.val
      ((X' (some k)).time : ℝ) = curvatureRadius (L'.rowSolution (ψ k)) (X (some k)).point.val
        (((X (some k)).time : ℝ) - T) := by
    rw [ht]
    exact congrArg (fun x => curvatureRadius (L'.rowSolution (ψ k)) x _) hp
  exact e1.trans (L.toSmoothSeq.shiftRows_radius r (ψ k) (X (some k)).point.val
    (X (some k)).time)

end RicciFlow.Bamler.Structure
