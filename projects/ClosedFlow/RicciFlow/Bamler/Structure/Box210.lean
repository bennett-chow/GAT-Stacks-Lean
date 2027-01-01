/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimit
import RicciFlow.Bamler.Structure.NashEntropyConvergence
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001

/-! # Bamler III, Theorem 2.10 in the setting of Subsection 2.3, closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem `Thm_NN_pass_to_limit`
(l.616–620), extended to the setting of Subsection 2.3 by `Thm_more_general_F_limit`
(l.666–671), with the proof mechanism of `Thm_NN_in_limit` (a) (l.5245–5258).

The box `BamStructBoxes.bamStruct_thm_2_10_Statement` is closed by
`bamStruct_thm_2_10_of_children` over four statement-only children:

* `Box210SettingStatement` (**adapter**): the family `pairFamily L.toSmoothSeq Tinf L.limit`
  with the correspondence `L.C` satisfies the standing assumptions `Setting` of Bamler II,
  Section 9.4, with `W = ∅` and `H = H_n`.
* `Box210RowNashStatement` (**rows**): on the support pair of `μ_i`, the intrinsic
  `limitPointedNash` is the smooth `pointedNashEntropy` of `(g_i, K_i)`.
* `Box210IntrinsicConvergenceStatement` (**Theorem 15.45 (a)** in the Subsection 2.3 setting):
  intrinsic convergence under the null condition `ν_{x'_∞; t'_∞ - τ}(𝒮*) = 0`.
* `Box210NullEveryStatement` (**the null condition at every earlier time**, l.608 with
  `Thm_SS_dimension_bound_limit`, l.4988, and `R* = R`): `ν_{x;s}(𝒮*_s) = 0` for every
  `x ∈ 𝒳_t` and every limit time `s < t`.

The glue is proved: the limit times are nontrivial, the base time `t'_∞ - τ` is a limit time,
`L.nash` is `limitPointedNash` of `P ∞`, and eventually `t'_i - τ` is a row time with room below
(`eventually_sub_sq_mem_times`). No subsequence is taken.

Lane B's `NashTransferEntropyConvergenceStatement` is not used: it requires rows that are
`NashSupportRow`s (support pairs of conjugate heat kernels based at a pole at a greatest time of
a Ricci flow on `D ⊇ I_i`), and the rows of Subsection 2.3 are support pairs of general
conjugate heat flows `μ_i` over the open `(-T_i, 0)` with `Var(μ_{i,t}) → 0`, for instance
normalised volume on a round sphere shrinking to a point at `t = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Adapter child: the Subsection 2.3 family is in the standing assumptions** of Bamler II,
Section 9.4, with no time-wise set and `H = H_n`.

*Why true.* The time domains `(-T_i, 0)`, `(-T_∞, 0)` are left-open intervals with no greatest
element (so `terminal` is vacuous) and the pairs are fully defined on them; the rows are
metric flows of smooth closed Ricci flows, hence almost always intrinsic and `H_n`-concentrated
(Bamler I); the limit is `H_n`-concentrated by `L.hConcentrated`; `L.C` is over `(-T_∞, 0)`;
convergence on compacts time-wise on `L.J` implies it with `J = ∅`. -/
def Box210SettingStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n)

/-- **Row child: the intrinsic entropy of a Subsection 2.3 row is the smooth one** (Bamler III,
Subsection 15.1, l.4531–4539, with the smooth definition of `subsec_NN_WW`, l.1838–1847). For a
point `z` of the `i`-th row pair and `τ > 0` such that `𝔱(z) - τ` is a row time with a row time
below it, `limitPointedNash` of the row pair is `𝒩_{z, 𝔱(z)}(τ)` of `(g_i, K_i)`.

*Why true.* For `s = 𝔱(z) - τ < 𝔱(z)`, `μ_{i,s} = ∫ K_i(·, 𝔱(z); ·, s) dμ_{i,𝔱(z)}` has full
support since `K_i > 0`, so the slice of the support pair at `s` is all of `M_i`; with times
above and below `s` every point of it is regular, and by uniqueness of continuous densities
`K(z; ·) = K_i(z, 𝔱(z); ·, s)`. The integral is the smooth one, as in the proved model test
`limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn` (Lane B's analogue for pole rows is
`NashSupportRowLimitPointedNashStatement`). -/
def Box210RowNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (z : (pairFamily L.toSmoothSeq Tinf L.limit (some i)).flow.SpaceTime) (τ : ℝ),
    0 < τ → (z.time : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some i)).times →
    (∃ s ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some i)).times, s < (z.time : ℝ) - τ) →
    limitPointedNash (pairFamily L.toSmoothSeq Tinf L.limit (some i)).flow n z τ =
      pointedNashEntropy (L.g i) (L.K i) ((z.time : ℝ) - τ) z.time z.point.val

/-- **Limit child: intrinsic convergence of the pointed Nash entropies** (Bamler III
`Thm_NN_in_limit` (a), l.5251, proof l.5276–5302, in the Subsection 2.3 setting by
`Thm_more_general_F_limit`, l.666–671, along the whole sequence by `Cor_RRstar_RR`). If
`x'_i → x'_∞` within `L.C`, `τ > 0`, `t'_∞ - τ` is a limit time and
`ν_{x'_∞; t'_∞ - τ}(𝒮*) = 0`, then `𝒩_{x'_i}(τ) → 𝒩_{x'_∞}(τ)` for the intrinsic entropies of
the row pairs.

*Why true.* The source proof: the noncollapsing (2.13) and the convergence give a uniform
lower bound for `𝒩_{x'_i}(τ)`, hence `f ≥ -C` and `∫ e^{-f/2} ≤ C`; these pass to `f_{x'_∞}` on
`R*` (Bamler II, Theorem 9.21), and `ν(𝒮*) = 0` with Cauchy–Schwarz controls the rest. -/
def Box210IntrinsicConvergenceStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o)),
    L.C.PointConvergesWithin t' x' ∅ →
    ∀ (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times),
      L.flow.kernel ⟨_, hbase⟩ (t' none) (sub_le_self _ hτ.le) (x' none)
          {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      Tendsto (fun i : ℕ => limitPointedNash (pairFamily L.toSmoothSeq Tinf L.limit (some i)).flow
          n ⟨t' (some i), x' (some i)⟩ τ) atTop (𝓝 (L.nash (t' none) (x' none) τ))

/-- **Null child: `ν_{x;s}(𝒮*_s) = 0` at every earlier limit time** (Bamler III, l.608: "for any
`x ∈ 𝒳_t` and `-T_∞ < s < t` … `ν_{x;s}(𝒮_s) = 0`", in the Subsection 2.3 setting by
`Thm_more_general_F_limit`; `Thm_SS_dimension_bound_limit`, l.4988, gives it for `𝒮*` when the
singular set has codimension `≥ 4`, and `R* = R` at every limit time since `(-T_∞, 0)` has no
greatest element). No regularity of `x` is required; `s < t` is required (at `s = t`,
`ν_{x;t} = δ_x` charges a singular `x`).

*Why true.* The rows are noncollapsed, so `𝒮*` has parabolic Minkowski codimension `≥ 4`
(Bamler III, Theorem 2.4 / 15.28) and the heat kernel bounds of Bamler II make `ν_{x;s}`
absolutely continuous enough to give it measure zero. -/
def Box210NullEveryStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
    (hst : s < (t : ℝ)),
    L.flow.kernel ⟨s, hs⟩ t hst.le x
      {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- The times of every pair of the family are nontrivial. -/
theorem NoncollapsedRFLimit.pairFamily_nontrivial (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial
  | none => L.nontrivial
  | some i => limitTimes_nontrivial (L.toSmoothSeq.T_pos i)

/-- The base time `t - τ` is a limit time when `ofReal (τ - t) < T_∞`. -/
theorem NoncollapsedRFLimit.sub_mem_times (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    {t : ℝ} (ht : t ∈ L.limit.times) {τ : ℝ} (hτ : 0 < τ)
    (hτT : ENNReal.ofReal (τ - t) < Tinf) : t - τ ∈ L.limit.times := by
  rw [L.times_eq] at ht ⊢
  refine ⟨by linarith [ht.1], ?_⟩
  rwa [neg_sub]

/-- **Bamler III, Theorem 2.10 in the Subsection 2.3 setting, closed over its children.** -/
theorem bamStruct_thm_2_10_of_children (hset : Box210SettingStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) : BamStructBoxes.bamStruct_thm_2_10_Statement := by
  intro n _ Y₀ τ₀ Tinf L t' x' hconv τ hτ hτT
  have hS := hset L
  have hIn := L.pairFamily_nontrivial
  have hbase := L.sub_mem_times (t' none).2 hτ hτT
  refine (hlim L hS hIn t' x' hconv τ hτ hbase
    (hnull L hS hIn (t' none) (x' none) _ hbase (sub_lt_self _ hτ))).congr' ?_
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [eventually_sub_sq_mem_times hS (fun o => ⟨t' o, x' o⟩) hbase hTt hτ.le]
    with k hk
  exact hrow L k ⟨t' (some k), x' (some k)⟩ τ hτ hk.1 hk.2

end RicciFlow.Bamler.Structure
