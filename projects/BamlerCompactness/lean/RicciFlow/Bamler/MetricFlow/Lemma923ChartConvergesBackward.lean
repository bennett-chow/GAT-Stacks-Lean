/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConvergesTools
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactness
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel

/-!
# Theorem 9.21(c) for the chart `φ_∞` of Lemma 9.23: converging preimages give convergence

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), the paragraph
"Next, we verify Assertion (c)", second half (l.5995–6011): if `ψ_i^{-1}(x̃_i) → x̃_∞ ∈ U`, then
`x̃_i → x̃_∞` within `𝔉`, where `ψ_i = φ_i ∘ φ_∞^{-1}` (Theorem 9.21(c),
`Thm_smooth_convergence_c`, direction ⇐). This file is checkpoint CP-c3 of lane L7-c.

The data are those of `Lemma923ChartConvergesForward`: a realization `D`, its limit maps
`Φ : LimitMap D` on `Q` (Claim 9.23.3) and their extension `X : KernelExtension Φ Cs`
(Claim 9.23.5(a)); `φ_∞(p, w)` is `X.toSpaceTime (p, w)` and the stage charts are
`ψ_k(a, s) = (D.chart (Φ.d (κ k))).toSpaceTime (D.toCarrier (Φ.d (κ k)) a, s)`. The statements
hold along `m = D.idx ∘ Φ.d ∘ κ` for every strictly increasing `κ`: the time-wise convergence at
the times of `Q` holds along every further subsequence of `D.idx` (`Realization.timewise`), and no
subsequence is extracted.

## Proof

For a compact `[a, b]` before `w`, a time `T ∈ Q ∩ (max b lo, w)` is chosen. The kernels of `x_k`
at `T` converge in `W₁` to that of `φ_∞(p, w)` (`kernelRowsTendsto_of_tendsto`), through a time
`t₂ ∈ Q ∩ (T, w)` close to `w`:
* the monotonicity of kernel distances (`MetricFlow.wassersteinOnePrimal_kernel_le_dirac`);
* Proposition 9.16(a) at the stage chart points
  (`Realization.exists_wassersteinOnePrimal_dirac_kernel_le`);
* Theorem 6.13(b) and Claim 9.23.1 along a tail at whose flows `t₂` is embedded
  (`Realization.eventually_wassersteinOnePrimal_kernel_le`), fed by Claim 9.23.3 at moving points
  (`LimitMap.tendsto_point_of_tendsto`);
* Claim 9.23.5(a) (`KernelExtension.kernel_le`).

Theorem 6.13 at `T` (time-wise set `J ∪ {T}` from `Realization.timewise`;
`MetricFlowPair.conjugateFlowConvergesWithinOnCompacts_terminalRows`) and the window step of
Theorem 6.20 (`MetricFlowPair.conjugateFlowConvergesWithin_kernelFlows`) give the convergence of
the kernel flows on `[a, b]`, uniformly over `J ∩ [a, b]`; the limit kernel has finite variance by
`H`-concentration.

## Findings on the printed proof (not grounds for C)

* l.6006: `ν^i_{x̃_∞; t₂}` should read `ν^∞_{x̃_∞; t₂}`, and `δ_{x^*_i}` should read `δ_{x̃^*_i}`.
* l.6006–6007: the bound of the limit term by Proposition 9.16(a) in `X^∞` is Claim 9.23.5(a)
  here.
* l.6011, "This implies ... within `𝔉` on compact time-intervals by Theorem 6.13": the step is
  Theorem 6.13(a) in its strong form at each `t₁ ∈ Q` (time-wise along the subsequence since
  `t₁ ∉ E_∞`), with the density of `Q` and finite first moments from `H`-concentration; it is the
  window step of Theorem 6.20, uniform over `J`.
* l.5996–5998: the points `x̃*_i = x̃_i(t₂)` exist since `t₂ ∈ Q` lies in the stage chart times, and
  their strict convergence at `t₂` uses Claim 9.23.3 at the moving chart preimages.

## Domain

The statements hold at every `p ∈ M' = D.space` and every time `w` of the window `(lo, hi)`;
compact intervals reaching below `lo` are covered by Theorem 6.13 on the whole closed past of `T`.

## Main results

* `KernelExtension.kernelRowsTendsto_of_tendsto`: the kernel rows at a time `T ∈ Q` before `w`
  converge in `W₁`.
* `KernelExtension.pointConvergesWithin_of_tendsto`: **Theorem 9.21(c), ⇐**, for `φ_∞`.

## Labels

`KernelExtension.pointConvergesWithin_of_tendsto` (Theorem 9.21(c) for `φ_∞`, ⇐) is **C** on
statement-level grounds only: the corrected domain (the open window `(lo, hi)` and
`M' = D.space`), the subsequential atlas form (along `D.idx ∘ Φ.d ∘ κ`), and its dependence on `Φ`,
which exists on `MassPos` (`Realization.exists_limitMap`). The findings above are not grounds for
C. `KernelExtension.kernelRowsTendsto_of_tendsto` is **P**. No `HeatField`, `ConjugateField`,
`IsSmooth`, `MassPos` or `Setting` hypothesis is used.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

namespace KernelExtension

/-- **The kernel rows converge at a time of `Q`** (the estimate of l.6000–6010): if eventually
`x_k = ψ_k(q_k)` with `q_k → (p, w)`, then at every `T ∈ Q` before `w` the embedded kernels
`ν^{m k}_{x_k; T}` converge in `W₁` to the embedded `ν^∞_{φ_∞(p,w); T}`, in the form
`MetricFlowPair.KernelRowsTendsto` of Theorem 6.20 for the family reindexed along
`m = D.idx ∘ Φ.d ∘ κ`. Given `ε`, a time `t₂ ∈ Q ∩ (T, w)` close to `w` splits the distance into
a stage term (`≤ Ca √(t(x_k) - t₂)`, Proposition 9.16(a) at the chart point of `q_k`), a term
that is eventually small (Theorem 6.13(b) and Claim 9.23.1 along a tail, Claim 9.23.3 at moving
points) and a limit term (`≤ Cs √(w - t₂)`, Claim 9.23.5(a)). -/
theorem kernelRowsTendsto_of_tendsto (X : KernelExtension Φ Cs) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (p : D.space) (w : Ioo D.lo D.hi) (x : ∀ k, (P (some (D.idx (Φ.d (κ k))))).flow.SpaceTime)
    (q : ℕ → D.space × ℝ)
    (hq : ∀ᶠ k in atTop, ∃ h : (q k).2 ∈ (D.chart (Φ.d (κ k))).times, (q k).2 ∈ Ioo D.lo D.hi ∧
        (D.chart (Φ.d (κ k))).toSpaceTime (D.toCarrier (Φ.d (κ k)) (q k).1, ⟨(q k).2, h⟩) = x k)
    (hlim : Tendsto q atTop (𝓝 (p, (w : ℝ)))) {T : ℝ} (hTQ : T ∈ Φ.Q) (hTw : T < w) :
    MetricFlowPair.KernelRowsTendsto (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
      (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))) (fun k => (x k).time) (fun k => (x k).point)
      (T := T) (Φ.good T hTQ).2.2.1 id
      ((P none).flow.kernelProbability ⟨T, D.times_none (Φ.good T hTQ).1⟩
        (X.toSpaceTime (p, w)).time hTw.le (X.toSpaceTime (p, w)).point) := by
  classical
  have hν : StrictMono (Φ.d ∘ κ) := Φ.strictMono_d.comp hκ
  have gT := Φ.good T hTQ
  have hw := w.2
  -- Proposition 9.16(a) at the stage chart points, with one constant
  obtain ⟨Ca, hCa, hWa⟩ := D.exists_wassersteinOnePrimal_dirac_kernel_le
  have hps : Tendsto (fun k => (q k).1) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
  have hts : Tendsto (fun k => (q k).2) atTop (𝓝 (w : ℝ)) := (continuous_snd.tendsto _).comp hlim
  intro ε hε
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (3 * e) ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · refine ⟨ε.toReal / 3, div_pos (ENNReal.toReal_pos hε.ne' h) (by norm_num), ?_⟩
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_toReal h]
  -- a time `t₂ ∈ Q ∩ (T, w)` with `w - t₂ < δ`
  set δ : ℝ := min ((w : ℝ) - T) (min ((e / (Ca + 1)) ^ 2 / 2) ((e / (|Cs| + 1)) ^ 2))
  have hδ : 0 < δ := lt_min (sub_pos.2 hTw) (lt_min (by positivity) (by positivity))
  have hδ2 : δ ≤ (e / (Ca + 1)) ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (e / (|Cs| + 1)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₂, ht₂Q, hTt₂, ht₂w, ht₂δ⟩ : ∃ t₂ ∈ Φ.Q, T < t₂ ∧ t₂ < w ∧ (w : ℝ) - t₂ < δ := by
    have hc1 : max T ((w : ℝ) - δ) < w := max_lt hTw (by linarith)
    have hmid : (max T ((w : ℝ) - δ) + w) / 2 ∈ Ioo D.lo D.hi :=
      ⟨by linarith [gT.1.1, le_max_left T ((w : ℝ) - δ)], by linarith [hw.2]⟩
    obtain ⟨t₂, h1, h2⟩ := mem_closure_iff.1 (Φ.dense hmid) (Ioo (max T ((w : ℝ) - δ)) w)
      isOpen_Ioo ⟨by linarith, by linarith⟩
    exact ⟨t₂, h2, (le_max_left _ _).trans_lt h1.1, h1.2,
      by linarith [le_max_right T ((w : ℝ) - δ), h1.1]⟩
  have g₂ := Φ.good t₂ ht₂Q
  -- a tail along which `t₂` is embedded; the slice points converge in `Z_{t₂}`
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hν.tendsto_atTop.eventually (D.eventually_mem_times_some g₂.1 g₂.2.1))
  have hρ : StrictMono (Φ.d ∘ κ ∘ fun n => n + N) := hν.comp fun _ _ h => Nat.add_lt_add_right h N
  have hw₂ : ∀ n, t₂ ∈ C.times (some (D.idx ((Φ.d ∘ κ ∘ fun n => n + N) n))) :=
    fun n => hN (n + N) (Nat.le_add_left N n)
  have hz := Φ.tendsto_point_of_tendsto ht₂Q (ρ := κ ∘ fun n => n + N)
    ((hκ.comp fun _ _ h => Nat.add_lt_add_right h N).tendsto_atTop) hw₂
    (ps := fun n => (q (n + N)).1) (hps.comp (tendsto_add_atTop_nat N))
  -- Theorem 6.13(b) + Claim 9.23.1 from `t₂` to `T`, along the tail, read on the whole sequence
  have hW12 := Filter.eventually_of_eventually_add
    (Q := fun k => ∀ hc : T ∈ C.times (some (D.idx (Φ.d (κ k)))),
      wassersteinOnePrimal
        (((P (some (D.idx (Φ.d (κ k))))).flow.kernelProbability
          ⟨T, D.times_some (Φ.d (κ k)) gT.1⟩ ⟨t₂, D.times_some (Φ.d (κ k)) g₂.1⟩ hTt₂.le
            (D.slice (Φ.d (κ k)) g₂.1 (q k).1)).map
          (C.embedding (some (D.idx (Φ.d (κ k)))) ⟨T, hc⟩))
        (((P none).flow.kernelProbability ⟨T, D.times_none gT.1⟩ ⟨t₂, D.times_none g₂.1⟩
          hTt₂.le (Φ.map t₂ ht₂Q p)).map (C.embedding none ⟨T, gT.2.2.1⟩)) ≤
        ENNReal.ofReal e) N
    (D.eventually_wassersteinOnePrimal_kernel_le gT g₂ hTt₂ hρ hw₂ _ _ hz
      (ENNReal.ofReal_pos.2 he))
  have hwin : Ioo t₂ ((w : ℝ) + δ) ∈ 𝓝 (w : ℝ) := Ioo_mem_nhds ht₂w (by linarith)
  filter_upwards [hq, hts.eventually hwin, hW12] with k hk1 hk2 hk3 hc hle
  obtain ⟨h, htk, he'⟩ := hk1
  -- the three terms
  have hi := C.isometry_embedding (some (D.idx (Φ.d (κ k)))) ⟨T, hc⟩
  have hj := C.isometry_embedding none ⟨T, gT.2.2.1⟩
  have h2k : (⟨t₂, D.times_some (Φ.d (κ k)) g₂.1⟩ : (P (some (D.idx (Φ.d (κ k))))).times) ≤
      (x k).time := by
    rw [← he']
    exact hk2.1.le
  have hTt₂' : (⟨T, D.times_some (Φ.d (κ k)) gT.1⟩ : (P (some (D.idx (Φ.d (κ k))))).times) ≤
      ⟨t₂, D.times_some (Φ.d (κ k)) g₂.1⟩ := hTt₂.le
  -- stage term: kernel monotonicity, then Proposition 9.16(a) at the chart point of `q k`
  have hA := (P (some (D.idx (Φ.d (κ k))))).flow.wassersteinOnePrimal_kernel_le_dirac
    ⟨T, D.times_some (Φ.d (κ k)) gT.1⟩ ⟨t₂, D.times_some (Φ.d (κ k)) g₂.1⟩ (x k).time hTt₂' h2k
    (x k).point (D.slice (Φ.d (κ k)) g₂.1 (q k).1)
  have hkx := (D.chart (Φ.d (κ k))).kernelProbability_eq_of_toSpaceTime_eq
    (D.toCarrier (Φ.d (κ k)) (q k).1) ⟨(q k).2, h⟩ he' ⟨t₂, D.times_some (Φ.d (κ k)) g₂.1⟩ h2k
    hk2.1.le
  have hB := hWa (Φ.d (κ k)) t₂ g₂.1 (q k).2 htk hk2.1.le ((q k).1 : L.domain)
    (subset_closure (q k).1.2) ((q k).1 : L.domain) (by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (half_pos D.ρ₀_pos))
  rw [wassersteinOnePrimal_comm] at hB
  rw [hkx] at hA
  have hstage : wassersteinOnePrimal
      (((P (some (D.idx (Φ.d (κ k))))).flow.kernelProbability ⟨T, D.times_some (Φ.d (κ k)) gT.1⟩
        (x k).time hle (x k).point).map (C.embedding (some (D.idx (Φ.d (κ k)))) ⟨T, hc⟩))
      (((P (some (D.idx (Φ.d (κ k))))).flow.kernelProbability ⟨T, D.times_some (Φ.d (κ k)) gT.1⟩
        ⟨t₂, D.times_some (Φ.d (κ k)) g₂.1⟩ hTt₂.le (D.slice (Φ.d (κ k)) g₂.1 (q k).1)).map
          (C.embedding (some (D.idx (Φ.d (κ k)))) ⟨T, hc⟩)) ≤
        ENNReal.ofReal (Ca * Real.sqrt ((q k).2 - t₂)) := by
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hi]
    exact hA.trans hB
  -- limit term: kernel monotonicity, then Claim 9.23.5(a)
  have hC := (P none).flow.wassersteinOnePrimal_kernel_le_dirac ⟨T, D.times_none gT.1⟩
    ⟨t₂, D.times_none g₂.1⟩ (X.toSpaceTime (p, w)).time hTt₂.le ht₂w.le
    (X.toSpaceTime (p, w)).point (Φ.map t₂ ht₂Q p)
  have hD := X.kernel_le p t₂ g₂.1 w w.2 ht₂w.le
  rw [X.map_eq_apply ht₂Q g₂.1, wassersteinOnePrimal_comm] at hD
  have hlimit : wassersteinOnePrimal
      (((P none).flow.kernelProbability ⟨T, D.times_none gT.1⟩ ⟨t₂, D.times_none g₂.1⟩
        hTt₂.le (Φ.map t₂ ht₂Q p)).map (C.embedding none ⟨T, gT.2.2.1⟩))
      (((P none).flow.kernelProbability ⟨T, D.times_none gT.1⟩ (X.toSpaceTime (p, w)).time
        hTw.le (X.toSpaceTime (p, w)).point).map (C.embedding none ⟨T, gT.2.2.1⟩)) ≤
        ENNReal.ofReal (Cs * Real.sqrt ((w : ℝ) - t₂)) := by
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hj, wassersteinOnePrimal_comm]
    exact hC.trans hD
  -- the triangle and the arithmetic
  have htri := (wassersteinOnePrimal_map_triangle _ _ _ hi hi hj).trans (add_le_add hstage
    ((wassersteinOnePrimal_map_triangle _ _ _ hi hj hj).trans (add_le_add (hk3 hc) hlimit)))
  refine htri.trans (le_trans ?_ heε)
  have hs : (q k).2 - t₂ ≤ 2 * δ := by linarith [hk2.2]
  have hq1 : Ca * Real.sqrt ((q k).2 - t₂) ≤ e := by
    have h' : Real.sqrt ((q k).2 - t₂) ≤ e / (Ca + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    calc Ca * Real.sqrt ((q k).2 - t₂) ≤ Ca * (e / (Ca + 1)) := by gcongr
      _ ≤ e := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have hq2 : Cs * Real.sqrt ((w : ℝ) - t₂) ≤ e := by
    have h' : Real.sqrt ((w : ℝ) - t₂) ≤ e / (|Cs| + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    calc Cs * Real.sqrt ((w : ℝ) - t₂) ≤ |Cs| * (e / (|Cs| + 1)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self Cs) (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h' (abs_nonneg Cs))
      _ ≤ e := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg Cs]
  calc ENNReal.ofReal (Ca * Real.sqrt ((q k).2 - t₂)) +
        (ENNReal.ofReal e + ENNReal.ofReal (Cs * Real.sqrt ((w : ℝ) - t₂)))
      ≤ ENNReal.ofReal e + (ENNReal.ofReal e + ENNReal.ofReal e) :=
        add_le_add (ENNReal.ofReal_le_ofReal hq1)
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hq2))
    _ = ENNReal.ofReal (3 * e) := by
        rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add he.le (by positivity)]
        ring_nf

/-- **Theorem 9.21(c), ⇐, for the chart `φ_∞` of Lemma 9.23** (TeX l.5995–6011): if eventually
`x_k = ψ_k(q_k)` with `q_k ∈ M' × (lo, hi)` and `q_k → (p, w)`, then `x_k → φ_∞(p, w)` within `𝔉`
along `m = D.idx ∘ Φ.d ∘ κ`, uniformly over `J` (journal Definition 6.10). For each compact
`[a, b]` before `w`, at a time `T ∈ Q ∩ (max b lo, w)`: the kernel rows converge
(`kernelRowsTendsto_of_tendsto`), Theorem 6.13 at `T` along a tail at whose flows `T` is embedded
(`MetricFlowPair.conjugateFlowConvergesWithinOnCompacts_terminalRows`), the window step of
Theorem 6.20 (`MetricFlowPair.conjugateFlowConvergesWithin_kernelFlows`), and back from the tail
(`ConjugateFlowConvergesWithin.of_reindex_add`, `ConjugateFlowConvergesWithin.of_reindex_map_id`).
**C** (statement-level grounds only; see the module docstring). -/
theorem pointConvergesWithin_of_tendsto (X : KernelExtension Φ Cs) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (p : D.space) (w : Ioo D.lo D.hi)
    (x : ∀ k, (P (some (D.idx (Φ.d (κ k))))).flow.SpaceTime) (q : ℕ → D.space × ℝ)
    (hq : ∀ᶠ k in atTop, ∃ h : (q k).2 ∈ (D.chart (Φ.d (κ k))).times, (q k).2 ∈ Ioo D.lo D.hi ∧
        (D.chart (Φ.d (κ k))).toSpaceTime (D.toCarrier (Φ.d (κ k)) (q k).1, ⟨(q k).2, h⟩) = x k)
    (hlim : Tendsto q atTop (𝓝 (p, (w : ℝ)))) :
    (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).time)
      (fun o => (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).point) J := by
  classical
  have hν : StrictMono (Φ.d ∘ κ) := Φ.strictMono_d.comp hκ
  have hw := w.2
  -- the times converge
  have htime : Tendsto (fun k => ((x k).time : ℝ)) atTop (𝓝 (w : ℝ)) := by
    have h2 : Tendsto (fun k => (q k).2) atTop (𝓝 (w : ℝ)) :=
      (continuous_snd.tendsto _).comp hlim
    refine h2.congr' (hq.mono fun k hk => ?_)
    obtain ⟨h, -, he⟩ := hk
    change (q k).2 = ((x k).time : ℝ)
    rw [← he]
    rfl
  rw [MetricFlow.Correspondence.pointConvergesWithin_iff]
  refine ⟨htime, ?_⟩
  intro a b hab
  -- a time `T ∈ Q` after the window `[a, b]` and before `w`
  obtain ⟨T, hTQ, hTlo, hTb, hTw⟩ : ∃ T ∈ Φ.Q, D.lo < T ∧ (a ≤ b → b < T) ∧ T < w := by
    obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, D.lo ≤ c ∧ c < w ∧ (a ≤ b → b ≤ c) := by
      by_cases hab' : a ≤ b
      · have hb : b < (w : ℝ) := (hab ⟨hab', le_rfl⟩).2
        exact ⟨max b D.lo, le_max_right _ _, max_lt hb hw.1, fun _ => le_max_left _ _⟩
      · exact ⟨D.lo, le_rfl, hw.1, fun h => absurd h hab'⟩
    have hmid : (c + w) / 2 ∈ Ioo D.lo D.hi := ⟨by linarith, by linarith [hw.2]⟩
    obtain ⟨T, hT1, hT2⟩ := mem_closure_iff.1 (Φ.dense hmid) (Ioo c w) isOpen_Ioo
      ⟨by linarith, by linarith⟩
    exact ⟨T, hT2, by linarith [hT1.1], fun h => (hc3 h).trans_lt hT1.1, hT1.2⟩
  have gT := Φ.good T hTQ
  -- a tail along which `T` is embedded and before the stage times
  have hev : ∀ᶠ k in atTop, T ∈ C.times (some (D.idx (Φ.d (κ k)))) ∧ T < ((x k).time : ℝ) :=
    (hν.tendsto_atTop.eventually (D.eventually_mem_times_some gT.1 gT.2.1)).and
      (htime.eventually (lt_mem_nhds hTw))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hT : ∀ o, T ∈ ((C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))).reindex
      (Option.map fun n => n + N)).times o := by
    rintro (_ | n)
    · exact gT.2.2.1
    · exact (hN (n + N) (Nat.le_add_left N n)).1
  have hTt : ∀ n, T < ((x (n + N)).time : ℝ) := fun n => (hN (n + N) (Nat.le_add_left N n)).2
  -- the standing assumptions along the tail, time-wise at `T`
  have hS := D.timewise T ⟨(P none).subset (D.times_none gT.1), gT.2.1⟩
    (Φ.d ∘ κ ∘ fun n => n + N) (hν.comp fun _ _ h => Nat.add_lt_add_right h N)
  have hconvT := MetricFlowPair.ConvergesWithinOnCompacts.reindex_reindex (P := P) (C := C)
    (m := D.idx ∘ Φ.d ∘ κ) (g := fun n => n + N) (L := J ∪ {T}) hS.converges
  -- Theorem 6.13 at `T` (terminal rows)
  set ρ := (P none).flow.kernelProbability ⟨T, D.times_none gT.1⟩ (X.toSpaceTime (p, w)).time
    hTw.le (X.toSpaceTime (p, w)).point
  have hρ := (X.kernelRowsTendsto_of_tendsto hκ p w x q hq hlim hTQ hTw).comp
    (tendsto_add_atTop_nat N)
  have hvar : metricVariance ρ.toMeasure ρ.toMeasure ≠ (⊤ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top ?_ (D.isHConcentrated_none ⟨T, D.times_none gT.1⟩
      (X.toSpaceTime (p, w)).time hTw.le (X.toSpaceTime (p, w)).point
      (X.toSpaceTime (p, w)).point)
    exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.ofReal_ne_top⟩
  have hconv := MetricFlowPair.conjugateFlowConvergesWithinOnCompacts_terminalRows
    (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (C := C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ)))
    (hS.ordConnected none) hconvT (fun k => (x k).time) (fun k => (x k).point)
    (mem_union_right _ rfl) hT (fun n => (hTt n).le) ρ hρ hvar
  -- the limit kernel flow, and the window step
  let μInf := MetricFlow.kernelFlowFrom (P none).flow (X.toSpaceTime (p, w)).time
    (X.toSpaceTime (p, w)).point
    (inter_subset_left : (P none).times ∩ Iio ((X.toSpaceTime (p, w)).time : ℝ) ⊆ (P none).times)
    fun _ hs => hs.2.le
  have hμ : ∀ s (hs : s ∈ (P none).times ∩ Iio ((X.toSpaceTime (p, w)).time : ℝ)) (hsT : s ≤ T),
      (μInf.probability ⟨s, hs⟩).toMeasure = (P none).flow.kernel ⟨s, hs.1⟩
        ⟨T, D.times_none gT.1⟩ hsT ∘ₘ ρ.toMeasure := fun s hs hsT =>
    (congrArg (fun κ' => κ' (X.toSpaceTime (p, w)).point) ((P none).flow.kernel_comp
      ⟨s, hs.1⟩ ⟨T, D.times_none gT.1⟩ (X.toSpaceTime (p, w)).time hsT hTw.le)).symm
  have hab' : Icc a b ⊆ (P none).times ∩ Iic T := fun s hs =>
    ⟨(hab hs).1, (hs.2.trans_lt (hTb (hs.1.trans hs.2))).le⟩
  have hJ : J ∩ Icc a b ⊆ (J ∪ {T}) ∩ A := fun s hs =>
    ⟨mem_union_left _ hs.1, hS.ambient ▸ (P none).subset (hab hs.2).1⟩
  have hwin := MetricFlowPair.conjugateFlowConvergesWithin_kernelFlows
    (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (C := C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ)))
    (L := J ∪ {T}) (J := J) (fun k => (x k).time) (fun k => (x k).point)
    (τ := fun o => ((extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
      (X.toSpaceTime (p, w)) x o).time : ℝ)) (fun _ => rfl) hT hTt hTw ρ hconv μInf hμ hab' hJ
  have hfin := MetricFlow.Correspondence.ConjugateFlowConvergesWithin.of_reindex_map_id
    (C := C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ)))
    (S := fun o => (P (o.map (D.idx ∘ Φ.d ∘ κ))).times ∩ Iio ((extend
        (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (X.toSpaceTime (p, w)) x o).time : ℝ))
    (μ := MetricFlowPair.kernelFlows (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
      (fun k => (x k).time) (fun k => (x k).point)
      (τ := fun o => ((extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).time : ℝ)) (fun _ => rfl) μInf) inter_subset_left
    (MetricFlow.Correspondence.ConjugateFlowConvergesWithin.of_reindex_add
      (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))) inter_subset_left
      (S := fun o => (P (o.map (D.idx ∘ Φ.d ∘ κ))).times ∩ Iio ((extend
        (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (X.toSpaceTime (p, w)) x o).time : ℝ))
      (fun _ => inter_subset_left) _ (κ := id) N hwin)
  have hfam : MetricFlowPair.kernelFlows (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
      (fun k => (x k).time) (fun k => (x k).point)
      (τ := fun o => ((extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).time : ℝ)) (fun _ => rfl) μInf =
      fun o => MetricFlow.kernelFlowFrom (P (o.map (D.idx ∘ Φ.d ∘ κ))).flow
        (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (X.toSpaceTime (p, w)) x o).time
        (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (X.toSpaceTime (p, w)) x o).point
        inter_subset_left fun _ hs => hs.2.le := by
    funext o
    cases o <;> rfl
  rw [hfam] at hfin
  exact hfin

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
