/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCenterBallMass
import RicciFlow.Bamler.MetricFlow.Lemma923MapKernel
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau

/-!
# A uniform mass lower bound at the chart points of a Lemma 9.23 realization

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.23, Claim 9.23.2 (arXiv v2 `synthflow31-arxiv-2.tex`), the step after the ball-mass
bound about `H`-centres: by Proposition 9.16(a) and Claim 9.23.1, the chart point `x_i(t*)` lands
near the image of an `H`-centre `x*` of `x_∞` at `t*`, hence
`liminf_i μ^i_{t*}(B(x_i(t*), r*/2)) ≥ μ^∞_{t*}(B(x*, r*/4))`.

This file proves that step for a realization `D : Lemma923Map.Realization P C J H L τ xInf xs` of
the maps `φ_k` of the proof (checkpoint CP-1a), at the chart point
`x_k(w) = φ_{k,w}(centre) = D.slice k _ centre` of the centre of the limit domain, at good times
`w < t(x_∞)`. It needs no densities and no lower bound `α` on them, and it is dimension-free.

## Main results

- `Realization.exists_eventually_le_measure_ball_slice_center_of_le`: the mass input from `X^∞`
  as a hypothesis. If `μ^∞_s(B(z, ρ/4)) ≥ m₃` for every `H`-centre `z` of `x_∞` at every time `s`
  with `t(x_∞) - s < δ₃`, then for every `m < m₃` there is `δ > 0` such that for every good time
  `w < t(x_∞)` with `t(x_∞) - w < δ`, eventually `μ^{idx k}_w(B(x_k(w), ρ)) ≥ m`. So `m` depends
  on `X^∞` alone; only `δ` depends on the realization.
- `Realization.exists_eventually_le_measure_ball_slice_center`: for every `ρ > 0` there are
  `m > 0` and `δ > 0` such that for every good time `w < t(x_∞)` with `t(x_∞) - w < δ`,
  eventually `μ^{idx k}_w(B(x_k(w), ρ)) ≥ m`. The corollary of the first with the mass input
  `MetricFlowPair.exists_measure_ball_ge_of_isHCenter`.

## Implementation notes

The private step `exists_eventually_dist_embedding_slice_center_lt` carries Proposition 9.16(a)
and Claim 9.23.1: the chart points `x_k(w)` eventually lie, in the ambient slice `Z_w`, within
any `r > C √(t(x_∞) - w) + √(H (t(x_∞) - w))` of the image of an `H`-centre of `x_∞`.
Proposition 9.16(a) enters at the `k`-level through the public chart-point form
`Realization.exists_wassersteinOnePrimal_dirac_kernel_le` of checkpoint CP-3 (module
`Lemma923MapKernel`), at the centre between `w` and the base time `t(x_{idx k})`, where the
chart point of the centre is the point of `x_{idx k}` (field `base`).

## Proof of the mass bound

Fix a good time `w ∈ (t(x_∞) - δ, t(x_∞))` and an `H`-centre `z` of `x_∞` at `w`.
`MetricFlowPair.exists_measure_ball_ge_of_isHCenter` gives `μ^∞_w(B(z, ρ/4)) ≥ m₃ > m`. The
convergence along `idx` is time-wise at `w` (`w ∉ E_∞`), so the conjugate heat measures converge
at `w` in the primal `W₁` distance of `Z_w` (journal Lemma 6.9), and the portmanteau bound gives
eventually `μ^{idx k}_w(e_k⁻¹ B_Z(e_∞ z, ρ/4)) > m`. By the closeness lemma with `r = 3ρ/4`,
`e_k⁻¹ B_Z(e_∞ z, ρ/4) ⊆ B(x_k(w), ρ)`, since the embeddings are isometric.

## The greatest time

Every time used is a good time `w < t(x_∞)`, at which the convergence is time-wise; Claim 9.23.1
is applied strictly before `t(x_∞)`, where Theorem 6.15(b) holds. The exclusion of
`t(x_∞) = t_max` (V-9 Claim 1) is the hypothesis `hlt` of the construction of the realization
(recorded in its field `below_top`); it is not used here.
-/

open Set Filter MeasureTheory Topology Metric
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

namespace Lemma923Map

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

/-- **The chart points approach the `H`-centres of `x_∞`** (the step of journal Claim 9.23.2
through Proposition 9.16(a) and Claim 9.23.1). There is `C > 0` such that for every good time
`w < t(x_∞)`, every `H`-centre `z` of `x_∞` at `w` and every
`r > C √(t(x_∞) - w) + √(H (t(x_∞) - w))`, eventually the embedded chart points
`x_k(w) = φ_{k,w}(centre)` lie within `r` of the embedded `z` in the ambient slice `Z_w`.

The three terms: Proposition 9.16(a) at the chart centre
(`Realization.exists_wassersteinOnePrimal_dirac_kernel_le` between `w` and `t(x_{idx k})`, the
centre going to `x_{idx k}` by the field `base`) with `t(x_{idx k}) → t(x_∞)`;
Claim 9.23.1 (`Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`) for the
kernels `ν_{x_{idx k}; w} → ν_{x_∞; w}`, time-wise at `w` along `idx` (field `timewise`); and the
variance bound `d_{W₁}(δ_z, ν_{x_∞; w}) ≤ √(H (t(x_∞) - w))` of the centre. -/
private theorem exists_eventually_dist_embedding_slice_center_lt
    (D : Realization P C J H L τ xInf xs) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ w (hg : D.IsGoodTime w) (hwT : w < (xInf.time : ℝ))
      (z : (P none).flow.Slice ⟨w, D.times_none hg.1⟩),
      (P none).flow.IsHCenter H ⟨w, D.times_none hg.1⟩ xInf.time hwT.le xInf.point z →
      ∀ r : ℝ, Cs * Real.sqrt ((xInf.time : ℝ) - w) +
          Real.sqrt ((H : ℝ) * ((xInf.time : ℝ) - w)) < r →
        ∀ᶠ k in atTop, ∀ hc : w ∈ C.times (some (D.idx k)),
          dist (C.embedding (some (D.idx k)) ⟨w, hc⟩ (D.slice k hg.1 ⟨L.center, L.center_mem⟩))
            (C.embedding none ⟨w, hg.2.2.1⟩ z) < r := by
  obtain ⟨Cs, hCs, hW⟩ := D.exists_wassersteinOnePrimal_dirac_kernel_le
  -- at its time, the chart point of the centre is the point of `x_{idx k}` (field `base`)
  have hb : ∀ k (hh : ((xs (D.idx k)).time : ℝ) ∈ (D.chart k).times),
      (D.chart k).slice ⟨_, hh⟩ (D.toCarrier k ⟨L.center, L.center_mem⟩) =
        (xs (D.idx k)).point := by
    intro k
    obtain ⟨h', hx⟩ := D.base k
    generalize xs (D.idx k) = X at h' hx ⊢
    obtain ⟨T', q⟩ := X
    intro hh
    exact eq_of_heq (MetricFlow.SpaceTime.mk.inj hx).2
  refine ⟨Cs, hCs, fun w hg hwT z hz r hr => ?_⟩
  have hw := hg.1
  have hC := hg.2.2.1
  set T : ℝ := (xInf.time : ℝ)
  have hwI : w ∈ I none := (P none).subset (D.times_none hw)
  have h0 : (0 : ℝ) ≤ Cs * Real.sqrt (T - w) + Real.sqrt ((H : ℝ) * (T - w)) :=
    add_nonneg (mul_nonneg hCs.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  set e : ℝ := r - (Cs * Real.sqrt (T - w) + Real.sqrt ((H : ℝ) * (T - w)))
  have he0 : 0 < e := sub_pos.2 hr
  -- Claim 9.23.1 at `w`, time-wise along `idx`
  have hS := D.timewise w ⟨hwI, hg.2.1⟩ id strictMono_id
  have hx := D.converges.comp_strictMono (D.strictMono_idx.comp strictMono_id)
  have hK := hS.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin hx
    (mem_union_right _ (mem_singleton w)) hwI hwT
  -- the base times converge to `t(x_∞)`
  have hTk : Tendsto (fun k => ((xs (D.idx k)).time : ℝ)) atTop (𝓝 T) :=
    D.tendsto_base_time.congr D.base_time
  have hsq : Tendsto (fun k => Cs * Real.sqrt (((xs (D.idx k)).time : ℝ) - w)) atTop
      (𝓝 (Cs * Real.sqrt (T - w))) :=
    ((hTk.sub_const w).sqrt).const_mul Cs
  filter_upwards [hsq.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < e / 3))),
    hTk.eventually (Ioo_mem_nhds D.time_mem.1 D.time_mem.2), hTk.eventually (lt_mem_nhds hwT),
    hK.2 (ENNReal.ofReal (e / 3)) (ENNReal.ofReal_pos.2 (by positivity))]
    with k hk₁ hk₂ hk₃ hk₄
  intro hc
  set a := D.slice k hw ⟨L.center, L.center_mem⟩
  set ek := C.embedding (some (D.idx k)) ⟨w, hc⟩
  set eInf := C.embedding none ⟨w, hC⟩
  set νk := (P (some (D.idx k))).flow.kernelProbability ⟨w, D.times_some k hw⟩
    (xs (D.idx k)).time hk₃.le (xs (D.idx k)).point
  set νInf := (P none).flow.kernelProbability ⟨w, D.times_none hw⟩ xInf.time hwT.le xInf.point
  have hek : Isometry ek := C.isometry_embedding _ _
  have heInf : Isometry eInf := C.isometry_embedding _ _
  have h₁ : wassersteinOnePrimal (Measure.dirac a).toProbabilityMeasure νk ≤
      ENNReal.ofReal (Cs * Real.sqrt (((xs (D.idx k)).time : ℝ) - w)) := by
    -- Proposition 9.16(a) at the centre between `w` and `t(x_{idx k})` (CP-3), and `base`
    have hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ closure D.space :=
      subset_closure D.center_mem_space
    have hW' := hW k w hw _ hk₂ hk₃.le _ hc _ (by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (half_pos D.ρ₀_pos))
    rw [show D.slice k hk₂ ⟨L.center, L.center_mem⟩ = (xs (D.idx k)).point from hb k _] at hW'
    exact hW'
  have h₂ : wassersteinOnePrimal (νk.map ek) (νInf.map eInf) ≤ ENNReal.ofReal (e / 3) :=
    hk₄ ⟨hc, hC⟩ hk₃
  have h₃ : wassersteinOnePrimal νInf (Measure.dirac z).toProbabilityMeasure ≤
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * (T - w))) := by
    rw [wassersteinOnePrimal_comm]
    exact (P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz
  have hchain : edist (ek a) (eInf z) ≤
      ENNReal.ofReal (Cs * Real.sqrt (((xs (D.idx k)).time : ℝ) - w)) +
        (ENNReal.ofReal (e / 3) + ENNReal.ofReal (Real.sqrt ((H : ℝ) * (T - w)))) := by
    rw [← wassersteinOnePrimal_map_dirac_dirac hek.continuous.measurable
      heInf.continuous.measurable a z]
    calc wassersteinOnePrimal ((Measure.dirac a).toProbabilityMeasure.map ek)
          ((Measure.dirac z).toProbabilityMeasure.map eInf)
        ≤ wassersteinOnePrimal ((Measure.dirac a).toProbabilityMeasure.map ek) (νk.map ek) +
            wassersteinOnePrimal (νk.map ek) ((Measure.dirac z).toProbabilityMeasure.map eInf) :=
          wassersteinOnePrimal_map_triangle _ _ _ hek hek heInf
      _ ≤ wassersteinOnePrimal ((Measure.dirac a).toProbabilityMeasure.map ek) (νk.map ek) +
            (wassersteinOnePrimal (νk.map ek) (νInf.map eInf) +
              wassersteinOnePrimal (νInf.map eInf)
                ((Measure.dirac z).toProbabilityMeasure.map eInf)) :=
          add_le_add le_rfl (wassersteinOnePrimal_map_triangle _ _ _ hek heInf heInf)
      _ ≤ _ := by
          rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hek,
            wassersteinOnePrimal_map_eq_of_complete_source _ _ heInf]
          exact add_le_add h₁ (add_le_add h₂ h₃)
  have hr0 : 0 < r := h0.trans_lt hr
  rw [← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hchain
  refine edist_lt_ofReal.1 (hchain.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr0).2 ?_))
  linarith

/-- **The mass lower bound at the chart centre, with the mass input from `X^∞` as a hypothesis**
(journal Claim 9.23.2, the steps through Proposition 9.16(a) and Claim 9.23.1). Suppose
`μ^∞_s(B(z, ρ/4)) ≥ m₃` for every `H`-centre `z` of `x_∞` at every time `s ≤ t(x_∞)` with
`t(x_∞) - s < δ₃` (hypothesis `hS3`, the conclusion of
`MetricFlowPair.exists_measure_ball_ge_of_isHCenter` for `X^∞`, `x_∞` and the radius `ρ/4`). Then
for every `m < m₃` there is `δ > 0` such that for every good time `w < t(x_∞)` with
`t(x_∞) - w < δ`, eventually the conjugate heat measure `μ^{idx k}_w` of the ball `B(x_k(w), ρ)`
about the chart point `x_k(w) = φ_{k,w}(centre)` is at least `m`.

The bound `m` is fixed by `X^∞` alone, before the realization; only `δ` depends on it, through
the private closeness step `exists_eventually_dist_embedding_slice_center_lt`. The inequality
`m < m₃` is strict because the `W₁` portmanteau bound is a strict lower bound on an open ball.
Exposed for Air's lane L7-W (checkpoint UC-C, the forward-mass step). -/
theorem exists_eventually_le_measure_ball_slice_center_of_le
    (D : Realization P C J H L τ xInf xs) {ρ : ℝ} (hρ : 0 < ρ)
    {m₃ : ℝ≥0∞} {δ₃ : ℝ} (hδ₃ : 0 < δ₃)
    (hS3 : ∀ (s : (P none).times) (hsT : s ≤ xInf.time), (xInf.time : ℝ) - s < δ₃ →
      ∀ z : (P none).flow.Slice s, (P none).flow.IsHCenter H s xInf.time hsT xInf.point z →
        m₃ ≤ ((P none).conjugate.probability s : Measure _) (ball z (ρ / 4)))
    {m : ℝ≥0∞} (hmm₃ : m < m₃) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : D.IsGoodTime w), w < (xInf.time : ℝ) →
      (xInf.time : ℝ) - w < δ → ∀ᶠ k in atTop,
        m ≤ ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hg.1⟩ : Measure _)
          (ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ) := by
  obtain ⟨Cs, hCs, hclose⟩ := D.exists_eventually_dist_embedding_slice_center_lt
  refine ⟨min δ₃ (min (ρ ^ 2 / (16 * Cs ^ 2)) (ρ ^ 2 / (16 * ((H : ℝ) + 1)))),
    lt_min hδ₃ (lt_min (by positivity) (by positivity)), ?_⟩
  intro w hg hwT hwδ
  have hw := hg.1
  have hC := hg.2.2.1
  set T : ℝ := (xInf.time : ℝ)
  have hΔ : 0 ≤ T - w := sub_nonneg.2 hwT.le
  have hδ₁ : T - w < δ₃ := hwδ.trans_le (min_le_left _ _)
  have hδ₂ : T - w < ρ ^ 2 / (16 * Cs ^ 2) :=
    hwδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃' : T - w < ρ ^ 2 / (16 * ((H : ℝ) + 1)) :=
    hwδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the budget `C √(T - w) + √(H (T - w)) < 3ρ/4`
  have hA : Cs * Real.sqrt (T - w) < ρ / 4 := by
    have h1 : Real.sqrt (T - w) < ρ / (4 * Cs) := by
      rw [Real.sqrt_lt' (by positivity)]
      calc T - w < ρ ^ 2 / (16 * Cs ^ 2) := hδ₂
        _ = (ρ / (4 * Cs)) ^ 2 := by ring
    calc Cs * Real.sqrt (T - w) < Cs * (ρ / (4 * Cs)) := mul_lt_mul_of_pos_left h1 hCs
      _ = ρ / 4 := by field_simp
  have hB : Real.sqrt ((H : ℝ) * (T - w)) < ρ / 4 := by
    have hH : (0 : ℝ) ≤ H := H.2
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : (H : ℝ) * (T - w) ≤ ((H : ℝ) + 1) * (T - w) :=
      mul_le_mul_of_nonneg_right (by linarith) hΔ
    have h2 : ((H : ℝ) + 1) * (T - w) < ((H : ℝ) + 1) * (ρ ^ 2 / (16 * ((H : ℝ) + 1))) :=
      mul_lt_mul_of_pos_left hδ₃' (by linarith)
    have h3 : ((H : ℝ) + 1) * (ρ ^ 2 / (16 * ((H : ℝ) + 1))) = (ρ / 4) ^ 2 := by
      field_simp
      ring
    linarith
  -- an `H`-centre `z` of `x_∞` at `w`, and the ball mass about it
  have hS := D.timewise w ⟨(P none).subset (D.times_none hw), hg.2.1⟩ id strictMono_id
  obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter (hS.hConcentrated none)
    ⟨w, D.times_none hw⟩ xInf.time hwT.le xInf.point
  have hmass : m₃ ≤ ((P none).conjugate.probability ⟨w, D.times_none hw⟩ : Measure _)
      (ball z (ρ / 4)) :=
    hS3 ⟨w, D.times_none hw⟩ hwT.le hδ₁ z hz
  have hcl := hclose w hg hwT z hz (3 * ρ / 4) (by linarith)
  -- `W₁` convergence of the conjugate heat measures at `w` (journal Lemma 6.9)
  obtain ⟨hC', hev, hconv⟩ :=
    hS.converges.conjugateFlowConvergesWithinOnCompacts.exists_tendsto_at
      (mem_union_right _ (mem_singleton w)) (D.times_none hw)
  set eInf := C.embedding none ⟨w, hC⟩
  set α : ProbabilityMeasure (C.Space ⟨w, C.subset_ambient none hC⟩) :=
    ((P none).conjugate.probability ⟨w, D.times_none hw⟩).map eInf with hα
  -- the embedded measures `μ^{idx k}_w`, completed by `α` where `w` is not embedded
  obtain ⟨αs, hαs⟩ : ∃ αs : ℕ → ProbabilityMeasure (C.Space ⟨w, C.subset_ambient none hC⟩),
      ∀ k (hc : w ∈ C.times (some (D.idx k))), αs k =
        ((P (some (D.idx k))).conjugate.probability ⟨w, C.subset_domain _ hc⟩).map
          (C.embedding (some (D.idx k)) ⟨w, hc⟩) := by
    classical
    exact ⟨fun k => if hc : w ∈ C.times (some (D.idx k)) then
      ((P (some (D.idx k))).conjugate.probability ⟨w, C.subset_domain _ hc⟩).map
        (C.embedding (some (D.idx k)) ⟨w, hc⟩) else α, fun k hc => dite_eq_left hc⟩
  have htend : Tendsto (fun k => wassersteinOnePrimal (αs k) α) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [hconv ε hε, hev] with k hk hk'
    rw [hαs k hk'.2]
    exact hk hk'.1 hk'.2
  have hU : m < (α : Measure _) (ball (eInf z) (ρ / 4)) := by
    rw [hα, toMeasure_map, Measure.map_apply (C.measurable_embedding _ _) measurableSet_ball,
      (C.isometry_embedding none _).preimage_ball]
    exact hmm₃.trans_le hmass
  filter_upwards [eventually_lt_measure_of_tendsto_wassersteinOnePrimal htend isOpen_ball hU,
    hcl, hev] with k hk₁ hk₂ hk₃
  have hc : w ∈ C.times (some (D.idx k)) := hk₃.2
  have hek : Isometry (C.embedding (some (D.idx k)) ⟨w, hc⟩) := C.isometry_embedding _ _
  rw [hαs k hc, toMeasure_map,
    Measure.map_apply (C.measurable_embedding _ _) measurableSet_ball] at hk₁
  refine hk₁.le.trans (measure_mono fun q hq => ?_)
  rw [mem_preimage, mem_ball] at hq
  rw [mem_ball, ← hek.dist_eq]
  calc dist (C.embedding (some (D.idx k)) ⟨w, hc⟩ q)
        (C.embedding (some (D.idx k)) ⟨w, hc⟩ (D.slice k hw ⟨L.center, L.center_mem⟩))
      ≤ dist (C.embedding (some (D.idx k)) ⟨w, hc⟩ q) (eInf z) +
          dist (eInf z)
            (C.embedding (some (D.idx k)) ⟨w, hc⟩ (D.slice k hw ⟨L.center, L.center_mem⟩)) :=
        dist_triangle _ _ _
    _ < ρ / 4 + 3 * ρ / 4 := add_lt_add hq (by rw [dist_comm]; exact hk₂ hc)
    _ = ρ := by ring

/-- **The uniform mass lower bound at the chart centre** (journal Claim 9.23.2, the steps through
Proposition 9.16(a) and Claim 9.23.1; the `α`-free first half of the mass lower bound of
route 5(b)). For every `ρ > 0` there are `m > 0` and `δ > 0` such that for every good time
`w < t(x_∞)` with `t(x_∞) - w < δ`, eventually the conjugate heat measure `μ^{idx k}_w` of the ball
`B(x_k(w), ρ)` about the chart point `x_k(w) = φ_{k,w}(centre)` is at least `m`.

Dimension-free, with no densities: the bound comes from the full support of `μ^∞`
(`MetricFlowPair.exists_measure_ball_ge_of_isHCenter`), the convergence of the conjugate heat
measures at the time-wise time `w` (journal Lemma 6.9 and the `W₁` portmanteau bound) and the
private closeness step `exists_eventually_dist_embedding_slice_center_lt`, through
`exists_eventually_le_measure_ball_slice_center_of_le`. -/
theorem exists_eventually_le_measure_ball_slice_center (D : Realization P C J H L τ xInf xs)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : D.IsGoodTime w), w < (xInf.time : ℝ) →
      (xInf.time : ℝ) - w < δ → ∀ᶠ k in atTop,
        m ≤ ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hg.1⟩ : Measure _)
          (ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ) := by
  obtain ⟨m₃, hm₃, δ₃, hδ₃, hS3⟩ :=
    (P none).exists_measure_ball_ge_of_isHCenter H xInf.time xInf.point
      (by positivity : 0 < ρ / 4)
  obtain ⟨m, hm0, hmm₃⟩ := exists_between hm₃
  exact ⟨m, hm0, D.exists_eventually_le_measure_ball_slice_center_of_le hρ hδ₃ hS3 hmm₃⟩

end Realization

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence
