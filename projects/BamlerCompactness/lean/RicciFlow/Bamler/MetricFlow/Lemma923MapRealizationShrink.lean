/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization

/-!
# Shrinking the realization of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5476–5627).
The proof repeatedly shrinks the product domain `M' × I'` of the embeddings `φ_i` ("after
shrinking `r_*`"). This file restricts a realization `Lemma923Map.Realization` (the data of the
maps `φ_k`) to a smaller window `(lo', hi') ∋ t(x_∞)` and a smaller open neighbourhood `M''` of
the centre, keeping the subsequence, the null set, the charts, the maps into the charts and the
radius `ρ₀`. It is needed before the mass hypothesis `Realization.MassPos`, whose window and
neighbourhood are only known after the density limit is chosen.

The construction `Realization.shrink` is due to the integration scout S-L4BC (probe
the project notes on the project notes); it is
adopted here unchanged, with docstrings and the projection lemmas.

## Main definitions

- `Lemma923Map.Realization.shrink`: the realization on the window `(lo', hi')` and the
  neighbourhood `space'`.

## Main results

- `Realization.shrink_lo`, `shrink_hi`, `shrink_space`, `shrink_idx`, `shrink_E`, `shrink_chart`,
  `shrink_toCarrier`, `shrink_ρ₀` (simp): the fields of the shrunken realization.
- `Realization.shrink_slice`: the slice maps are those of the original realization.
- `Realization.shrink_limitMetric`: the limit metric is that of the original realization.
- `Realization.isGoodTime_shrink_iff`: the good times of the shrunken realization are the good
  times of the original one in the new window.
-/

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Realization

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **The realization on a smaller window and a smaller neighbourhood** ("after shrinking `r_*`"
in the proof of Lemma 9.23): given a window `(lo', hi') ⊆ (lo, hi)` still containing `t(x_∞)`
and an open neighbourhood `space' ⊆ space` of the centre, the realization `D` restricted to
`space' × (lo', hi')`. The subsequence, the null set `E_∞`, the charts, the maps into the charts
and the uniform radius `ρ₀` are those of `D`; every other field is inherited by monotonicity.
Due to the integration scout S-L4BC. -/
def shrink (D : Realization P C J H L τ xInf xs) (lo' hi' : ℝ) (hlo : D.lo ≤ lo')
    (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi') (space' : Set L.domain)
    (hopen : IsOpen space') (hsub : space' ⊆ D.space)
    (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') :
    Realization P C J H L τ xInf xs where
  idx := D.idx
  strictMono_idx := D.strictMono_idx
  converges := D.converges
  E := D.E
  volume_E := D.volume_E
  timewise := D.timewise
  lo := lo'
  hi := hi'
  time_mem := hT
  below_top := let ⟨s', hs', h⟩ := D.below_top; ⟨s', hs', hhi.trans_lt h⟩
  times_none := (Ioo_subset_Ioo hlo hhi).trans D.times_none
  times_some k := (Ioo_subset_Ioo hlo hhi).trans (D.times_some k)
  window k w hw := D.window k w (Ioo_subset_Ioo hlo hhi hw)
  base_time := D.base_time
  space := space'
  isOpen_space := hopen
  isCompact_closure_space :=
    D.isCompact_closure_space.of_isClosed_subset isClosed_closure (closure_mono hsub)
  center_mem_space := hc
  chart := D.chart
  window_openTimes k := (Icc_subset_Icc hlo hhi).trans (D.window_openTimes k)
  toCarrier := D.toCarrier
  injective_toCarrier := D.injective_toCarrier
  base := D.base
  dist_le k w hw := D.dist_le k w (Ioo_subset_Ioo hlo hhi hw)
  ρ₀ := D.ρ₀
  ρ₀_pos := D.ρ₀_pos
  room k w hw p hp := D.room k w (Ioo_subset_Ioo hlo hhi hw) p (closure_mono hsub hp)
  curvature k p hp w₁ h₁ w₂ h₂ := D.curvature k p (closure_mono hsub hp) w₁
    (Ioo_subset_Ioo hlo hhi h₁) w₂ (Ioo_subset_Ioo hlo hhi h₂)

variable (D : Realization P C J H L τ xInf xs) {lo' hi' : ℝ} {hlo : D.lo ≤ lo'}
  {hhi : hi' ≤ D.hi} {hT : (xInf.time : ℝ) ∈ Ioo lo' hi'} {space' : Set L.domain}
  {hopen : IsOpen space'} {hsub : space' ⊆ D.space}
  {hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space'}

/-- The lower end of the window of the shrunken realization is `lo'`. -/
@[simp] theorem shrink_lo : (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).lo = lo' :=
  rfl

/-- The upper end of the window of the shrunken realization is `hi'`. -/
@[simp] theorem shrink_hi : (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).hi = hi' :=
  rfl

/-- The neighbourhood `M'` of the shrunken realization is `space'`. -/
@[simp] theorem shrink_space :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).space = space' :=
  rfl

/-- The subsequence of the shrunken realization is that of `D`. -/
@[simp] theorem shrink_idx : (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).idx = D.idx :=
  rfl

/-- The null set `E_∞` of the shrunken realization is that of `D`. -/
@[simp] theorem shrink_E : (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).E = D.E :=
  rfl

/-- The regular charts of the shrunken realization are those of `D`. -/
@[simp] theorem shrink_chart (k : ℕ) :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).chart k = D.chart k :=
  rfl

/-- The maps into the charts of the shrunken realization are those of `D`. -/
@[simp] theorem shrink_toCarrier (k : ℕ) (p : L.domain) :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).toCarrier k p = D.toCarrier k p :=
  rfl

/-- The uniform radius of the shrunken realization is that of `D`. -/
@[simp] theorem shrink_ρ₀ : (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).ρ₀ = D.ρ₀ :=
  rfl

/-- **The slice maps of the shrunken realization are those of `D`**: at a time `w` of the new
window, `φ_{k,w}` is the slice map of `D` at `w`. -/
theorem shrink_slice (k : ℕ) {w : ℝ} (hw : w ∈ Ioo lo' hi') (p : L.domain) :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).slice k hw p =
      D.slice k (Ioo_subset_Ioo hlo hhi hw) p :=
  rfl

/-- The limit metric `g'_w` of the shrunken realization is that of `D`. -/
@[simp] theorem shrink_limitMetric (w' : ℝ) :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).limitMetric w' = D.limitMetric w' :=
  rfl

/-- **The good times of the shrunken realization** are the good times of `D` in the new window
`(lo', hi')`. -/
theorem isGoodTime_shrink_iff {w' : ℝ} :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).IsGoodTime w' ↔
      w' ∈ Ioo lo' hi' ∧ D.IsGoodTime w' :=
  ⟨fun ⟨hw, h⟩ => ⟨hw, Ioo_subset_Ioo hlo hhi hw, h⟩, fun ⟨hw, _, h⟩ => ⟨hw, h⟩⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Realization

end
