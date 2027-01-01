/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen

/-!
# UC7: a uniform parabolic ball about `x_∞` in the image of `φ_∞`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`), Claims 9.23.5(b) (`Cl_extend_chi`) and 9.23.7
(`Cl_chi_infty_homeo`), with Proposition 9.16 in chart form. This file is UC7 of the L7-W plan
(the project notes §3, checkpoints UC-F and UC-F′), towards the uniform chart clause
`UniformChartAt` of `lemma923_chart_uniform`.

Claim 9.23.7(a) (`KernelExtension.isOpenEmbedding_toSpaceTime`) makes the image of
`φ_∞ : M' × I' → X^∞` a neighbourhood of `x_∞`, but the parabolic balls it contains have radii
chosen by compactness and continuity in the realization `D`
(`KernelExtension.exists_parabolicBall_subset_image`), which may depend on the subsequence. Here
the radius is explicit. For every realization `D` of **uniform shape** (`Realization.UniformShape`:
the window contains `[t(x_∞) - δu, t(x_∞) + δu]`, `4 (hi - lo)/ρ₀² ≤ A'`, `ρu ≤ ρ₀`, and at every
window time `w` the closed `g'_w`-ball of radius `ρu` about the centre is compact and lies in
`M'`), for every limit map `Φ` and every kernel extension `X` of `Φ`, the two-sided parabolic ball
`P^*(x_∞; ρ)` lies in the image of `φ_∞` for `0 < ρ ≤ centreRadius H δu ρu A'`. The radius
depends only on `H`, `δu`, `ρu`, `A'` and the named universal constants of Proposition 9.16
(`kspeedConst`, `centreConsts`); it does not depend on `D`, `Φ`, `X` or the subsequence.

The **located** form (UC-F′, `KernelExtension.parabolicBall_subset_image_of_uniformShape`) also
places the preimages: every point of `P^*(x_∞; ρ)` is `φ_∞(q, t)` with
`d_{g'_t}(c, q) ≤ centreSpreadConst H A' * ρ` (`c` the centre, `g'_t` the limit metric at the
point's own time) and `|t - t(x_∞)| ≤ ρ²`. The spread constant `centreSpreadConst H A' = 3 C₂`
does not depend on `D`, `Φ`, `X`, the constant of `X` or the subsequence. UC7 is its corollary.

## Proof

Only membership in the image is used, never the value of `φ_∞` (so the frame of `φ_∞` plays no
role):
* `KernelExtension.map_unique` replaces `X` by a kernel extension with the named constant
  `Ca = kspeedConst H A'` (`LimitMap.nonempty_kernelExtension_kspeedConst`, since `A'` bounds
  `4 (hi - lo)/ρ₀²`);
* `φ_∞(x', t(x_∞)) = x_∞` (`KernelExtension.toSpaceTime_center`), and CP-B's
  `KernelExtension.isHCenter_map_of_mem_parabolicBall` at `x'` and `w = t(x_∞)` makes
  `φ_∞(x', t(x_∞) - 4ρ²)` an `H'`-centre of every `z ∈ P^*(x_∞; ρ)`, with
  `H' = centreH H A' = (2 Ca + 1 + 2 √H)²`;
* Claim 9.23.5(b) for `H'`-centres with explicit constants
  (`KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`, with
  `C₂ = extensionCentreConst H' Ca` and `δ₂ = extensionCentreTime H' Ca ρ₀`) gives
  `z = φ_{∞, t(z)}(q)` for some `q ∈ M'`. Its time condition
  `t(z) - (t(x_∞) - 4ρ²) ≤ 5ρ² < δ₂` follows from `ρu ≤ ρ₀` and the monotonicity of `δ₂` in the
  radius (`extensionCentreTime_le_extensionCentreTime`); its ball condition from the compact
  `g'_w`-ball of radius `ρu ≥ 3 C₂ ρ` inside `M'`. Its distance bound
  `d_{g'_{t(z)}}(c, q) ≤ C₂ √(t(z) - t(x_∞) + 4ρ²) ≤ 3 C₂ ρ` is the located form, and
  `|t(z) - t(x_∞)| ≤ ρ²` comes from the parabolic ball.

The time comparison of the limit metrics (`Realization.exists_eventually_limitMetric_comparison`)
and the compactness radius (`Realization.exists_closure_riemannianBallOf_subset_nhds`) of CP-B are
not used: they serve the openness of `φ_∞` at general points, not membership at the centre.

## Main definitions

* `Lemma923Map.centreH H A'`: the concentration constant `(2 kspeedConst H A' + 1 + 2 √H)²` of the
  transported centres.
* `Lemma923Map.centreRadius H δu ρu A'`: the uniform radius of UC7.
* `Lemma923Map.centreSpreadConst H A'`: the spread constant `3 C₂` of the located UC7.
* `Lemma923Map.Realization.UniformShape D δu ρu A'`: the uniform shape of a realization (the
  shape exported by UC1 and UC6, `exists_chartRealization_of_chartFlows_uniformShape`).

## Main results

* `Lemma923Map.limitCentreTime_le_limitCentreTime`,
  `Lemma923Map.extensionCentreTimeOfMem_le_extensionCentreTimeOfMem`,
  `Lemma923Map.extensionCentreTime_le_extensionCentreTime`: the times of Claims 9.23.4(g) and
  9.23.5(b) are monotone in the radius `ρ₀`.
* `Lemma923Map.coe_centreH`, `Lemma923Map.le_centreH`, `Lemma923Map.centreRadius_pos`,
  `Lemma923Map.centreSpreadConst_pos`.
* `Lemma923Map.Realization.UniformShape.mono`: the uniform shape is monotone in its parameters.
* `Lemma923Map.KernelExtension.parabolicBall_subset_image_of_uniformShape`: **UC7, located**
  (UC-F′): `P^*(x_∞; ρ)` lies in the image under `φ_∞` of the pairs `(q, t)` with
  `d_{g'_t}(c, q) ≤ centreSpreadConst H A' * ρ` and `|t - t(x_∞)| ≤ ρ²`.
* `Lemma923Map.KernelExtension.parabolicBall_subset_range_of_uniformShape`: **UC7** (a
  corollary of the located form).

## Labels

UC7 (`KernelExtension.parabolicBall_subset_range_of_uniformShape`) and its located form
(`KernelExtension.parabolicBall_subset_image_of_uniformShape`) are **C given
`UniformShape δu ρu A'`**, on the inherited grounds of Claim 9.23.5 (corrected domain: the open
window `(lo, hi)` and `M' = D.space`), on `MassPos` through `Φ`. UC7 is the first step of the proof
of Claim 9.23.7 (TeX l.5876ff.). The constants, `Realization.UniformShape` and the lemmas are
**P**. There is no K. The universe of `centreH`, `centreRadius` and `centreSpreadConst` occurs only
in their values: write `centreRadius.{u}` and so on (R-AIR15 A1, A5, A6; R-AIR16 F2, A3).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### The times of Claims 9.23.4(g) and 9.23.5(b) are monotone in the radius -/

/-- **The time of Claim 9.23.4(g) is monotone in the radius**: for `0 ≤ ρ ≤ ρ'`,
`limitCentreTime H Ca ρ ≤ limitCentreTime H Ca ρ'`. -/
theorem limitCentreTime_le_limitCentreTime {H : ℝ≥0} {Ca ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ' : ρ ≤ ρ') : limitCentreTime.{u} H Ca ρ ≤ limitCentreTime.{u} H Ca ρ' := by
  have hc' := (centreConsts_pos.{u} (centreStepH H)).1
  have hsq : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ hρ hρρ' 2
  unfold limitCentreTime
  rw [div_pow, div_pow]
  exact min_le_min (mul_le_mul_of_nonneg_left hsq hc'.le)
    (div_le_div_of_nonneg_right hsq (sq_nonneg _))

/-- **The time `δ₁` of Claim 9.23.5(b) from a time of `Q` is monotone in the radius**: for
`0 ≤ ρ ≤ ρ'`, `extensionCentreTimeOfMem H Ca ρ ≤ extensionCentreTimeOfMem H Ca ρ'`. -/
theorem extensionCentreTimeOfMem_le_extensionCentreTimeOfMem {H : ℝ≥0} {Ca ρ ρ' : ℝ}
    (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') :
    extensionCentreTimeOfMem.{u} H Ca ρ ≤ extensionCentreTimeOfMem.{u} H Ca ρ' := by
  have hsq : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ hρ hρρ' 2
  unfold extensionCentreTimeOfMem
  rw [div_pow, div_pow]
  exact min_le_min
    (div_le_div_of_nonneg_right (limitCentreTime_le_limitCentreTime hρ hρρ') (by norm_num))
    (div_le_div_of_nonneg_right hsq (sq_nonneg _))

/-- **The time `δ₂` of Claim 9.23.5(b) is monotone in the radius**: for `0 ≤ ρ ≤ ρ'`,
`extensionCentreTime H Ca ρ ≤ extensionCentreTime H Ca ρ'`. With `ρ = ρu ≤ ρ₀`, the time of
`KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE` for a realization of uniform
shape is at least the σ-independent `extensionCentreTime H Ca ρu`. -/
theorem extensionCentreTime_le_extensionCentreTime {H : ℝ≥0} {Ca ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ' : ρ ≤ ρ') : extensionCentreTime.{u} H Ca ρ ≤ extensionCentreTime.{u} H Ca ρ' :=
  extensionCentreTimeOfMem_le_extensionCentreTimeOfMem hρ hρρ'

/-! ### The uniform constants -/

/-- **The concentration constant of the transported centres** for the named kernel-speed constant
`Ca = kspeedConst H A'`: `centreH H A' = (2 Ca + 1 + 2 √H)²`. For a kernel extension with the
constant `Ca`, the point `φ_∞(p, w - 4ρ²)` is a `centreH H A'`-centre of every point of
`P^*(φ_∞(p, w); ρ)` (`KernelExtension.isHCenter_map_of_mem_parabolicBall`). -/
def centreH (H : ℝ≥0) (A' : ℝ) : ℝ≥0 :=
  Real.toNNReal ((2 * kspeedConst.{u} H A' + 1 + 2 * Real.sqrt H) ^ 2)

/-- The value of `centreH H A'`: `(2 kspeedConst H A' + 1 + 2 √H)²`. -/
theorem coe_centreH (H : ℝ≥0) (A' : ℝ) :
    (centreH.{u} H A' : ℝ) = (2 * kspeedConst.{u} H A' + 1 + 2 * Real.sqrt H) ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

/-- `H ≤ centreH H A'`. -/
theorem le_centreH (H : ℝ≥0) (A' : ℝ) : H ≤ centreH.{u} H A' := by
  have hCa := kspeedConst_pos.{u} H A'
  rw [← NNReal.coe_le_coe, coe_centreH]
  nlinarith [Real.sq_sqrt (NNReal.coe_nonneg H), Real.sqrt_nonneg (H : ℝ)]

/-- **The uniform radius of UC7**:
`min (√(min δu δ₂ / 8)) (ρu / (3 C₂))`, where `C₂ = extensionCentreConst H' Ca` and
`δ₂ = extensionCentreTime H' Ca ρu` are the constants of Claim 9.23.5(b) for `H'`-centres
(`KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`), `H' = centreH H A'` and
`Ca = kspeedConst H A'`. It depends only on `H`, `δu`, `ρu`, `A'` and the named universal
constants of Proposition 9.16. For `0 < ρ ≤ centreRadius H δu ρu A'`: `8ρ² ≤ δu`, `8ρ² ≤ δ₂` and
`3 C₂ ρ ≤ ρu`. -/
def centreRadius (H : ℝ≥0) (δu ρu A' : ℝ) : ℝ :=
  min (Real.sqrt
      (min δu (extensionCentreTime.{u} (centreH.{u} H A') (kspeedConst.{u} H A') ρu) / 8))
    (ρu / (3 * extensionCentreConst.{u} (centreH.{u} H A') (kspeedConst.{u} H A')))

/-- The uniform radius `centreRadius H δu ρu A'` is positive for `δu > 0` and `ρu > 0`. -/
theorem centreRadius_pos {H : ℝ≥0} {δu ρu A' : ℝ} (hδu : 0 < δu) (hρu : 0 < ρu) :
    0 < centreRadius.{u} H δu ρu A' := by
  have hCa := kspeedConst_pos.{u} H A'
  have hC₂ := extensionCentreConst_pos.{u} (H := centreH.{u} H A') hCa.le
  have hδ₂ := extensionCentreTime_pos.{u} (H := centreH.{u} H A') hCa.le hρu
  unfold centreRadius
  exact lt_min (Real.sqrt_pos.2 (div_pos (lt_min hδu hδ₂) (by norm_num)))
    (div_pos hρu (by positivity))

/-- **The spread constant of the located UC7**: `centreSpreadConst H A' = 3 C₂`, where
`C₂ = extensionCentreConst H' Ca` is the constant of Claim 9.23.5(b) for `H'`-centres,
`H' = centreH H A'` and `Ca = kspeedConst H A'`. For `0 < ρ ≤ centreRadius H δu ρu A'`, every
point of `P^*(x_∞; ρ)` is `φ_∞(q, t)` with `d_{g'_t}(c, q) ≤ centreSpreadConst H A' * ρ`
(`KernelExtension.parabolicBall_subset_image_of_uniformShape`). It depends only on `H`, `A'` and
the named universal constants of Proposition 9.16. -/
def centreSpreadConst (H : ℝ≥0) (A' : ℝ) : ℝ :=
  3 * extensionCentreConst.{u} (centreH.{u} H A') (kspeedConst.{u} H A')

/-- The spread constant `centreSpreadConst H A'` is positive. -/
theorem centreSpreadConst_pos (H : ℝ≥0) (A' : ℝ) : 0 < centreSpreadConst.{u} H A' :=
  mul_pos (by norm_num)
    (extensionCentreConst_pos.{u} (H := centreH.{u} H A') (kspeedConst_pos.{u} H A').le)

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-! ### The uniform shape of a realization -/

namespace Realization

/-- **The uniform shape of a realization** (L7-W; the shape exported by UC1 and UC6,
`exists_chartRealization_of_chartFlows_uniformShape`): the window contains
`[t(x_∞) - δu, t(x_∞) + δu]`, the ratio `4 (hi - lo)/ρ₀²` is at most `A'`, `ρu ≤ ρ₀`, and at every
time `w` of the window the closed `g'_w`-ball of radius `ρu` about the centre is compact and lies
in `M'`. -/
structure UniformShape (D : Realization P C J H L τ xInf xs) (δu ρu A' : ℝ) : Prop where
  /-- The window starts at or before `t(x_∞) - δu`. -/
  lo_le : D.lo ≤ (xInf.time : ℝ) - δu
  /-- The window ends at or after `t(x_∞) + δu`. -/
  le_hi : (xInf.time : ℝ) + δu ≤ D.hi
  /-- The ratio `4 (hi - lo)/ρ₀²` of the window to the room is at most `A'`. -/
  ratio_le : 4 * (D.hi - D.lo) / D.ρ₀ ^ 2 ≤ A'
  /-- The radius `ρu` is at most the room `ρ₀`. -/
  radius_le : ρu ≤ D.ρ₀
  /-- At every time `w` of the window, the closed `g'_w`-ball of radius `ρu` about the centre is
  compact and lies in `M'`. -/
  closedBall : ∀ w ∈ Ioo D.lo D.hi,
    IsCompact (riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩ ρu) ∧
      riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩ ρu ⊆ D.space

/-- **The uniform shape is monotone in its parameters**: a realization of uniform shape
`(δu, ρu, A')` has the uniform shape `(δu', ρu', A'')` for `δu' ≤ δu`, `ρu' ≤ ρu` and
`A' ≤ A''` (smaller closed balls are closed subsets of compact sets). -/
theorem UniformShape.mono {D : Realization P C J H L τ xInf xs} {δu ρu A' δu' ρu' A'' : ℝ}
    (h : D.UniformShape δu ρu A') (hδ : δu' ≤ δu) (hρ : ρu' ≤ ρu) (hA : A' ≤ A'') :
    D.UniformShape δu' ρu' A'' where
  lo_le := h.lo_le.trans (by linarith)
  le_hi := le_trans (by linarith) h.le_hi
  ratio_le := h.ratio_le.trans hA
  radius_le := hρ.trans h.radius_le
  closedBall w hw := by
    obtain ⟨hK, hs⟩ := h.closedBall w hw
    have hsub := riemannianClosedBallOf_mono (D.limitMetric w)
      (⟨L.center, L.center_mem⟩ : L.domain) hρ
    exact ⟨hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hsub,
      hsub.trans hs⟩

end Realization

/-! ### UC7 -/

namespace KernelExtension

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **UC7, located (UC-F′): the chart points of a σ-independent parabolic ball about `x_∞` lie in
a σ-independent ball about the centre** (Claims 9.23.5(b) and 9.23.7 at the centre, with explicit
constants). Let `D` be a realization of uniform shape `(δu, ρu, A')`, `Φ` a limit map of `D` and
`X` a kernel extension of `Φ` with any constant. For `0 < ρ ≤ centreRadius H δu ρu A'`, every
point of the two-sided parabolic ball `P^*(x_∞; ρ)` of `X^∞` is `φ_∞(q, t)` for some `q ∈ M'` and
some time `t` of the window with
- `d_{g'_t}(c, q) ≤ centreSpreadConst H A' * ρ` (`c` the centre, `g'_t = D.limitMetric t` the
  limit metric at the point's own time), and
- `|t - t(x_∞)| ≤ ρ²`.

The radius `centreRadius H δu ρu A'` and the spread `centreSpreadConst H A' * ρ` depend only on
`H`, `δu`, `ρu`, `A'` and `ρ`, not on `D`, `Φ`, `X`, `Cs` or the subsequence.

Proof: `map_unique` replaces `X` by a kernel extension `X'` with the named constant
`Ca = kspeedConst H A'`; `φ_∞(x', t(x_∞)) = x_∞`, and `φ_∞(x', t(x_∞) - 4ρ²)` is a
`centreH H A'`-centre of each point of the ball, whose time `t` satisfies `|t - t(x_∞)| ≤ ρ²`
(`isHCenter_map_of_mem_parabolicBall`); Claim 9.23.5(b) for these centres
(`exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`) applies, since the time difference is at
most `5ρ² < δ₂(ρu) ≤ δ₂(ρ₀)` and the ball of radius `C₂ √(5ρ²) ≤ ρu` lies in the compact closed
ball of radius `ρu` inside `M'`; it returns `q` with `d_{g'_t}(c, q) ≤ C₂ √(t - t(x_∞) + 4ρ²)
≤ 3 C₂ ρ`. **C given `UniformShape δu ρu A'`**, on the inherited grounds of Claim 9.23.5
(corrected domain: the open window `(lo, hi)` and `M' = D.space`), on `MassPos` through `Φ`. -/
theorem parabolicBall_subset_image_of_uniformShape (X : KernelExtension Φ Cs) {δu ρu A' : ℝ}
    (hsh : D.UniformShape δu ρu A') {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hρc : (ρ : ℝ) ≤ centreRadius.{u} H δu ρu A')
    (hb : (xInf.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times) :
    (P none).flow.parabolicBall xInf ρ hb ⊆ X.toSpaceTime '' {q : D.space × Ioo D.lo D.hi |
      riemannianEDistOf (D.limitMetric (q.2 : ℝ)) ⟨L.center, L.center_mem⟩ (q.1 : L.domain) ≤
          ENNReal.ofReal (centreSpreadConst.{u} H A' * ρ) ∧
        |(q.2 : ℝ) - xInf.time| ≤ (ρ : ℝ) ^ 2} := by
  -- the kernel extension with the named constant, and Prop 9.16(a) at the chart points
  obtain ⟨X'⟩ := Φ.nonempty_kernelExtension_kspeedConst hsh.ratio_le
  have hW := D.kernelSpeedLE_kspeedConst hsh.ratio_le
  have hCa : 0 < kspeedConst.{u} H A' := kspeedConst_pos _ _
  have hH'coe := coe_centreH.{u} H A'
  have hHH' := le_centreH.{u} H A'
  have hC₂ : 0 < extensionCentreConst.{u} (centreH.{u} H A') (kspeedConst.{u} H A') :=
    extensionCentreConst_pos hCa.le
  have hspread : centreSpreadConst.{u} H A' =
      3 * extensionCentreConst.{u} (centreH.{u} H A') (kspeedConst.{u} H A') := rfl
  unfold centreRadius at hρc
  set Ca := kspeedConst.{u} H A' with hCadef
  set H' := centreH.{u} H A' with hH'def
  set C₂ := extensionCentreConst.{u} H' Ca with hC₂def
  -- the three bounds on `ρ`
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hρsq : (0 : ℝ) < (ρ : ℝ) ^ 2 := by positivity
  have hρ₁ := hρc.trans (min_le_left _ _)
  have hρ₂ := hρc.trans (min_le_right _ _)
  rw [Real.le_sqrt' hρ0, le_div_iff₀ (by norm_num), le_min_iff] at hρ₁
  obtain ⟨hρδu, hρδ₂⟩ := hρ₁
  rw [le_div_iff₀ (by positivity)] at hρ₂
  have hρu : 0 ≤ ρu := le_trans (by positivity) hρ₂
  -- the centre: `φ_∞(x', t(x_∞)) = x_∞`
  have hT := D.time_mem
  have hcen := X'.toSpaceTime_center
  have hsub : ∀ x x' : (P none).flow.SpaceTime, x = x' →
      ∀ (hbx : (x.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times)
        (hbx' : (x'.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times),
        (P none).flow.parabolicBall x ρ hbx ⊆ (P none).flow.parabolicBall x' ρ hbx' := by
    rintro x x' rfl hbx hbx'
    exact subset_rfl
  have hs : (xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2 ∈ Ioo D.lo D.hi :=
    ⟨by linarith [hsh.lo_le], by linarith [hT.2]⟩
  have hH' : (2 * |Ca| + 1 + 2 * Real.sqrt H) ^ 2 ≤ (H' : ℝ) := by
    rw [abs_of_pos hCa]
    exact hH'coe.ge
  rintro ⟨⟨T', hT'I⟩, y₂⟩ hz
  -- `φ_∞(x', t(x_∞) - 4ρ²)` is an `H'`-centre of the point (CP-B)
  obtain ⟨hTlo, hThi, hsT, hcenter⟩ := X'.isHCenter_map_of_mem_parabolicBall _ hT hρ hb hs hH'
    (hsub _ _ hcen.symm hb hb hz)
  have hTlo' : (xInf.time : ℝ) - (ρ : ℝ) ^ 2 ≤ T' := hTlo
  have hThi' : T' ≤ (xInf.time : ℝ) + (ρ : ℝ) ^ 2 := hThi
  have hT'w : T' ∈ Ioo D.lo D.hi :=
    ⟨by linarith [hsh.lo_le], by linarith [hsh.le_hi]⟩
  -- the time condition of Claim 9.23.5(b)
  have hδ₂ := extensionCentreTime_le_extensionCentreTime.{u} (H := H') (Ca := Ca) hρu
    hsh.radius_le
  have hdt : T' - ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2) <
      extensionCentreTime.{u} H' Ca D.ρ₀ := by
    linarith
  -- the ball condition of Claim 9.23.5(b)
  have hsqrt : Real.sqrt (T' - ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2)) ≤ 3 * ρ :=
    (Real.sqrt_le_sqrt (by linarith [show (3 * (ρ : ℝ)) ^ 2 = 9 * (ρ : ℝ) ^ 2 by ring] :
      T' - ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2) ≤ (3 * (ρ : ℝ)) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hspr : C₂ * Real.sqrt (T' - ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2)) ≤
      centreSpreadConst.{u} H A' * ρ := by
    have h := mul_le_mul_of_nonneg_left hsqrt hC₂.le
    rw [hspread]
    linarith
  have hrad : C₂ * Real.sqrt (T' - ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2)) ≤ ρu := by
    have h := mul_le_mul_of_nonneg_left hsqrt hC₂.le
    linarith
  obtain ⟨hK, hKs⟩ := hsh.closedBall _ hs
  have hcl : closure (riemannianBallOf (D.limitMetric ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2))
      (⟨L.center, L.center_mem⟩ : L.domain)
      (C₂ * Real.sqrt (T' - ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2)))) ⊆
      riemannianClosedBallOf (D.limitMetric ((xInf.time : ℝ) - 4 * (ρ : ℝ) ^ 2))
        ⟨L.center, L.center_mem⟩ ρu :=
    (closure_minimal
      (fun q (hq : riemannianEDistOf _ _ q < _) => (le_of_lt hq : riemannianEDistOf _ _ q ≤ _))
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)).trans
      (riemannianClosedBallOf_mono _ _ hrad)
  -- Claim 9.23.5(b) for `H'`-centres with the explicit constants
  obtain ⟨p₂, hp₂, hd⟩ := X'.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE hW hCa hHH' _ hs
    T' hT'w hsT hdt ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩
    (hK.of_isClosed_subset isClosed_closure hcl) (hcl.trans hKs) y₂ hcenter
  exact ⟨(p₂, ⟨T', hT'w⟩), ⟨hd.trans (ENNReal.ofReal_le_ofReal hspr),
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩,
    congrArg (fun z => (⟨⟨T', hT'I⟩, z⟩ : (P none).flow.SpaceTime))
      ((congrFun (X.map_unique X' hT'w) p₂).trans hp₂)⟩

/-- **UC7: a σ-independent parabolic ball about `x_∞` lies in the image of `φ_∞`** (Claims
9.23.5(b) and 9.23.7 at the centre, with explicit constants). Let `D` be a realization of uniform
shape `(δu, ρu, A')`, `Φ` a limit map of `D` and `X` a kernel extension of `Φ` with any constant.
For `0 < ρ ≤ centreRadius H δu ρu A'`, every point of the two-sided parabolic ball `P^*(x_∞; ρ)`
of `X^∞` is `φ_∞(p, t)` for some `p ∈ M'` and some time `t` of the window. The radius depends only
on `H`, `δu`, `ρu`, `A'`, not on `D`, `Φ`, `X` or the subsequence.

Proof: the located form `parabolicBall_subset_image_of_uniformShape` (`map_unique` replaces `X` by
a kernel extension `X'` with the named constant `Ca = kspeedConst H A'`; `φ_∞(x', t(x_∞)) = x_∞`,
and `φ_∞(x', t(x_∞) - 4ρ²)` is a `centreH H A'`-centre of each point of the ball
(`isHCenter_map_of_mem_parabolicBall`); Claim 9.23.5(b) for these centres
(`exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`) applies, since the time difference is at
most `5ρ² < δ₂(ρu) ≤ δ₂(ρ₀)` and the ball of radius `C₂ √(5ρ²) ≤ ρu` lies in the compact closed
ball of radius `ρu` inside `M'`). **C given `UniformShape δu ρu A'`**, on the inherited grounds
of Claim 9.23.5 (corrected domain: the open window `(lo, hi)` and `M' = D.space`), on `MassPos`
through `Φ`. -/
theorem parabolicBall_subset_range_of_uniformShape (X : KernelExtension Φ Cs) {δu ρu A' : ℝ}
    (hsh : D.UniformShape δu ρu A') {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hρc : (ρ : ℝ) ≤ centreRadius.{u} H δu ρu A')
    (hb : (xInf.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times) :
    (P none).flow.parabolicBall xInf ρ hb ⊆ range X.toSpaceTime :=
  (X.parabolicBall_subset_image_of_uniformShape hsh hρ hρc hb).trans (image_subset_range _ _)

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
