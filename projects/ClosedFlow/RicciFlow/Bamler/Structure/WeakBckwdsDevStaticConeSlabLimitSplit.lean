/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPointSplit
import RicciFlow.Bamler.Structure.WideSlabChartRecentreProof
import RicciFlow.Geometry.ChartBallCaptureProof

/-! # (FP-1), (FP-2), (FP) and (SC) over the slab-limit input

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (the `𝔽`-limit of the rows is the static split cone) and 7262–7277 (far limit
points, Claim `Cl_x_pp_no_expansion`); Bamler II (arXiv:2102.07055) compactness
(Cor 7.5, Thm 7.6) and Thm 9.31 (smooth convergence on `ℛ`, point clause).

J185 reduced (SC) to two row-level children (FP-1) `WeakBckwdsDevStaticConeFarSliceChartStatement`
and (FP-2) `WeakBckwdsDevStaticConeFarSlabFlatStatement`; both need an `𝔽`-limit of the rows on
the slab `[T - 131, t]`, which the cone limit `L` (metric window local to the slices `tₖ`) does not
provide. No existing compactness Prop fits: `bamComp_thm_9_21_subseq_Statement` and
`NoncollapsedFLimitCompactnessStatement` are stated for metric-flow pairs and
`ClosedPointedRicciSequence`, with no bridge from `ClosedUnitRicciSource` rows and
`weakBckwdsDevDist`; `ForwardWindowCompactnessStatementGen` and `RowShellCompactnessStatementGen`
concern other windows. So the limit enters here as ONE named input:

* **Input** `WeakBckwdsDevSlabLimitStatement` (Bamler II compactness and Thm 9.31, read at the
  far points of the static split cone limit): along a sub-subsequence, far points `zₖ` sit in
  charts `χₖ : B(0, 4R) → M`, `χₖ(wₖ) = zₖ`, `wₖ → 0`, that are `ηₖ`-controlled with
  `|Rm| ≤ ηₖ` for every slab metric `g_s`, `ηₖ → 0`.

Proved here, with no further child:

* `weakBckwdsDevSlabChart_capture`: a `η`-controlled chart (`η ≤ 1/4`) on `B(0, ρ)` captures
  the `g_s`-ball of radius `(3/4) L` about its centre in `Ψ(B(0, L))`, `L < ρ`.
* `weakBckwdsDevStaticConeFarSliceChart_of_slabLimit`: (FP-1) ⇐ input (re-centre `χₖ` at `wₖ`).
* `weakBckwdsDevStaticConeFarSlabFlat_of_slabLimit`: (FP-2) ⇐ input (capture of
  `B_{s₀}(zₖ, R)`; the metric half from the two-sided chart bounds at `s` and `s₀`).
* `weakBckwdsDevStaticConeFarPointLimit_of_slabLimit`,
  `weakBckwdsDevStaticConeFarFlat_of_slabLimit`: (FP) and (SC) ⇐ input, through J185's closers.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D-K), (D),
(K1), (K1-a), (SC) or (FX) is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The slab-limit input -/

variable (E) in
/-- **Input (Bamler II): the slab limit at far points** (Bamler II, arXiv:2102.07055,
compactness Cor 7.5 / Thm 7.6 and Thm 9.31; Bamler III, lines 7186–7199 and 7270–7277).
Hypotheses as in (FP). Along a sub-subsequence `φ'` there are charts `χₖ : B(0, 4R) → M`, points
`wₖ → 0` with `χₖ(wₖ) = zₖ`, and `ηₖ → 0` such that, eventually, `χₖ` is `ηₖ`-controlled and
`|Rm|(g_s) ≤ ηₖ` on `χₖ(B(0, 4R))` for every slab time `s ∈ [T - 131, t]`.

*Why true.* Bamler II compactness: the rows (closed, `𝒩 ≥ -Y`, defined on `[T - D, T]`,
`D → ∞`) subconverge on compact time-intervals of `(-∞, 0]` (relative to `Tₖ`) to an
`H_n`-concentrated, future continuous metric flow `𝒳 = ℛ ∪ 𝒮`. By lines 7186–7199 (the rows are
`εₖ`-static, `εₖ`-selfsimilar and strongly split, `εₖ → 0`; J117
`weakBckwdsDevSlabRowsAlmostStatic`)
`ℛ = (C(S¹_θ) × ℝⁿ⁻²) × ℝ₋` is static, `θ ≥ 2π e^{-Y}`. Pass to `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`.
The kernels `ν_{zₖ, s₀ₖ}` have `W₁`-distance `≤ D' + C(n)` from `ν_x` at earlier times, so they
subconverge and concentrate near `z∞ ∈ ℛ_{s₀∞}`; the point clause of Thm 9.31 gives `zₖ → z∞`.
`∫ d(z∞, ·) dν_{x∞; s₀∞} ≥ A₀` and `|y∞(z∞)| ≤ C` give cone radius
`r(z∞) ≥ A₀ - C - C''(n)`, so for `A₀ ≥ A₀(n, Y, C, R)` the ball `B(z∞, 4R + 1)` is Euclidean and
relatively compact in `ℛ`, with static worldlines on `[-131, -1]`. Thm 9.31 makes the
time-preserving maps `ψₖ` converge smoothly on the compact set `B̄(z∞, 4R + 1/2) × [-131, s∞]`
(`s∞ = lim (tₖ - Tₖ) ≤ -1`), `ψₖ^* ∂_t → ∂_t`; so `χₖ = ψₖ(exp_{z∞}(·), s₀∞)` read at every slab
time has `χₖ^* g_s → δ` in `C²` uniformly in `s`, hence `ηₖ → 0`, and `zₖ = χₖ(wₖ)`, `wₖ → 0`.

*Scope.* Besides Bamler II this input carries the Bamler III identification of the slab limit
(static split cone, lines 7186–7199) and the far-point capture (lines 7270–7277); separating
those needs a Lean slab-limit object (a sibling of `SplitConeLimitGen` whose metric window covers
the slab), which does not exist yet.

*Refute note.* Static flat rows `ℝⁿ`: `χₖ = zₖ + ·`, `wₖ = 0`, `ηₖ = 0`, `A₀ = 0`. -/
def WeakBckwdsDevSlabLimitStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (φ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (φ k))).time - 131) (t (L.subsequence (φ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (φ k)) j (s₀ k) (z k)| ≤ C) →
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧
    ∃ (χ : ∀ k, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∞)
      (w : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (η : ℕ → ℝ),
      Tendsto w atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        (χ k).source = Metric.ball 0 (4 * R) ∧
        χ k (w k) = (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))),
          WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) s (η k) (χ k) ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R),
            Real.sqrt (normSq0S ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s) (χ k v) 4
              ((X (L.subsequence (φ (φ' k)))).data.S.base.rm04 s (χ k v))) ≤ η k

/-! ## Capture by a controlled chart -/

/-- **Capture.** An `η`-controlled chart (`0 ≤ η ≤ 1/4`) `Ψ : B(0, ρ) → M` with `Ψ 0 = z` maps
`B(0, L)`, `0 ≤ L < ρ`, onto a set containing `B_s(z, (3/4) L)`: the pulled-back metric is
`≥ (3/4)² δ` on `B̄(0, L)` (`riemannianBallOf_subset_image_ball_of_buffered`, `λ = 1/4`). -/
theorem weakBckwdsDevSlabChart_capture {X : ClosedUnitRicciSource.{u} E} {s η ρ L : ℝ}
    (hη : η ≤ 1 / 4) (hL : 0 ≤ L) (hLρ : L < ρ)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞)
    (hsrc : Ψ.source = Metric.ball 0 ρ) (hctl : WideSlabChartControlled X s η Ψ)
    {z w : X.data.M} (h0 : Ψ 0 = (z : ModelChanged E X.data.M))
    (hw : weakBckwdsDevDist X s z w < 3 / 4 * L) :
    ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) L,
      Ψ v = (w : ModelChanged E X.data.M) := by
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 L) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ hL]
    exact isCompact_closedBall _ _
  have hsrcL : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 L ⊆ Ψ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ hL, hsrc]
    exact Metric.closedBall_subset_ball hLρ
  have hlower : ∀ x ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 L,
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) x,
      (1 - 1 / 4) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner x v v ≤
        (modelChangedMetric (X.data.S.base.metric s)).inner (Ψ x)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Ψ x v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Ψ x v) := by
    intro x hx v
    have h := (hctl x (hsrcL hx) v).1
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner x v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    have hm : (1 - 1 / 4 : ℝ) ^ 2 ≤ (1 - η) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans h
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric (X.data.S.base.metric s)) Ψ 0 (L := L) (lam := 1 / 4)
    (by norm_num) hcpt hsrcL hlower
  have hfin : riemannianEDistOf (X.data.S.base.metric s) z w ≠ ⊤ :=
    DifferentialGeometry.riemannianEDistOf_ne_top _ _ _
  have hd0 : 0 ≤ weakBckwdsDevDist X s z w := ENNReal.toReal_nonneg
  have hpos : 0 < (1 - 1 / 4 : ℝ) * L := by linarith
  have hw' : (w : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric s)) (Ψ 0) ((1 - 1 / 4) * L) := by
    rw [h0]
    have hed := modelChangedMetric_edist (X.data.S.base.metric s)
      (z : ModelChanged E X.data.M) (w : ModelChanged E X.data.M)
    have hlt : riemannianEDistOf (X.data.S.base.metric s) z w <
        ENNReal.ofReal ((1 - 1 / 4) * L) := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hpos]
      have h34 : (1 - 1 / 4 : ℝ) * L = 3 / 4 * L := by ring
      rw [h34]
      exact hw
    exact hed.trans_lt hlt
  obtain ⟨x, hx, hxw⟩ := hb hw'
  rw [riemannianBallOf_euclideanMetric] at hx
  exact ⟨x, hx, hxw⟩

/-! ## (FP-1) and (FP-2) over the input -/

/-- **(FP-1) from the slab-limit input.** At precision `δ ∈ (0, 1]`, once `‖wₖ‖ < R` and
`ηₖ < min (δ/2) (1/4)`, `Ψ = χₖ(· + wₖ)` on `B(0, R)` has `Ψ 0 = zₖ`, is `δ`-controlled for
`g_{s₀}`, and captures `B_{s₀}(zₖ, R/2) = B_{s₀}(zₖ, (3/4)(2R/3))`. -/
theorem weakBckwdsDevStaticConeFarSliceChart_of_slabLimit
    (hI : WeakBckwdsDevSlabLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarSliceChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := hI n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' φ hφ s₀ z hs₀ hlo hup hy => ?_⟩
  obtain ⟨φ', hφ', χ, w, η, hw, hη, hev⟩ := hA D' φ hφ s₀ z hs₀ hlo hup hy
  refine ⟨φ', hφ', fun δ hδ hδ1 => ?_⟩
  have hwR : ∀ᶠ k in atTop, ‖w k‖ < R :=
    (tendsto_norm_zero.comp hw).eventually (gt_mem_nhds hR)
  have hηs : ∀ᶠ k in atTop, η k < min (δ / 2) (1 / 4) :=
    hη.eventually (gt_mem_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [hev, hwR, hηs] with k hk hwk hηk
  obtain ⟨hsrc, hzk, hctl⟩ := hk
  have hη2 : η k < δ / 2 := hηk.trans_le (min_le_left _ _)
  have hη4 : η k < 1 / 4 := hηk.trans_le (min_le_right _ _)
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      x + w k ∈ (χ k).source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + w k‖ ≤ ‖x‖ + ‖w k‖ := norm_add_le _ _
      _ < 4 * R := by linarith
  have hsrc' := wideSlabRecentredChart_source (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball hsub
  have hw4 : w k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R) := by
    rw [mem_ball_zero_iff]
    linarith
  have hη0 : 0 ≤ η k :=
    (Real.sqrt_nonneg _).trans ((hctl (s₀ (φ' k)) (hs₀ (φ' k))).2 (w k) hw4)
  have hctlΨ : WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (η k)
      (wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball) := by
    intro x hx v
    rw [hsrc'] at hx
    rw [wideSlabRecentredChart_mfderiv (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball (hsub x hx)]
    exact (hctl (s₀ (φ' k)) (hs₀ (φ' k))).1 (x + w k) (hsub x hx) v
  have h0 : wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball 0 =
      (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) := by
    rw [wideSlabRecentredChart_apply, zero_add, hzk]
  refine ⟨wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball, hsrc', h0,
    hctlΨ.mono hη0 (by linarith) hδ1, fun w' hw' => ?_⟩
  obtain ⟨v, hv, hvw⟩ := weakBckwdsDevSlabChart_capture (L := 2 * R / 3) hη4.le
    (by positivity) (by linarith) _ hsrc' hctlΨ h0
    (by linarith : weakBckwdsDevDist _ (s₀ (φ' k)) (z (φ' k)) w' < 3 / 4 * (2 * R / 3))
  exact ⟨v, Metric.ball_subset_ball (by linarith) hv, hvw⟩

/-- `(1 + η)² ≤ (1 + δ)(1 - η)²` and `(1 - δ)(1 + η)² ≤ (1 - η)²` for `0 ≤ η ≤ min δ 1 / 8`. -/
theorem slabLimit_precision_bounds {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 ≤ η) (hηδ : η ≤ δ / 8)
    (hη1 : η ≤ 1 / 8) :
    (1 + η) ^ 2 ≤ (1 + δ) * (1 - η) ^ 2 ∧ (1 - δ) * (1 + η) ^ 2 ≤ (1 - η) ^ 2 := by
  have h1 : η * δ ≤ 1 / 8 * δ := mul_le_mul_of_nonneg_right hη1 hδ.le
  have h2 : 0 ≤ η ^ 2 * δ := by positivity
  have h3 : η * η ≤ 1 / 8 * η := mul_le_mul_of_nonneg_right hη1 hη0
  constructor <;> nlinarith

/-- **(FP-2) from the slab-limit input.** Once `‖wₖ‖ < R` and `ηₖ < min (δ/8) (1/8)`,
`Ψ = χₖ(· + wₖ)` on `B(0, 2R)` captures `B_{s₀}(zₖ, R) = B_{s₀}(zₖ, (3/4)(4R/3))`; a point
`χₖ(x)` of it has `|Rm|(g_s) ≤ ηₖ ≤ δ`, and every tangent vector there is `dχₖ(u)`, so
`(1 - ηₖ)² |u|² ≤ g_s, g_{s₀} ≤ (1 + ηₖ)² |u|²` give the two metric bounds. -/
theorem weakBckwdsDevStaticConeFarSlabFlat_of_slabLimit
    (hI : WeakBckwdsDevSlabLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarSlabFlatStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := hI n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' φ hφ s₀ z hs₀ hlo hup hy => ?_⟩
  obtain ⟨φ', hφ', χ, w, η, hw, hη, hev⟩ := hA D' φ hφ s₀ z hs₀ hlo hup hy
  refine ⟨φ', hφ', fun δ hδ => ?_⟩
  have hwR : ∀ᶠ k in atTop, ‖w k‖ < R :=
    (tendsto_norm_zero.comp hw).eventually (gt_mem_nhds hR)
  have hηs : ∀ᶠ k in atTop, η k < min (δ / 8) (1 / 8) :=
    hη.eventually (gt_mem_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [hev, hwR, hηs] with k hk hwk hηk
  obtain ⟨hsrc, hzk, hctl⟩ := hk
  have hη8 : η k ≤ δ / 8 := (hηk.trans_le (min_le_left _ _)).le
  have hη18 : η k ≤ 1 / 8 := (hηk.trans_le (min_le_right _ _)).le
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * R),
      x + w k ∈ (χ k).source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + w k‖ ≤ ‖x‖ + ‖w k‖ := norm_add_le _ _
      _ < 4 * R := by linarith
  have hsrc' :=
    wideSlabRecentredChart_source (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball hsub
  have hw4 : w k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R) := by
    rw [mem_ball_zero_iff]
    linarith
  have hη0 : 0 ≤ η k :=
    (Real.sqrt_nonneg _).trans ((hctl (s₀ (φ' k)) (hs₀ (φ' k))).2 (w k) hw4)
  have hctlΨ : WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (η k)
      (wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball) := by
    intro x hx v
    rw [hsrc'] at hx
    rw [wideSlabRecentredChart_mfderiv (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball
      (hsub x hx)]
    exact (hctl (s₀ (φ' k)) (hs₀ (φ' k))).1 (x + w k) (hsub x hx) v
  have h0 : wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball 0 =
      (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) := by
    rw [wideSlabRecentredChart_apply, zero_add, hzk]
  intro s hs w' hw'
  obtain ⟨x, hx, hxw⟩ := weakBckwdsDevSlabChart_capture (L := 4 * R / 3) (by linarith)
    (by positivity) (by linarith) _ hsrc' hctlΨ h0
    (by linarith : weakBckwdsDevDist _ (s₀ (φ' k)) (z (φ' k)) w' < 3 / 4 * (4 * R / 3))
  have hx2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * R) :=
    Metric.ball_subset_ball (by linarith) hx
  have hxs := hsub x hx2
  have hq : χ k (x + w k) =
      (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) := hxw
  have hx4 : x + w k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R) :=
    hsrc ▸ hxs
  refine ⟨?_, fun v => ?_⟩
  · have hc := (hctl s hs).2 (x + w k) hx4
    rw [hq] at hc
    exact hc.trans (by linarith)
  · have htgt : (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∈ (χ k).target :=
      hq ▸ (χ k).map_source' hxs
    have hsymm : (χ k).symm
        (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) = x + w k := by
      rw [← hq]
      exact (χ k).left_inv' hxs
    set u := mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) (χ k).symm
      (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v with hu
    have hinv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (χ k) (x + w k) u = v := by
      have h := RicciFlow.Geometry.mfderiv_apply_mfderiv_symm_apply (χ k) htgt v
      rw [hsymm] at h
      exact h
    have key : ∀ r : ℝ,
        (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric r)).inner
          (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v =
        (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric r)).inner
          (χ k (x + w k))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) (χ k) (x + w k) u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) (χ k) (x + w k) u) := by
      intro r
      rw [hinv, hq]
    obtain ⟨a1, a2⟩ := (hctl s hs).1 (x + w k) hxs u
    obtain ⟨b1, b2⟩ := (hctl (s₀ (φ' k)) (hs₀ (φ' k))).1 (x + w k) hxs u
    obtain ⟨e1, e2⟩ := slabLimit_precision_bounds hδ hη0 hη8 hη18
    have hN0 : 0 ≤ ‖u‖ ^ 2 := by positivity
    have hlo0 : 0 ≤ (1 - η k) ^ 2 * ‖u‖ ^ 2 := by positivity
    rw [key s, key (s₀ (φ' k))]
    constructor
    · rcases le_or_gt 1 δ with h1 | h1
      · exact (mul_le_mul_of_nonneg_right (show 1 - δ ≤ 0 by linarith) (hlo0.trans b1)).trans
          (by rw [zero_mul]; exact hlo0.trans a1)
      · calc _ ≤ (1 - δ) * ((1 + η k) ^ 2 * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left b2 (by linarith)
          _ = ((1 - δ) * (1 + η k) ^ 2) * ‖u‖ ^ 2 := by ring
          _ ≤ (1 - η k) ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right e2 hN0
          _ ≤ _ := a1
    · calc _ ≤ (1 + η k) ^ 2 * ‖u‖ ^ 2 := a2
        _ ≤ ((1 + δ) * (1 - η k) ^ 2) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right e1 hN0
        _ = (1 + δ) * ((1 - η k) ^ 2 * ‖u‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by linarith)

/-! ## (FP) and (SC) over the input -/

/-- **(FP) from the slab-limit input**, through J185's closer. -/
theorem weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
    (hI : WeakBckwdsDevSlabLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E :=
  weakBckwdsDevStaticConeFarPointLimit_of_children
    (weakBckwdsDevStaticConeFarSliceChart_of_slabLimit hI)
    (weakBckwdsDevStaticConeFarSlabFlat_of_slabLimit hI)

/-- **(SC) from the slab-limit input**, through J185's closer. -/
theorem weakBckwdsDevStaticConeFarFlat_of_slabLimit
    (hI : WeakBckwdsDevSlabLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_farPointChildren
    (weakBckwdsDevStaticConeFarSliceChart_of_slabLimit hI)
    (weakBckwdsDevStaticConeFarSlabFlat_of_slabLimit hI)

end RicciFlow.Bamler.Structure
