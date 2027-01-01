/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarChartSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevPseudolocalFlatBallChildrenProof
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # (SCa-K), (SC-a) and (SC) over the far-point step (FP)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7262–7283 (Claim `Cl_x_pp_no_expansion`, lines
7270–7277 the far limit point); Bamler II (arXiv:2102.07055) Thm 9.31.

* `weakBckwdsDevDist_lt_of_chartControlled`: a chart `Φ : B(0, ρ) → M` whose pulled-back
  time-`s` metric is `≤ (1 + λ)²` times the Euclidean one maps `B(0, ρ)` into
  `B_s(Φ 0, (1 + λ) ρ)` (length of the image of a segment).
* `weakBckwdsDevStaticConeFarImageCurv_of_farPoint`: (SCa-K) ⇐ (FP). By contradiction, as in
  `weakBckwdsDevStaticConeFarChart_of_children` (J174): bad far points along a subsequence; (FP)
  at radius `R = 2 (1 + λ) ρ` and precision `min ε 1` gives a chart `Ψ` with `|Rm| ≤ ε` on its
  image over the slab and image `⊇ B_{s₀}(z, R/2) ⊇ Φ(B(0, ρ))`.
* `weakBckwdsDevStaticConeFarChartCurv_of_farPoint`: (SC-a) ⇐ (FP), with J174's (SCa-C) ⇐ (FP).
* `weakBckwdsDevStaticConeFarFlat_of_farPoint`: (SC) ⇐ (FP), with J172's proved (SC-P).

(FP) itself is split (`weakBckwdsDevStaticConeFarPointLimit_of_children`) over

* **(FP-1)** `WeakBckwdsDevStaticConeFarSliceChartStatement`: a `δ`-controlled chart for the
  single metric `g_{s₀}` at the far point, with image `⊇ B_{s₀}(z, R/2)` (far-point convergence
  `zₖ → z∞ ∈ ℛ_{s₀∞}`, cone radius bound, Thm 9.31 point clause at the slice);
* **(FP-2)** `WeakBckwdsDevStaticConeFarSlabFlatStatement`: on `B_{s₀}(z, R)`, `|Rm|(g_s) ≤ δ`
  and `(1 ∓ δ) g_{s₀}` bounds on `g_s` for all slab times (flat static limit ball, Thm 9.31
  uniform in time).

The rows' static cone limit along `[-131, -1]` is not a Lean object (`L`'s metric window is
local to the slices `tₖ`, J174), so the cut `zₖ → z∞` / "transfer" cannot be stated at the limit
point; it is made row-level, slice versus slab, and both children share the far-point step.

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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Controlled charts map balls into balls -/

/-- **Image of a controlled chart.** If `Φ : B(0, ρ) → M` satisfies the upper bound of
`λ`-control for `g_s`, then `d_s(Φ 0, Φ v) < (1 + λ) ρ` for `v ∈ B(0, ρ)`: the image of the
segment `[0, v]` has `g_s`-length `≤ (1 + λ) |v|`. -/
theorem weakBckwdsDevDist_lt_of_chartControlled {X : ClosedUnitRicciSource.{u} E}
    {s lam ρ : ℝ} (hlam : 0 ≤ lam)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞)
    (hsrc : Φ.source = Metric.ball 0 ρ) (hctl : WideSlabChartControlled X s lam Φ)
    {v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hv : v ∈ Metric.ball 0 ρ) :
    weakBckwdsDevDist X s (Φ 0 : X.data.M) (Φ v : X.data.M) < (1 + lam) * ρ := by
  have hρ : 0 < ρ := Metric.pos_of_mem_ball hv
  have hseg : segment ℝ 0 v ⊆ Φ.source := by
    rw [hsrc]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ).segment_subset
      (Metric.mem_ball_self hρ) hv
  have hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) 1 Φ Φ.source :=
    Φ.contMDiffOn.of_le (by exact_mod_cast le_top)
  have h := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
    (modelChangedMetric (X.data.S.base.metric s)) Φ.open_source hf hseg
    (Λ := (1 + lam) ^ 2) (by positivity) (fun w hw => by
      rw [DifferentialGeometry.Geometry.pullbackMetricCoefficients_apply, sub_zero]
      exact (hctl w (hseg hw) v).2)
  rw [modelChangedMetric_edist, sub_zero, Real.sqrt_sq (by linarith)] at h
  calc weakBckwdsDevDist X s (Φ 0 : X.data.M) (Φ v : X.data.M) ≤ (1 + lam) * ‖v‖ :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) h
    _ < (1 + lam) * ρ := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) (by linarith)

/-! ## (SCa-K), (SC-a) and (SC) over (FP) -/

/-- **(SCa-K) from the far-point step.** If (SCa-K) failed for some `D'`, bad indices would
recur along `L`; along a subsequence of them pick bad far points `(s₀ₖ, zₖ)` with bad charts
`Φₖ`, bad times `sₖ` and bad points `vₖ`. (FP) at radius `R = 2 (1 + λ) ρ` gives, at precision
`min ε 1` and some `k`, a chart `Ψ` with `|Rm|(g_s) ≤ ε` on `Ψ(B(0, R))` for all slab times and
`Ψ(B(0, R)) ⊇ B_{s₀ₖ}(zₖ, R/2)`; the latter contains `Φₖ(vₖ)` by
`weakBckwdsDevDist_lt_of_chartControlled`, contradicting badness at `(sₖ, vₖ)`. -/
theorem weakBckwdsDevStaticConeFarImageCurv_of_farPoint
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarImageCurvStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C ε' hε' lam hlam ρ hρ
  obtain ⟨A₀, hA⟩ := hFP n hdim h2n Y X D ε y U ψ hrows t ht L hL C
    (2 * ((1 + lam) * ρ)) (by positivity)
  refine ⟨A₀, fun D' => ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hbad
  simp only [not_forall, not_le, exists_prop] at hbadφ
  choose s₀ hs₀ z hlo hup hy Φ hsrc h0 hctl s hs v hv hbig using hbadφ
  obtain ⟨φ', -, hconv⟩ := hA D' φ hφ s₀ z hs₀ hlo hup hy
  obtain ⟨k, Ψ, -, -, hΨ, hcap⟩ :=
    (hconv (min ε' 1) (lt_min hε' one_pos) (min_le_right _ _)).exists
  have hd := weakBckwdsDevDist_lt_of_chartControlled hlam.le (Φ (φ' k)) (hsrc (φ' k))
    (hctl (φ' k)) (hv (φ' k))
  rw [h0 (φ' k)] at hd
  obtain ⟨u, hu, hΨu⟩ := hcap (Φ (φ' k) (v (φ' k))) (hd.trans_le (by linarith))
  have hsm := (hΨ (s (φ' k)) (hs (φ' k))).2 u hu
  rw [hΨu] at hsm
  exact (not_le.mpr (hbig (φ' k))) (hsm.trans (min_le_left _ _))

/-- **(SC-a) from the far-point step**: J174's (SCa-C) ⇐ (FP) and (SCa-K) ⇐ (FP) above, glued
by J163's closer. -/
theorem weakBckwdsDevStaticConeFarChartCurv_of_farPoint
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarChartCurvStatement.{u} E :=
  weakBckwdsDevStaticConeFarChartCurv_of_children (weakBckwdsDevStaticConeFarChart_of_farPoint hFP)
    (weakBckwdsDevStaticConeFarImageCurv_of_farPoint hFP)

/-- **(SC) from the far-point step**: (SC-a) ⇐ (FP) above and J172's proved (SC-P), glued by
J152's closer. -/
theorem weakBckwdsDevStaticConeFarFlat_of_farPoint
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_children (weakBckwdsDevStaticConeFarChartCurv_of_farPoint hFP)
    weakBckwdsDevPseudolocalFlatBall

/-! ## (FP) over a slice chart child and a slab flatness child -/

variable (E) in
/-- **Child (FP-1): a controlled chart at the far point, at its own slice** (Bamler III, lines
7186–7199, 7262–7277; Bamler II, Thm 9.31 point clause; J144 fix (2)). Hypotheses as in (FP).
Along a sub-subsequence `φ'`, for every `δ ∈ (0, 1]`, eventually `z = z_{φ' k}` carries a chart
`Ψ : B(0, R) → M`, `Ψ 0 = z`, that is `δ`-controlled for the single metric `g_{s₀}`,
`s₀ = s₀_{φ' k}`, and whose image contains `B_{s₀}(z, R/2)`.

*Why true.* Pass to a sub-subsequence with `𝔽`-convergence of the rows on `[-131, -1]`
(relative to `Tₖ`; Bamler II compactness; `L`'s window covers only the slices `tₖ`, so this is a
new limit) to the static split cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ≥ 2π e^{-Y}` (lines
7186–7199), with `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`. The far-point step (lines 7270–7277): the
kernels `ν_{zₖ, s₀ₖ}` have `W₁`-distance `≤ D' + C(n)` from `ν_x` at earlier times, subconverge,
and concentrate near a point `z∞ ∈ ℛ_{s₀∞}` (variance bound); the point clause of Thm 9.31 gives
`zₖ → z∞` in the correspondence. `∫ d(z∞, ·) dν_{x∞; s₀∞} ≥ A₀` and `|y∞(z∞)| ≤ C` give cone
radius `r(z∞) ≥ A₀ - C - C''(n)`, so for `A₀ ≥ A₀(n, Y, C, R)` the time-`s₀∞` ball
`B(z∞, R + 1)` is Euclidean (injectivity radius `≥ r sin(min(θ, π)/2)`) and relatively compact
in `ℛ_{s₀∞}`. Smooth convergence at the slice (Thm 9.31) makes `Ψₖ = ψₖ ∘ exp_{wₖ}`,
`ψₖ(wₖ) = zₖ`, a chart of precision `→ 0` for `g_{s₀ₖ}`; a `g_{s₀ₖ}`-curve from `zₖ` of length
`< R/2` cannot leave `Ψₖ(B(0, R))`, whose boundary is at distance `≥ (1 - δ) R` from `zₖ`.

*Refute note.* Static flat rows `ℝⁿ`: `A₀ = 0`, `Ψ = z + ·`, `φ' = id`. `δ ≤ 1` as in (FP). -/
def WeakBckwdsDevStaticConeFarSliceChartStatement : Prop :=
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
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ k in atTop,
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∞,
        Ψ.source = Metric.ball 0 R ∧
        Ψ 0 = (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∧
        WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) δ Ψ ∧
        ∀ w : (X (L.subsequence (φ (φ' k)))).data.M,
          weakBckwdsDevDist (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (z (φ' k)) w < R / 2 →
          ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
            Ψ v = (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M)

variable (E) in
/-- **Child (FP-2): far balls are flat and static over the slab** (Bamler III, lines 7186–7199,
7262–7277; Bamler II, Thm 9.31; J144 fix (2)). Hypotheses as in (FP). Along a sub-subsequence
`φ'`, for every `δ > 0`, eventually, at every slab time `s ∈ [T - 131, t]` and every point `w`
with `d_{s₀}(z, w) < R`: `|Rm|(g_s)(w) ≤ δ`, and `(1 - δ) g_{s₀} ≤ g_s ≤ (1 + δ) g_{s₀}` at `w`.

*Why true.* Same sub-subsequence and far-point step as (FP-1): `zₖ → z∞ ∈ ℛ_{s₀∞}` with cone
radius `r(z∞) ≥ A₀ - C - C''(n)`, so for `A₀ ≥ A₀(n, Y, C, R)` the ball `B(z∞, R + 1)` is flat
and relatively compact in `ℛ`, and, the cone being static, its worldlines survive on
`[-131, -1]` with constant flat metric. Smooth convergence on this compact subset of `ℛ`
(Thm 9.31) is uniform over `[-131, -1]` (`t - T ≤ -1`), so `sup |Rm|(g_s) → 0` and
`g_s / g_{s₀} → 1` on `ψₖ(B(z∞, R + 1/2))`, which eventually contains the row ball
`B_{s₀ₖ}(zₖ, R)` (`ψₖ` is almost isometric at the slice). The metric half also follows from the
curvature half by `ricciFlow_pointwise_log_drift` on the slab (regular once `D ≥ 131`, by
`WeakBckwdsRowHyps.regular` and `kernel_start`), with `|Rm| ≤ κ`, `2 n κ · 130 ≤ log(1 + δ)`.

*Refute note.* Static flat rows `ℝⁿ`: `Rm ≡ 0`, `g_s = g_{s₀}`, `A₀ = 0`, `φ' = id`. Only times
`≤ t ≤ T - 1`, so no pseudolocality. -/
def WeakBckwdsDevStaticConeFarSlabFlatStatement : Prop :=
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
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))),
      ∀ w : (X (L.subsequence (φ (φ' k)))).data.M,
        weakBckwdsDevDist (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (z (φ' k)) w < R →
        Real.sqrt (normSq0S ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s) w 4
            ((X (L.subsequence (φ (φ' k)))).data.S.base.rm04 s w)) ≤ δ ∧
        ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - δ) * (modelChangedMetric
              ((X (L.subsequence (φ (φ' k)))).data.S.base.metric (s₀ (φ' k)))).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v ≤
            (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s)).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v ∧
          (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s)).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v ≤
            (1 + δ) * (modelChangedMetric
              ((X (L.subsequence (φ (φ' k)))).data.S.base.metric (s₀ (φ' k)))).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v

/-- `(1 - δ)² ≤ (1 - δ/4)³` and `(1 + δ/4)³ ≤ (1 + δ)²` for `δ ∈ (0, 1]`. -/
theorem farPoint_precision_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 - δ) ^ 2 ≤ (1 - δ / 4) ^ 3 ∧ (1 + δ / 4) ^ 3 ≤ (1 + δ) ^ 2 := by
  have h2 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
  have h3 : δ * δ * δ ≤ δ * δ * 1 := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hδ.le hδ.le)
  constructor <;> nlinarith

/-- **(FP) from (FP-1) and (FP-2).** Take the sub-subsequence of (FP-1) at radius `R` and,
inside it, that of (FP-2) at radius `2R`. At precision `δ/4`, the slice chart `Ψ` of (FP-1) has
image in `B_{s₀}(z, (1 + δ/4) R) ⊆ B_{s₀}(z, 2R)` (`weakBckwdsDevDist_lt_of_chartControlled`),
where (FP-2) gives `|Rm| ≤ δ/4` and `(1 ∓ δ/4) g_{s₀}` bounds on `g_s`; with
`(1 - δ)² ≤ (1 - δ/4)³` and `(1 + δ/4)³ ≤ (1 + δ)²`, `Ψ` is `δ`-controlled for every `g_s`. -/
theorem weakBckwdsDevStaticConeFarPointLimit_of_children
    (h1 : WeakBckwdsDevStaticConeFarSliceChartStatement.{u} E)
    (h2 : WeakBckwdsDevStaticConeFarSlabFlatStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₁, hA₁⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₂, hA₂⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL C (2 * R) (by positivity)
  refine ⟨max A₁ A₂, fun D' φ hφ s₀ z hs₀ hlo hup hy => ?_⟩
  obtain ⟨φ₁, hφ₁, hc₁⟩ := hA₁ D' φ hφ s₀ z hs₀
    (fun k => (le_max_left _ _).trans (hlo k)) hup hy
  obtain ⟨φ₂, hφ₂, hc₂⟩ := hA₂ D' (φ ∘ φ₁) (hφ.comp hφ₁) (fun k => s₀ (φ₁ k))
    (fun k => z (φ₁ k)) (fun k => hs₀ (φ₁ k))
    (fun k => (le_max_right _ _).trans (hlo (φ₁ k))) (fun k => hup (φ₁ k)) (fun k => hy (φ₁ k))
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun δ hδ hδ1 => ?_⟩
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨e1, e2⟩ := farPoint_precision_bounds hδ hδ1
  have hR2 : (1 + δ / 4) * R ≤ 2 * R := by nlinarith
  filter_upwards [hφ₂.tendsto_atTop.eventually (hc₁ (δ / 4) hδ4 (by linarith)), hc₂ (δ / 4) hδ4]
    with k hk1 hk2
  dsimp only [Function.comp_apply] at hk1 hk2 ⊢
  obtain ⟨Ψ, hsrc, h0, hctl, hcap⟩ := hk1
  refine ⟨Ψ, hsrc, h0, fun s hs => ⟨fun x hx v => ?_, fun v hv => ?_⟩, hcap⟩
  · have hd := weakBckwdsDevDist_lt_of_chartControlled hδ4.le Ψ hsrc hctl (hsrc ▸ hx)
    rw [h0] at hd
    obtain ⟨hlo', hhi'⟩ := (hk2 s hs (Ψ x) (hd.trans_le hR2)).2
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) Ψ x v)
    obtain ⟨c1, c2⟩ := hctl x hx v
    have hv0 : 0 ≤ ‖v‖ ^ 2 := by positivity
    constructor
    · calc _ ≤ (1 - δ / 4) ^ 3 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right e1 hv0
        _ = (1 - δ / 4) * ((1 - δ / 4) ^ 2 * ‖v‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by linarith)
        _ ≤ _ := hlo'
    · calc _ ≤ _ := hhi'
        _ ≤ (1 + δ / 4) * ((1 + δ / 4) ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left c2 (by linarith)
        _ = (1 + δ / 4) ^ 3 * ‖v‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 hv0
  · have hd := weakBckwdsDevDist_lt_of_chartControlled hδ4.le Ψ hsrc hctl hv
    rw [h0] at hd
    exact (hk2 s hs (Ψ v) (hd.trans_le hR2)).1.trans (by linarith)

/-- **(SC) over the two far-point children** (FP-1), (FP-2). -/
theorem weakBckwdsDevStaticConeFarFlat_of_farPointChildren
    (h1 : WeakBckwdsDevStaticConeFarSliceChartStatement.{u} E)
    (h2 : WeakBckwdsDevStaticConeFarSlabFlatStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_farPoint
    (weakBckwdsDevStaticConeFarPointLimit_of_children h1 h2)

end RicciFlow.Bamler.Structure
