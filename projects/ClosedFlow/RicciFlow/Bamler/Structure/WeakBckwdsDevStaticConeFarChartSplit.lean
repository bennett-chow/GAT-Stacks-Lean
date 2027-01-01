/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarChartCurvSplit

/-! # (SCa-C) over the far-point step and chart rescaling

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit, cone angle `θ ≥ 2π e^{-Y}`), 7262–7283
(Claim `Cl_x_pp_no_expansion`, lines 7270–7277 the far limit point); Bamler II
(arXiv:2102.07055) Thm 9.31 (smooth convergence on the regular part, point clause).

`WeakBckwdsDevStaticConeFarChartStatement` (SCa-C) is closed over

* **(FP)** `WeakBckwdsDevStaticConeFarPointLimitStatement`, the far-point step shared with
  (SCa-K): along any subsequence of `L`, far row points `(s₀ₖ, zₖ)` have a sub-subsequence on
  which they carry charts `B(0, R) → M`, centred at `zₖ`, whose precision tends to `0` uniformly
  over the slab, with small curvature on the image and containing `B_{s₀ₖ}(zₖ, R/2)`;
* **(RS)** `WideSlabChartRescaleStatement`: `v ↦ Ψ(λ v)` on `B(0, ρ)` is a chart, and it scales
  the control band of `Ψ` on `B(0, λρ)` by `λ²`. PROVED here (`wideSlabChartRescale`), so
  `weakBckwdsDevStaticConeFarChart_of_farPoint` closes (SCa-C) over (FP) alone.

The static split limit `L` carries only the slices `tᵢ` (its metric window is local in time),
so there is no slab-limit type for these rows; (FP) is therefore stated in its row-level form,
with the limit (`zₖ → z∞ ∈ ℛ`, `r(z∞) ≥ A₀ - C - C''(n)`) in its proof.

The closer argues by contradiction: bad indices along `L` give a subsequence of bad far points;
(FP) gives a precision-`δ` chart on `B(0, λρ)` at one of them, and (RS) with
`(λ, δ) = (1, η)` for `η ≤ 1`, `(η, 1/η)` for `η > 1` makes it `η`-controlled on `B(0, ρ)`
(the band `[(η - 1)², (η + 1)²]` misses `1` for `η ≥ 2`, which is why the chart is rescaled).

Neither child uses `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S), (D-K) or (K1-a).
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

/-! ## The children -/

variable (E) in
/-- **Child (FP): the far-point step** (Bamler III, lines 7186–7199, 7262–7277; Bamler II,
Thm 9.31; J144 fix (2)). For a row-maximal cone limit `L`, every `C` and `R > 0` there is `A₀`
such that for every `D'`, every subsequence `φ` of `L` and far row points `(s₀ₖ, zₖ)` along it
(`s₀ₖ ∈ [T - 131, t]`, `A₀ ≤ ∫ d_{s₀ₖ}(zₖ, ·) dν_{x, T; s₀ₖ} ≤ D'`, `|yⱼ(s₀ₖ, zₖ)| ≤ C`) there
is a sub-subsequence `φ'` such that for every `δ ∈ (0, 1]`, eventually, `z_{φ' k}` carries a
chart `Ψ : B(0, R) → M`, `Ψ 0 = z`, that is `δ`-controlled for every `g_s`,
`s ∈ [T - 131, t]`, with `|Rm|(g_s) ≤ δ` on `Ψ(B(0, R))`, and with
`B_{s₀}(z, R/2) ⊆ Ψ(B(0, R))`.

*Why true.* Pass to a sub-subsequence with `𝔽`-convergence of the rows on `[-131, -1]`
(relative to `Tₖ`; Bamler II compactness; `L`'s window covers only the slices `tₖ`, so this is
a new limit) to the static split cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ≥ 2π e^{-Y}`
(lines 7186–7199: the rows are `εₖ`-selfsimilar, `εₖ`-static and strongly split, `εₖ → 0`),
with `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`. The kernels `ν_{zₖ, s₀ₖ}` have `W₁`-distance
`≤ D' + C(n)` from `ν_x` at earlier times, subconverge, and concentrate near a point
`z∞ ∈ ℛ_{s₀∞}` (variance bound); the point clause of Thm 9.31 gives `zₖ → z∞` in the
correspondence (lines 7270–7277). Then `∫ d(z∞, ·) dν_{x∞; s₀∞} ≥ A₀` and `|y∞(z∞)| ≤ C` give
cone radius `r(z∞) ≥ A₀ - C - C''(n)`, so for `A₀ ≥ A₀(n, Y, C, R)` the ball `B(z∞, R + 1)` is
Euclidean (injectivity radius `≥ r sin(min(θ, π)/2)`), relatively compact in `ℛ` and static on
`[-131, -1]`. Smooth convergence on it, uniform in time (Thm 9.31), makes
`Ψₖ = ψₖ ∘ exp_{wₖ}`, `ψₖ(wₖ) = zₖ`, a chart whose metric precision and `|Rm|` tend to `0`
uniformly over the slab (`t - T ≤ -1`); and a `g_{s₀}`-curve from `zₖ` of length `< R/2`
cannot leave `Ψₖ(B(0, R))`, whose boundary is at distance `≥ (1 - δ) R` from `zₖ`.

*Refute note.* Static flat rows `ℝⁿ`: `A₀ = 0`, `Ψ = z + ·`, `φ' = id`. The range `δ ≤ 1` is
needed: for `δ ≥ 2` the band `[(δ - 1)², (δ + 1)²]` misses `1`, so a nearly isometric chart is
not `δ`-controlled. -/
def WeakBckwdsDevStaticConeFarPointLimitStatement : Prop :=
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
        (∀ s ∈ Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))),
          WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) s δ Ψ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
            Real.sqrt (normSq0S ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s) (Ψ v) 4
              ((X (L.subsequence (φ (φ' k)))).data.S.base.rm04 s (Ψ v))) ≤ δ) ∧
        ∀ w : (X (L.subsequence (φ (φ' k)))).data.M,
          weakBckwdsDevDist (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (z (φ' k)) w < R / 2 →
          ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
            Ψ v = (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M)

variable (E) in
/-- **Child (RS): rescaling a controlled chart.** If `Ψ : B(0, λρ) → M` is `δ`-controlled for
every `g_s`, `s ∈ S`, then `Φ(v) = Ψ(λ v)` is a chart on `B(0, ρ)` with `Φ 0 = Ψ 0` and
`λ²(1 - δ)² |v|² ≤ g_s(dΦ v, dΦ v) ≤ λ²(1 + δ)² |v|²` for `s ∈ S`.

*Why true.* `v ↦ λ v` is a linear diffeomorphism of `B(0, ρ)` onto `B(0, λρ) = Ψ.source`;
compose it with `Ψ` (target `Ψ.target`). By the chain rule `dΦ_w v = dΨ_{λ w}(λ v)`, so
`g_s(dΦ v, dΦ v) = λ² g_s(dΨ v, dΨ v)`.

*Refute note.* `λ = 1`: `Φ = Ψ`. Generic manifold fact; no Ricci flow input. -/
def WideSlabChartRescaleStatement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (S : Set ℝ) (lam ρ δ : ℝ), 0 < lam → 0 < ρ →
  ∀ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Ψ.source = Metric.ball 0 (lam * ρ) → (∀ s ∈ S, WideSlabChartControlled X s δ Ψ) →
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E X.data.M) ∞,
      Φ.source = Metric.ball 0 ρ ∧ Φ 0 = Ψ 0 ∧
      ∀ s ∈ S, ∀ w ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        (lam * (1 - δ)) ^ 2 * ‖v‖ ^ 2 ≤
          (modelChangedMetric (X.data.S.base.metric s)).inner (Φ w)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v) ∧
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ w)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v) ≤ (lam * (1 + δ)) ^ 2 * ‖v‖ ^ 2

/-! ## (RS) is proved -/

/-- **(RS) proved.** `Φ` is the dilation `v ↦ λ v` followed by `Ψ`; the chain rule gives
`dΦ_w v = dΨ_{λ w}(λ v)`. -/
theorem wideSlabChartRescale : WideSlabChartRescaleStatement.{u} E := by
  intro X S lam ρ δ hlam hρ Ψ hsrc hctl
  let Dl : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) lam
      hlam.ne').toContinuousLinearEquiv.toDiffeomorph
  let Φ := Dl.toPartialDiffeomorph.trans Ψ
  have hΦ : ∀ v, Φ v = Ψ (lam • v) := fun v => rfl
  have hmem : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ ↔
        lam • v ∈ Ψ.source := by
    intro v
    rw [hsrc, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hlam.le]
    exact ⟨fun h => mul_lt_mul_of_pos_left h hlam, fun h => lt_of_mul_lt_mul_left h hlam.le⟩
  have hΦsrc : Φ.source = Metric.ball 0 ρ := by
    ext v
    change (v ∈ (univ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ∧
      lam • v ∈ Ψ.source) ↔ _
    exact ⟨fun h => (hmem v).2 h.2, fun h => ⟨mem_univ _, (hmem v).1 h⟩⟩
  refine ⟨Φ, hΦsrc, by rw [hΦ, smul_zero], fun s hs w hw v => ?_⟩
  have hmw : lam • w ∈ Ψ.source := (hmem w).1 (hΦsrc ▸ hw)
  have hΨm := (Ψ.mdifferentiableAt (by simp) hmw).hasMFDerivAt
  have hDm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => lam • w) w
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id w).const_smul lam)
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) Φ w v = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) Ψ (lam • w) (lam • v) := by
    rw [show (Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ModelChanged E X.data.M) =
      (Ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ModelChanged E X.data.M) ∘
        (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => lam • w) from rfl,
      (hΨm.comp w hDm).mfderiv]
    rfl
  rw [hmf, hΦ]
  obtain ⟨h1, h2⟩ := hctl s hs (lam • w) hmw (lam • v)
  rw [norm_smul, Real.norm_of_nonneg hlam.le] at h1 h2
  constructor
  · calc (lam * (1 - δ)) ^ 2 * ‖v‖ ^ 2 = (1 - δ) ^ 2 * (lam * ‖v‖) ^ 2 := by ring
      _ ≤ _ := h1
  · calc _ ≤ (1 + δ) ^ 2 * (lam * ‖v‖) ^ 2 := h2
      _ = (lam * (1 + δ)) ^ 2 * ‖v‖ ^ 2 := by ring

/-! ## The closer -/

/-- The scale and precision used by the closer: `(1, η)` for `η ≤ 1`, `(η, 1/η)` for `η > 1`;
in both cases `λ(1 - δ) = |1 - η|` and `λ(1 + δ) = 1 + η`. -/
theorem exists_wideSlabRescaleParams {η : ℝ} (hη : 0 < η) :
    ∃ lam δ : ℝ, 0 < lam ∧ 0 < δ ∧ δ ≤ 1 ∧ (1 - η) ^ 2 ≤ (lam * (1 - δ)) ^ 2 ∧
      (lam * (1 + δ)) ^ 2 ≤ (1 + η) ^ 2 := by
  rcases le_or_gt η 1 with h | h
  · exact ⟨1, η, one_pos, hη, h, by rw [one_mul], by rw [one_mul]⟩
  · refine ⟨η, 1 / η, hη, by positivity, (div_le_one hη).2 h.le, le_of_eq ?_, le_of_eq ?_⟩
    · rw [mul_sub, mul_one, mul_one_div_cancel hη.ne']
      ring
    · rw [mul_add, mul_one, mul_one_div_cancel hη.ne']
      ring

/-- **(SCa-C) from the far-point step and chart rescaling.** If (SCa-C) failed for some `D'`,
bad indices would recur along `L`; along a subsequence of them pick bad far points, apply (FP) at
radius `λρ` and precision `δ`, and rescale the resulting chart by (RS): it is `η`-controlled on
`B(0, ρ)` over the slab, contradicting badness. -/
theorem weakBckwdsDevStaticConeFarChart_of_children
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E)
    (hRS : WideSlabChartRescaleStatement.{u} E) :
    WeakBckwdsDevStaticConeFarChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨lam, δ, hlam, hδ, hδ1, hlo, hhi⟩ := exists_wideSlabRescaleParams hη
  obtain ⟨A₀, hA⟩ :=
    hFP n hdim h2n Y X D ε y U ψ hrows t ht L hL C (lam * ρ) (mul_pos hlam hρ)
  refine ⟨A₀, fun D' => ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hbad
  simp only [not_forall, not_exists, not_and] at hbadφ
  choose s₀ hs₀ z hlo' hup hy hno using hbadφ
  obtain ⟨φ', -, hconv⟩ := hA D' φ hφ s₀ z hs₀ hlo' hup hy
  obtain ⟨k, Ψ, hsrc, h0, hctl, -⟩ := (hconv δ hδ hδ1).exists
  obtain ⟨Φ, hΦsrc, hΦ0, hband⟩ := hRS (X (L.subsequence (φ (φ' k))))
    (Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))))
    lam ρ δ hlam hρ Ψ hsrc fun s hs => (hctl s hs).1
  obtain ⟨s, hs, hns⟩ := hno (φ' k) Φ hΦsrc (hΦ0.trans h0)
  refine hns fun w hw v => ?_
  obtain ⟨h1, h2⟩ := hband s hs w hw v
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right hlo hv).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hhi hv)⟩

/-- **(SCa-C) over the far-point step alone**, with (RS) proved. -/
theorem weakBckwdsDevStaticConeFarChart_of_farPoint
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarChartStatement.{u} E :=
  weakBckwdsDevStaticConeFarChart_of_children hFP wideSlabChartRescale

end RicciFlow.Bamler.Structure
