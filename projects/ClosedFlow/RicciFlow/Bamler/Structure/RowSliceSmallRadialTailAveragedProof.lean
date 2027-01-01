/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadialTestLevelTwoProof

/-! # The small-`q` row tail at level two, through a time-averaged tested identity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5856), case `k = n - Δ = 2`, `n = 4`, and `Prop_construction_almost_radial`
(lines 4010–4032).

## Route

The earlier route closed `RowSliceSmallRadialTailLevelTwoStatement` over the slicewise tested
identity `RowSliceRadialTestLevelTwoStatement`, split into slicewise `L¹(ν)` drift and gradient
defects. That route is not justified by the source: `Prop_construction_almost_radial` and its
Lean form `IsStrongSplittingMap.almostRadial_homogeneous_estimates` bound the tensor, pairing,
gradient and time defects of `q` only *time-integrated* over a band, and the TeX proof of
`Thm_limit_from_almost_cone` uses the exact identities `eq_q_infty_idenitities` only on the
limit slice `R₋₁`, after local smooth convergence.

Of the two source-faithful routes we take the **time-averaged** one. The limit route needs a
limit object carrying `eq_q_infty_idenitities` on `R₋₁`; no such object with those identities is
available in the project (the identities are not produced by any proved Lean declaration), so
choosing it would replace one open node by a larger one.

* `RowSliceRadialTestLevelTwoStatement'` (the primed sibling) states the tested identity
  averaged in time: on every time window `[u, u + h]` of ages inside `[1, 2]`,
  `∫_u^{u+h} ∫ L_τ ψ_a(q) dν_t dt ≤ ε h` eventually. It is proved over the exact slice bound
  `RowSliceRadialTestSliceBoundStatement` (already an open child of the earlier file, an exact
  Green identity on each closed slice, not an approximation), a measurability child, and two
  children that are **time-integrated over the age band `[1, 2]`**: the drift defect (matching
  the clauses `Hq`, `Pq`, `Eq` of `almostRadial_homogeneous_estimates` through the identity
  `Δ_f q - 4 + q/τ = (Δq - 4) - (|∇q|² - 4q)/(4τ) - Σ yⱼ⟨∇yⱼ, ∇q⟩/(2τ)`) and the gradient
  defect (the clause `Eq` at `α = 0`).
* The frozen `RowSliceSmallRadialTailLevelTwoStatement` (all slices `tᵢ`) follows from the
  averaged version by the first moment method on a window next to `tᵢ` (some slice `t'` in the
  window has tested integral `≤` the average), slicewise Markov at `t'`, and the time-regularity
  child `RowSliceSmallMassTimeRegularityLevelTwoStatement`, which compares `ν_{tᵢ}{q ≤ s}` with
  `ν_{t'}{q ≤ 2s}` for `|t' - tᵢ| ≤ h` through a smooth cutoff `χ` and
  `|d/dt ∫ χ(q) dν_t| ≤ C_χ ∫ (|□q| + |∇q|²) dν_t`.

None of the children is slicewise approximate; none mentions the row-maximal slice, the split
cone limit or a limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Slice-level helpers -/

/-- The tested radial slice integral `∫ L_τ ψ_a(q_t) dν_t`, `τ = T - t`. -/
def rowSliceRadialTest (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (a t : ℝ) : ℝ :=
  ∫ x, radialTestGenerator a (X.time - t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x)
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-- One slice of row `i`, extended by slices of age one to a sequence of slices. -/
def rowSliceSeq (X : ℕ → ClosedUnitRicciSource.{u} E) (i : ℕ) (t' : ℝ) : ℕ → ℝ :=
  fun j => if j = i then t' else (X j).time - 1

theorem rowSliceSeq_self (X : ℕ → ClosedUnitRicciSource.{u} E) (i : ℕ) (t' : ℝ) :
    rowSliceSeq X i t' i = t' := ite_eq_left rfl

theorem rowSliceSeq_age {X : ℕ → ClosedUnitRicciSource.{u} E} {i : ℕ} {t' : ℝ}
    (h : (X i).time - t' ∈ Icc (1 : ℝ) 2) :
    ∀ j, (X j).time - rowSliceSeq X i t' j ∈ Icc (1 : ℝ) 2 := by
  intro j
  unfold rowSliceSeq
  split_ifs with hj
  · subst hj; exact h
  · exact ⟨by linarith, by linarith⟩

/-- Slices of age in `[1, 2]` of split static rows carry probability measures. -/
theorem rowSlice_isProbabilityMeasure {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {i : ℕ} {t' : ℝ} (h : (X i).time - t' ∈ Icc (1 : ℝ) 2) :
    IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint t') := by
  have hk := hrows.kernelStart_lt_slice (rowSliceSeq_age h) i
  rw [rowSliceSeq_self] at hk
  exact (X i).isKernel.isProbabilityMeasure_conjugate hk.le (by linarith [h.1]) le_rfl _

/-- The tested integral is at least `-1` on a probability measure, for `τ ≥ 1`. -/
theorem radialTest_integral_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} {a τ : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ)
    (hint : Integrable (fun x => radialTestGenerator a τ (q x)) μ) :
    -1 ≤ ∫ x, radialTestGenerator a τ (q x) ∂μ := by
  have h := integral_mono (integrable_const (-1 : ℝ)) hint fun x => by
    have hb := radialTestGenerator_bounds (x := q x) ha hτ
    have h0 : (0 : ℝ) ≤ if q x ≤ a then 4 / (9 * a) else 0 := by
      split_ifs <;> positivity
    linarith
  simpa [integral_const, probReal_univ] using h

/-- **Slicewise Markov.** If the tested integral is at most one, then `μ{q ≤ a} ≤ 9a/2`. -/
theorem radialTest_markov {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} {a τ : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ)
    (hint : Integrable (fun x => radialTestGenerator a τ (q x)) μ)
    (hle : ∫ x, radialTestGenerator a τ (q x) ∂μ ≤ 1) :
    μ {x | q x ≤ a} ≤ ENNReal.ofReal (9 * a / 2) := by
  have hFint : Integrable (fun x => radialTestGenerator a τ (q x) + 1) μ :=
    hint.add (integrable_const 1)
  have hFnn : 0 ≤ᵐ[μ] fun x => radialTestGenerator a τ (q x) + 1 :=
    Eventually.of_forall fun x => by
      have h := radialTestGenerator_bounds (x := q x) ha hτ
      have h0 : (0 : ℝ) ≤ if q x ≤ a then 4 / (9 * a) else 0 := by
        split_ifs <;> positivity
      simp only [Pi.zero_apply]
      linarith
  have hFle : ∫ x, (radialTestGenerator a τ (q x) + 1) ∂μ ≤ 2 := by
    rw [integral_add hint (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  set c : ℝ := 4 / (9 * a) with hc
  have hcpos : 0 < c := by positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hFnn hFint c
  have hsub : {x | q x ≤ a} ⊆ {x | c ≤ radialTestGenerator a τ (q x) + 1} := by
    intro x hx
    have h := radialTestGenerator_bounds (x := q x) ha hτ
    have hx' : q x ≤ a := hx
    simp only [hx', ↓reduceIte] at h
    change c ≤ radialTestGenerator a τ (q x) + 1
    linarith
  have hreal : μ.real {x | c ≤ radialTestGenerator a τ (q x) + 1} ≤ 9 * a / 2 := by
    have h2 : c * μ.real {x | c ≤ radialTestGenerator a τ (q x) + 1} ≤ 2 :=
      hmarkov.trans hFle
    have h3 : μ.real {x | c ≤ radialTestGenerator a τ (q x) + 1} ≤ 2 / c := by
      rw [le_div_iff₀ hcpos]; linarith
    calc _ ≤ 2 / c := h3
      _ = 9 * a / 2 := by rw [hc]; field_simp; ring
  calc μ {x | q x ≤ a}
        ≤ μ {x | c ≤ radialTestGenerator a τ (q x) + 1} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {x | c ≤ radialTestGenerator a τ (q x) + 1}) :=
      (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal (9 * a / 2) := ENNReal.ofReal_le_ofReal hreal

/-! ## The primed sibling: the time-averaged tested identity -/

/-- **The time-averaged tested radial identity on the rows at `k = 2`** (Bamler III,
`RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`, lines 4010–4032, read through the
tested identity of `Thm_limit_from_almost_cone`, lines 5838–5856). Along `(2, δᵢ, 1)`-split,
static and selfsimilar rows with `δᵢ → 0`, for every `a > 0`, `ε > 0` and window length
`h ∈ (0, 1]`, and windows `[uᵢ, uᵢ + h]` whose ages lie in `[1, 2]`, eventually the slices of the
window carry integrable tested integrands, `t ↦ ∫ L_τ ψ_a(q_t) dν_t` is integrable on the window
and `∫_{uᵢ}^{uᵢ+h} ∫ L_τ ψ_a(q_t) dν_t dt ≤ ε h`.

Why it is true. The exact slice bound gives `∫ L_τ ψ_a(q_t) dν_t ≤ a⁻¹ D(t) + a⁻² G(t)`, and
the time integrals of `D` and `G` over the age band `[1, 2]` tend to zero by the
time-integrated almost-radial estimates. This is the primed sibling of
`RowSliceRadialTestLevelTwoStatement`, which asks the same slicewise. -/
def RowSliceRadialTestLevelTwoStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ h : ℝ, 0 < h → h ≤ 1 →
  ∀ u : ℕ → ℝ, (∀ i, (X i).time - u i ∈ Icc (1 + h) 2) → ∀ᶠ i in atTop,
    (∀ t ∈ Icc (u i) (u i + h),
      Integrable (fun x => radialTestGenerator a ((X i).time - t)
          (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) t x))
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t)) ∧
    IntegrableOn (fun t => rowSliceRadialTest (X i) (y i) a t) (Icc (u i) (u i + h)) ∧
    ∫ t in Icc (u i) (u i + h), rowSliceRadialTest (X i) (y i) a t ≤ ε * h

/-! ## The children of the averaged identity -/

/-- **Time measurability of the tested integral** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032: `q` is smooth on the band). On split static
rows, for `a > 0`, `t ↦ ∫ L_τ ψ_a(q_t) dν_t` is a.e. strongly measurable on the age band
`[1, 2]`.

Why it is true. The band `[T - 2, T - 1]` lies inside the splitting band at `δ ≤ 1/4`, `r = 1`,
where `q` is jointly smooth (`almostRadialPotential_contMDiffOn`); the conjugate kernel is a
smooth positive density on `[kernelStart, T) × M` (the slab is regular), `M` is compact and
`radialTestGenerator a` is continuous, so the integral is continuous in `t` on the band. -/
def RowSliceRadialTestMeasurableLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  ∀ a : ℝ, 0 < a → ∀ i,
    AEStronglyMeasurable (fun t => rowSliceRadialTest (X i) (y i) a t)
      (volume.restrict (Icc ((X i).time - 2) ((X i).time - 1)))

/-- **The time-integrated drift defect tends to zero** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032; Lean
`IsStrongSplittingMap.almostRadial_homogeneous_estimates`, clauses `Hq`, `Pq`, `Eq`). Along
`(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`, the drift defect
`D(t) = ‖Δ_f q - 4 + q/τ‖_{L¹(ν_t)}` is integrable on the age band `[1, 2]` and
`∫_{T-2}^{T-1} D(t) dt → 0`.

Why it is true. With `4τ∇f = ∇q + 2Σ yⱼ∇yⱼ`,
`Δ_f q - 4 + q/τ = (Δq - 4) - (|∇q|² - 4q)/(4τ) - Σ yⱼ⟨∇yⱼ, ∇q⟩/(2τ)`, and
`Δq - 4 = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)` (`n = 4`, `k = 2`). On the band,
`τ ∈ [1, 2]`. The trace term is bounded in `L¹(ν)` by `2 (Hq)^{1/2}` (Cauchy–Schwarz on a
probability measure, `α = 0`), the Gram term by the time-integrated splitting estimate of
`IsStrongSplittingMap`, the gradient term by `Eq`, and the pairing term by `Pq` with the
weight `e^{αf}`, `α > 0`, absorbing `|yⱼ|` (Hölder against the uniform Gaussian moment bounds of
`yⱼ`, `∇yⱼ`, `∇q` under `ν`). Each clause is time-integrated over the band
`[T - ε⁻¹, T - ε] ⊇ [T - 2, T - 1]` and `≤ ε` once `δᵢ` is below the threshold; `D` is
continuous on the band. -/
def RowSliceDriftDefectAveragedLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  (∀ i, IntegrableOn (rowSliceDriftDefect (X i) (y i))
      (Icc ((X i).time - 2) ((X i).time - 1))) ∧
    Tendsto (fun i => ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      rowSliceDriftDefect (X i) (y i) t) atTop (𝓝 0)

/-- **The time-integrated gradient defect tends to zero** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032; Lean
`IsStrongSplittingMap.almostRadial_homogeneous_estimates`, clause `Eq`). Along
`(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`, the gradient defect
`G(t) = ‖|∇q|² - 4q‖_{L¹(ν_t)}` is integrable on the age band `[1, 2]` and
`∫_{T-2}^{T-1} G(t) dt → 0`.

Why it is true. This is clause `Eq` with weight exponent `α = 0` (so `w = 1`) and `r = 1`:
`∫_{T-ε⁻¹}^{T-ε} G ≤ ε` once `δᵢ ≤ almostRadialThreshold 4 Y ε`, with the Nash entropy anchor
`-Y ≤ N_pole(1)` from the entropy budget `-A ≤ entropy` and almost selfsimilarity. The band
`[T - ε⁻¹, T - ε]` contains `[T - 2, T - 1]` for `ε ≤ 1/2` and `G ≥ 0`. -/
def RowSliceGradientDefectAveragedLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  (∀ i, IntegrableOn (rowSliceGradientDefect (X i) (y i))
      (Icc ((X i).time - 2) ((X i).time - 1))) ∧
    Tendsto (fun i => ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      rowSliceGradientDefect (X i) (y i) t) atTop (𝓝 0)

/-! ## The time-regularity child -/

/-- **Time regularity of the small-`q` mass** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032, the clauses `Dq` and `Hq`, with the
conjugate heat equation of `ν`). Along `(2, δᵢ, 1)`-split, static and selfsimilar rows with
`δᵢ → 0` and slices `tᵢ` of age in `[1, 2]`, for every `s > 0` and `η > 0` there is
`h ∈ (0, 1]` such that eventually, for every slice `t'` of age in `[1, 2]` with `|t' - tᵢ| ≤ h`,
`ν_{tᵢ}{q ≤ s} ≤ ν_{t'}{q ≤ 2s} + η`.

Why it is true. Take a smooth `χ` with `1_{(-∞, s]} ≤ χ ≤ 1_{(-∞, 2s]}`, `|χ'| ≤ 2/s`,
`|χ''| ≤ 8/s²`. Since `ν_t` solves the conjugate heat equation,
`d/dt ∫ χ(q_t) dν_t = ∫ (χ'(q) □q - χ''(q)|∇q|²) dν_t`, `□ = ∂_t - Δ`, so
`|∫ χ(q) dν_{tᵢ} - ∫ χ(q) dν_{t'}| ≤ C_s ∫_{[t', tᵢ]} ∫ (|∂_t q| + |Δq| + |∇q|²) dν dt`. Write
`|Δq| ≤ |Δq - 4| + 4` and `|∇q|² ≤ ||∇q|² - 4q| + 4|q|`: the defect parts are bounded by the
time-integrated clauses `Dq`, `Hq` (with the Gram error) and `Eq` over the whole age band, so
they tend to zero; the rest is `≤ 4h (1 + sup_t ∫ |q| dν_t) ≤ C h`, with `C` uniform from the
entropy budget (`∫ |f| dν` and `∫ yⱼ² dν` bounded). Take `h = min 1 (η / (2 C_s C))`. -/
def RowSliceSmallMassTimeRegularityLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ s : ℝ, 0 < s → ∀ η : ℝ, 0 < η → ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ᶠ i in atTop,
    ∀ t' : ℝ, (X i).time - t' ∈ Icc (1 : ℝ) 2 → |t' - t i| ≤ h →
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) (t i) x ≤ s} ≤
        conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t'
          {x | almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
              (X i).data.basepoint (y i) t' x ≤ 2 * s} + ENNReal.ofReal η

/-! ## Assembly of the averaged identity -/

/-- **The time-averaged tested identity over its children.** On a window `W ⊆ [T - 2, T - 1]`
the tested integral is squeezed between `-1` and `a⁻¹ D + a⁻² G`, so it is integrable, and
`∫_W ≤ a⁻¹ ∫_band D + a⁻² ∫_band G`, which is eventually `< ε h`. -/
theorem rowSliceRadialTestLevelTwo'_of_children
    (hbound : RowSliceRadialTestSliceBoundStatement.{u} E)
    (hmeas : RowSliceRadialTestMeasurableLevelTwoStatement.{u} E)
    (hdrift : RowSliceDriftDefectAveragedLevelTwoStatement.{u} E)
    (hgrad : RowSliceGradientDefectAveragedLevelTwoStatement.{u} E) :
    RowSliceRadialTestLevelTwoStatement'.{u} E := by
  intro hdim A X δ y hrows htime hself a ha ε hε h hh0 hh1 u hu
  obtain ⟨hDi, hD⟩ := hdrift hdim A X δ y hrows htime hself
  obtain ⟨hGi, hG⟩ := hgrad hdim A X δ y hrows htime hself
  have hsum : Tendsto (fun i =>
      a⁻¹ * (∫ t in Icc ((X i).time - 2) ((X i).time - 1), rowSliceDriftDefect (X i) (y i) t) +
        a⁻¹ ^ 2 * ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
          rowSliceGradientDefect (X i) (y i) t) atTop (𝓝 0) := by
    have h := (hD.const_mul a⁻¹).add (hG.const_mul (a⁻¹ ^ 2))
    rwa [mul_zero, mul_zero, add_zero] at h
  filter_upwards [hsum.eventually (gt_mem_nhds (mul_pos hε hh0))] with i hi
  set W := Icc (u i) (u i + h) with hWdef
  set B := Icc ((X i).time - 2) ((X i).time - 1) with hBdef
  have hWB : W ⊆ B := Icc_subset_Icc (by linarith [(hu i).2]) (by linarith [(hu i).1])
  have hage : ∀ t ∈ W, (X i).time - t ∈ Icc (1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.2, (hu i).1], by linarith [ht.1, (hu i).2]⟩
  have hslice : ∀ t ∈ W,
      Integrable (fun x => radialTestGenerator a ((X i).time - t)
          (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) t x))
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ∧
      rowSliceRadialTest (X i) (y i) a t ≤
        a⁻¹ * rowSliceDriftDefect (X i) (y i) t +
          a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) t := fun t ht => by
    have hb := hbound hdim A X δ y hrows (rowSliceSeq X i t) (rowSliceSeq_age (hage t ht)) a ha i
    rw [rowSliceSeq_self] at hb
    exact hb
  have hDnn : ∀ t, 0 ≤ rowSliceDriftDefect (X i) (y i) t := fun t =>
    integral_nonneg fun x => abs_nonneg _
  have hGnn : ∀ t, 0 ≤ rowSliceGradientDefect (X i) (y i) t := fun t =>
    integral_nonneg fun x => abs_nonneg _
  have hlow : ∀ t ∈ W, -1 ≤ rowSliceRadialTest (X i) (y i) a t := fun t ht => by
    have := rowSlice_isProbabilityMeasure hrows (hage t ht)
    exact radialTest_integral_ge ha (hage t ht).1 (hslice t ht).1
  have hDW : IntegrableOn (rowSliceDriftDefect (X i) (y i)) W := (hDi i).mono_set hWB
  have hGW : IntegrableOn (rowSliceGradientDefect (X i) (y i)) W := (hGi i).mono_set hWB
  have hup : IntegrableOn (fun t => a⁻¹ * rowSliceDriftDefect (X i) (y i) t +
      a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) t) W :=
    (hDW.const_mul a⁻¹).add (hGW.const_mul (a⁻¹ ^ 2))
  have hdom : IntegrableOn (fun t => 1 + (a⁻¹ * rowSliceDriftDefect (X i) (y i) t +
      a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) t)) W :=
    (continuous_const.integrableOn_Icc).add hup
  have hFint : IntegrableOn (fun t => rowSliceRadialTest (X i) (y i) a t) W := by
    refine Integrable.mono' hdom
      ((hmeas hdim A X δ y hrows a ha i).mono_measure (Measure.restrict_mono hWB le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := hlow t ht
    have h2 := (hslice t ht).2
    have h3 : 0 ≤ a⁻¹ * rowSliceDriftDefect (X i) (y i) t +
        a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) t := by
      have := hDnn t; have := hGnn t; positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨fun t ht => (hslice t ht).1, hFint, ?_⟩
  have hDle : ∫ t in W, rowSliceDriftDefect (X i) (y i) t ≤
      ∫ t in B, rowSliceDriftDefect (X i) (y i) t :=
    setIntegral_mono_set (hDi i) (Eventually.of_forall hDnn) hWB.eventuallyLE
  have hGle : ∫ t in W, rowSliceGradientDefect (X i) (y i) t ≤
      ∫ t in B, rowSliceGradientDefect (X i) (y i) t :=
    setIntegral_mono_set (hGi i) (Eventually.of_forall hGnn) hWB.eventuallyLE
  calc ∫ t in W, rowSliceRadialTest (X i) (y i) a t
      ≤ ∫ t in W, (a⁻¹ * rowSliceDriftDefect (X i) (y i) t +
          a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) t) :=
        setIntegral_mono_on hFint hup measurableSet_Icc fun t ht => (hslice t ht).2
    _ = a⁻¹ * (∫ t in W, rowSliceDriftDefect (X i) (y i) t) +
          a⁻¹ ^ 2 * ∫ t in W, rowSliceGradientDefect (X i) (y i) t := by
        rw [integral_add (hDW.const_mul a⁻¹) (hGW.const_mul (a⁻¹ ^ 2)), integral_const_mul,
          integral_const_mul]
    _ ≤ a⁻¹ * (∫ t in B, rowSliceDriftDefect (X i) (y i) t) +
          a⁻¹ ^ 2 * ∫ t in B, rowSliceGradientDefect (X i) (y i) t := by
        have : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
        gcongr
    _ ≤ ε * h := hi.le

/-! ## The frozen small-`q` tail from the averaged identity -/

/-- **The small-`q` tail over the averaged identity and time regularity.** Take `s = η / 20`
and `h` from the time regularity at `(s, η / 2)`. The window `[uᵢ, uᵢ + h]`,
`uᵢ = min tᵢ (T - 1 - h)`, has ages in `[1, 2]` and contains `tᵢ` within `h` of each point. The
averaged identity at `a = 2s`, `ε = 1` and the first moment method give a slice `t'` in the
window with tested integral `≤ 1`; slicewise Markov gives `ν_{t'}{q ≤ 2s} ≤ 9s`, and the time
regularity gives `ν_{tᵢ}{q ≤ s} ≤ 9s + η / 2 ≤ η`. -/
theorem rowSliceSmallRadialTailLevelTwo_of_averaged
    (havg : RowSliceRadialTestLevelTwoStatement'.{u} E)
    (hreg : RowSliceSmallMassTimeRegularityLevelTwoStatement.{u} E) :
    RowSliceSmallRadialTailLevelTwoStatement.{u} E := by
  intro hdim _hWA A X δ y hrows htime hself t hage η hη
  have hs : 0 < η / 20 := by positivity
  refine ⟨η / 20, hs, ?_⟩
  obtain ⟨h, hh0, hh1, hR⟩ :=
    hreg hdim A X δ y hrows htime hself t hage (η / 20) hs (η / 2) (half_pos hη)
  let u : ℕ → ℝ := fun i => min (t i) ((X i).time - 1 - h)
  have hu : ∀ i, (X i).time - u i ∈ Icc (1 + h) 2 := fun i => by
    have h1 : u i ≤ (X i).time - 1 - h := min_le_right _ _
    have h2 : (X i).time - 2 ≤ u i := le_min (by linarith [(hage i).2]) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hA := havg hdim A X δ y hrows htime hself (2 * (η / 20)) (by positivity) 1 one_pos
    h hh0 hh1 u hu
  filter_upwards [hA, hR] with i hAi hRi
  obtain ⟨hint, hFint, hFle⟩ := hAi
  have hvol : volume (Icc (u i) (u i + h)) = ENNReal.ofReal h := by
    rw [Real.volume_Icc, add_sub_cancel_left]
  obtain ⟨t', ht', hle⟩ := exists_le_setAverage
    (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr hh0).ne')
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) hFint
  have hav : ⨍ t in Icc (u i) (u i + h), rowSliceRadialTest (X i) (y i) (2 * (η / 20)) t ≤ 1 := by
    rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
      smul_eq_mul]
    calc h⁻¹ * ∫ t in Icc (u i) (u i + h), rowSliceRadialTest (X i) (y i) (2 * (η / 20)) t
        ≤ h⁻¹ * (1 * h) := by gcongr
      _ = 1 := by field_simp
  have hage' : (X i).time - t' ∈ Icc (1 : ℝ) 2 :=
    ⟨by linarith [ht'.2, (hu i).1], by linarith [ht'.1, (hu i).2]⟩
  have hdist : |t' - t i| ≤ h := by
    have hu1 : u i ≤ t i := min_le_left _ _
    have hu2 : t i ≤ u i + h := by
      rcases le_total (t i) ((X i).time - 1 - h) with hc | hc
      · have : u i = t i := min_eq_left hc
        linarith
      · have : u i = (X i).time - 1 - h := min_eq_right hc
        linarith [(hage i).1]
    rw [abs_le]
    constructor <;> linarith [ht'.1, ht'.2]
  have := rowSlice_isProbabilityMeasure hrows hage'
  have hmark := radialTest_markov (by positivity) hage'.1 (hint t' ht') (hle.trans hav)
  calc _ ≤ _ := hRi t' hage' hdist
    _ ≤ ENNReal.ofReal (9 * (2 * (η / 20)) / 2) + ENNReal.ofReal (η / 2) := by gcongr
    _ = ENNReal.ofReal (9 * (2 * (η / 20)) / 2 + η / 2) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The small-`q` tail over the averaged children.** -/
theorem rowSliceSmallRadialTailLevelTwo_of_averagedChildren
    (hbound : RowSliceRadialTestSliceBoundStatement.{u} E)
    (hmeas : RowSliceRadialTestMeasurableLevelTwoStatement.{u} E)
    (hdrift : RowSliceDriftDefectAveragedLevelTwoStatement.{u} E)
    (hgrad : RowSliceGradientDefectAveragedLevelTwoStatement.{u} E)
    (hreg : RowSliceSmallMassTimeRegularityLevelTwoStatement.{u} E) :
    RowSliceSmallRadialTailLevelTwoStatement.{u} E :=
  rowSliceSmallRadialTailLevelTwo_of_averaged
    (rowSliceRadialTestLevelTwo'_of_children hbound hmeas hdrift hgrad) hreg

end RicciFlow.Bamler.Structure
