/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceDriftChildrenProof
import RicciFlow.Analysis.Heat.Evolving.ConjugateResidualIdentity
import RicciFlow.Analysis.Parabolic.HeatResidualComposition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Two bookkeeping children of the averaged small-`q` row tail at level two

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4032), read through `Thm_limit_from_almost_cone` (lines 5742–5856).

* `rowSliceRadialTestMeasurable` proves `RowSliceRadialTestMeasurableLevelTwoStatement`: the
  tested integrand `L_τ ψ_a(q)` is jointly continuous on the age band, so the moving conjugate
  integral is continuous there (`continuousOn_conjugate_moving_integral`).
* `rowSliceSmallMassTimeRegularity_of_children` proves
  `RowSliceSmallMassTimeRegularityLevelTwoStatement` over two children, through the smooth
  cutoff `χ(x) = smoothTransition((2s - x)/s)`, `1_{x ≤ s} ≤ χ ≤ 1_{x ≤ 2s}`:
  `RowSliceCutoffMassDriftLevelTwoStatement` (the conjugate heat equation and the scalar chain
  rule `□χ(q) = χ'(q)□q - χ''(q)|∇q|²`) and `RowSliceHeatSizeWindowLevelTwoStatement` (the
  space-time integral of `|∂ₜq| + |Δq| + |∇q|²` over short windows is uniformly small).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Measurability of the tested integral -/

/-- The radial test shift is positive, for `a > 0`. -/
theorem radialTestShift_pos' {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < radialTestShift a x := by
  have h : |x| < Real.sqrt (x ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [pow_pos ha 2])
  unfold radialTestShift
  linarith [neg_abs_le x]

/-- The radial generator `(τ, x) ↦ L_τ ψ_a(x)` is jointly continuous off `τ = 0`. -/
theorem radialTestGenerator_continuousOn {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => radialTestGenerator a p.1 p.2) {p | p.1 ≠ 0} := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hsq : Real.sqrt (p.2 ^ 2 + a ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : a + radialTestShift a p.2 ≠ 0 := by linarith [radialTestShift_pos' ha p.2]
  have h1 : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 + a ^ 2)) p := by fun_prop
  have h2 : ContinuousAt (fun p : ℝ × ℝ => radialTestShift a p.2) p := by
    unfold radialTestShift; fun_prop
  unfold radialTestGenerator
  exact ContinuousAt.add
    (ContinuousAt.mul (by fun_prop)
      (ContinuousAt.div (h2.div h1 hsq).neg ((continuousAt_const.add h2).pow 2)
        (pow_ne_zero 2 h3)))
    (ContinuousAt.div (continuousAt_const.sub (continuousAt_snd.div continuousAt_fst hp))
      (continuousAt_const.add h2) h3)

/-- **`RowSliceRadialTestMeasurableLevelTwoStatement`**: the tested integrand is jointly
continuous on the age band, so the tested integral is continuous, hence integrable and a.e.
strongly measurable, on the band. -/
theorem rowSliceRadialTestMeasurable :
    RowSliceRadialTestMeasurableLevelTwoStatement.{u} E := by
  intro _ A X δ y hrows a ha i
  have hq := (hrows.ageBand_potential i).continuousOn
  have hmap : ContinuousOn (fun z : ℝ × (X i).data.M => ((X i).time - z.1,
      Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)) z))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).prodMk hq
  have hF := (radialTestGenerator_continuousOn ha).comp hmap fun z hz => by
    have h := hz.1.2
    change (X i).time - z.1 ≠ 0
    linarith
  exact (hrows.ageBand_integrableOn i (fun t x => radialTestGenerator a ((X i).time - t)
    (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
      (X i).data.basepoint (y i) t x)) hF).aestronglyMeasurable

/-! ## The smooth cutoff -/

/-- A continuous function vanishing off a compact interval is bounded. -/
theorem exists_abs_le_of_continuous_of_eq_zero {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ}
    (hlr : l ≤ r) (h0 : ∀ x, x ∉ Icc l r → f x = 0) : ∃ c, 0 ≤ c ∧ ∀ x, |f x| ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨c, (norm_nonneg _).trans (hc l ⟨le_rfl, hlr⟩), fun x => ?_⟩
  by_cases hx : x ∈ Icc l r
  · exact hc x hx
  · rw [h0 x hx, abs_zero]
    exact (norm_nonneg _).trans (hc l ⟨le_rfl, hlr⟩)

/-- **The smooth cutoff.** For `s > 0` there is a smooth `χ` with values in `[0, 1]`, `χ = 1`
on `(-∞, s]`, `χ = 0` on `(2s, ∞)`, and `|χ'|, |χ''| ≤ c`. -/
theorem exists_radial_cutoff {s : ℝ} (hs : 0 < s) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, x ≤ s → χ x = 1) ∧ (∀ x, 2 * s < x → χ x = 0) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ c, 0 ≤ c ∧ (∀ x, |deriv χ x| ≤ c) ∧ (∀ x, |deriv (deriv χ) x| ≤ c) := by
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((2 * s - x) / s) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub contDiff_id).div_const s)
  have h1 : ∀ x, x ≤ s → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hs]; linarith)
  have h0 : ∀ x, 2 * s < x → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
  -- `χ` is locally constant off `[s, 2s]`.
  have hloc : ∀ x, x ∉ Icc s (2 * s) → χ =ᶠ[𝓝 x] fun _ => χ x := by
    intro x hx
    rcases not_and_or.mp hx with hx | hx
    · have hx' : x < s := not_le.mp hx
      filter_upwards [Iio_mem_nhds hx'] with z hz
      rw [h1 z (le_of_lt hz), h1 x hx'.le]
    · have hx' : 2 * s < x := not_le.mp hx
      filter_upwards [Ioi_mem_nhds hx'] with z hz
      rw [h0 z hz, h0 x hx']
  have hd1 : ∀ x, x ∉ Icc s (2 * s) → deriv χ x = 0 := fun x hx => by
    rw [(hloc x hx).deriv_eq, deriv_const]
  have hd2 : ∀ x, x ∉ Icc s (2 * s) → deriv (deriv χ) x = 0 := by
    intro x hx
    have hopen : IsOpen (Icc s (2 * s))ᶜ := isClosed_Icc.isOpen_compl
    have hev : deriv χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact hd1 z hz
    rw [hev.deriv_eq, deriv_const]
  have hc1 : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hc2 : Continuous (deriv (deriv χ)) := (hχ.iterate_deriv 2).continuous
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_abs_le_of_continuous_of_eq_zero hc1 (by linarith) hd1
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_abs_le_of_continuous_of_eq_zero hc2 (by linarith) hd2
  refine ⟨χ, hχ, h1, h0, fun x => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, max c₁ c₂, le_max_of_le_left hc₁0,
    fun x => (hc₁ x).trans (le_max_left _ _), fun x => (hc₂ x).trans (le_max_right _ _)⟩

/-- **Cutoff sandwich.** If `1_{x ≤ s} ≤ χ ≤ 1_{x ≤ 2s}` pointwise, then
`μ{Q ≤ s} ≤ ∫ χ(Q) dμ ≤ μ{Q ≤ 2s}` (as real measures). -/
theorem measureReal_le_integral_cutoff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {Q : α → ℝ} (hQ : Measurable Q) {χ : ℝ → ℝ} {s : ℝ}
    (h1 : ∀ x, x ≤ s → χ x = 1) (h0 : ∀ x, 2 * s < x → χ x = 0)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hint : Integrable (fun x => χ (Q x)) μ) :
    μ.real {x | Q x ≤ s} ≤ ∫ x, χ (Q x) ∂μ ∧ ∫ x, χ (Q x) ∂μ ≤ μ.real {x | Q x ≤ 2 * s} := by
  have hm1 : MeasurableSet {x | Q x ≤ s} := measurableSet_le hQ measurable_const
  have hm2 : MeasurableSet {x | Q x ≤ 2 * s} := measurableSet_le hQ measurable_const
  constructor
  · rw [← integral_indicator_one hm1]
    refine integral_mono ((integrable_const 1).indicator hm1) hint fun x => ?_
    by_cases hx : Q x ≤ s
    · rw [indicator_of_mem (show x ∈ {x | Q x ≤ s} from hx), h1 _ hx]; rfl
    · rw [indicator_of_notMem (show x ∉ {x | Q x ≤ s} from hx)]
      exact (h01 _).1
  · rw [← integral_indicator_one hm2]
    refine integral_mono hint ((integrable_const 1).indicator hm2) fun x => ?_
    by_cases hx : Q x ≤ 2 * s
    · rw [indicator_of_mem (show x ∈ {x | Q x ≤ 2 * s} from hx)]
      exact (h01 _).2
    · rw [indicator_of_notMem (show x ∉ {x | Q x ≤ 2 * s} from hx), h0 _ (not_le.mp hx)]

/-! ## The two children of the time regularity -/

/-- The cutoff mass `∫ χ(q_t) dν_t`. -/
def rowCutoffMass (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, χ (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x)
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-- The heat size integrand `|∂ₜq| + |Δq| + |∇q|²` of the almost-radial potential. -/
def rowBandHeatSize (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  |deriv (fun s => almostRadialPotential X.data.S.base.metric X.kernel X.time 1
      X.data.basepoint y s x) t| +
    |laplacian (LeviCivita (X.data.S.base.metric t)) (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x| +
    normGradSqFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x

/-- **The cutoff mass drifts by at most the heat size** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032, with the conjugate heat equation of `ν`).
On split static rows, for a smooth `χ` with `|χ'|, |χ''| ≤ c` and slices `s ≤ d` of the age
band, `|∫ χ(q_d) dν_d - ∫ χ(q_s) dν_s| ≤ c ∫_s^d ∫ (|∂ₜq| + |Δq| + |∇q|²) dν_t dt`.

Why it is true. `q` is smooth on the splitting band `[T - δ⁻¹, T - δ] ⊋ [T - 2, T - 1]`, so
`χ(q)` is too, and `conjugate_integral_heat_residual_eq_sub` gives
`∫ χ(q) dν_d - ∫ χ(q) dν_s = ∫_s^d ∫ □χ(q) dν_t dt`, `□ = ∂ₜ - Δ`. By the scalar chain rule
`heat_residualWithin_comp`, `□χ(q) = χ'(q)(∂ₜq - Δq) - χ''(q)|∇q|²`, whose absolute value is
at most `c (|∂ₜq| + |Δq| + |∇q|²)`. -/
def RowSliceCutoffMassDriftLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → ∀ c : ℝ, (∀ x, |deriv χ x| ≤ c) →
    (∀ x, |deriv (deriv χ) x| ≤ c) →
  ∀ i, ∀ s ∈ Icc ((X i).time - 2) ((X i).time - 1), ∀ d ∈ Icc ((X i).time - 2) ((X i).time - 1),
    s ≤ d →
    |rowCutoffMass (X i) (y i) χ d - rowCutoffMass (X i) (y i) χ s| ≤
      c * ∫ t in Icc s d, ∫ x, rowBandHeatSize (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t

/-- **The heat size is uniformly small on short windows** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032, clauses `Dq`, `Hq`, `Eq`; the Gram and
fourth-moment bounds of the proof, lines 4034–4130). Along `(2, δᵢ, 1)`-split, static and
selfsimilar rows with `δᵢ → 0`, for every `η > 0` there is `h ∈ (0, 1]` such that eventually,
for all slices `s ≤ d ≤ s + h` of the age band,
`∫_s^d ∫ (|∂ₜq| + |Δq| + |∇q|²) dν_t dt ≤ η`.

Why it is true. On the band, `∫∫ |∂ₜq| → 0` (clause `Dq`, `α = 0`). With `n = 4`, `k = 2`,
`|Δq| ≤ 2|∇²q - 2(g - Σ dyⱼ²)| + 4 + 2Σ||∇yⱼ|² - 1|` (`laplacian_splitting_defect_sq_le`); by
`ab ≤ λa²/2 + b²/(2λ)` the Hessian part over the window is `≤ λ ∫∫_band H + h/λ`, with
`∫∫_band H → 0` (clause `Hq`), the Gram part tends to zero over the band, and the constant
part is `4h`. Similarly `|∇q|² ≤ λ|∇q|⁴/2 + 1/(2λ)` with the uniform band bound
`∫∫ |∇q|⁴ ≤ C` (`ageBand_gradFourth_le`). Choosing `λ` and then `h` small gives `≤ η`. -/
def RowSliceHeatSizeWindowLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ η : ℝ, 0 < η → ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ᶠ i in atTop,
    ∀ s ∈ Icc ((X i).time - 2) ((X i).time - 1), ∀ d ∈ Icc ((X i).time - 2) ((X i).time - 1),
      s ≤ d → d ≤ s + h →
      ∫ t in Icc s d, ∫ x, rowBandHeatSize (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t ≤ η

/-! ## The drift child -/

/-- The real algebra of the chain-rule bound: `|a(D - L) - bN| ≤ c(|D| + |L| + N)`. -/
theorem abs_chain_residual_le {a b D L N c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) (hN : 0 ≤ N) :
    |a * (D - L) - b * N| ≤ c * (|D| + |L| + N) := by
  have h1 := norm_sub_le (a * (D - L)) (b * N)
  have h2 := norm_sub_le D L
  simp only [Real.norm_eq_abs] at h1 h2
  have hc : 0 ≤ c := (abs_nonneg _).trans ha
  calc |a * (D - L) - b * N| ≤ |a * (D - L)| + |b * N| := h1
    _ = |a| * |D - L| + |b| * N := by rw [abs_mul, abs_mul, abs_of_nonneg hN]
    _ ≤ c * (|D| + |L|) + c * N :=
        add_le_add (mul_le_mul ha h2 (abs_nonneg _) hc) (mul_le_mul_of_nonneg_right hb hN)
    _ = c * (|D| + |L| + N) := by ring

section Drift
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.splitBand_subset_kernel (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ⊆
      Ico (X i).kernelStart (X i).time := fun t ht =>
  ⟨(hrows.kernel_start i).trans ht.1, ht.2.trans_lt (by
    simp only [splittingEnd, one_pow, mul_one]; linarith [hrows.tolerance_pos i])⟩

theorem SplitStaticRows.ageBand_subset_splitInterior (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) : Icc ((X i).time - 2) ((X i).time - 1) ⊆
      Ioo (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ hδ4
    simpa using this
  intro t ht
  simp only [splittingStart, splittingEnd, one_pow, mul_one]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem SplitStaticRows.splitBand_lt (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    splittingStart (X i).time (δ i) 1 < splittingEnd (X i).time (δ i) 1 := by
  have h := hrows.ageBand_subset_splitInterior i
    (show (X i).time - 2 ∈ Icc ((X i).time - 2) ((X i).time - 1) from ⟨le_rfl, by linarith⟩)
  exact h.1.trans h.2

theorem SplitStaticRows.splitBand_potential (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)))
      (Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ×ˢ univ) :=
  almostRadialPotential_contMDiffOn (X i).isKernel le_rfl (hrows.splitBand_subset_kernel i)
    (fun j => (hrows.split i).smooth j) 1 _

theorem SplitStaticRows.splitBand_metric (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (X i).data.M =>
        (⟨p.2, ((X i).data.S.base.metric p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : (X i).data.M =>
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ×ˢ univ) :=
  (hrows.locallySmooth i).contMDiffOn.mono (prod_mono
    (fun _ ht => ⟨(hrows.splitBand_subset_kernel i ht).1,
      (hrows.splitBand_subset_kernel i ht).2.le⟩) subset_rfl)

theorem rowBandHeatSize_nonneg (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) : 0 ≤ rowBandHeatSize X y t x :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (normGradSqFun_nonneg _ _ _)

/-- The heat size integrand is jointly continuous on the age band. -/
theorem SplitStaticRows.continuousOn_heatSize (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHeatSize (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hsub := hrows.ageBand_subset_splitInterior i
  have hsubI := prod_mono (hsub.trans Ioo_subset_Icc_self) (subset_refl (univ : Set (X i).data.M))
  have hD := (((hrows.splitBand_potential i).derivWithin_fst
    (uniqueDiffOn_Icc (hrows.splitBand_lt i)) (m := ∞) (by simp)).continuousOn).mono hsubI
  have hL := ((contMDiffOn_laplacian_of_joint_metric_within_normed _ (hrows.splitBand_metric i)
    (hrows.splitBand_potential i)).continuousOn).mono hsubI
  have hN := gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metric i) _
    (hrows.ageBand_potential i)
  refine ((hD.abs.add hL.abs).add hN).congr fun z hz => ?_
  have hm := Icc_mem_nhds (hsub hz.1).1 (hsub hz.1).2
  dsimp only [Pi.add_apply]
  rw [derivWithin_of_mem_nhds hm]
  rfl

end Drift

/-- **`RowSliceCutoffMassDriftLevelTwoStatement`**: the conjugate residual identity
`conjugate_integral_heat_residual_eq_sub` on the splitting band, and the scalar chain rule
`heat_residualWithin_comp`. -/
theorem rowSliceCutoffMassDrift : RowSliceCutoffMassDriftLevelTwoStatement.{u} E := by
  intro A X δ y hrows χ hχ c hc1 hc2 i s hs d hd hsd
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc1 0)
  have hRc := hrows.continuousOn_heatSize i
  rcases eq_or_lt_of_le hsd with heq | hlt
  · subst heq
    rw [sub_self, abs_zero]
    exact mul_nonneg hc0 (setIntegral_nonneg measurableSet_Icc fun t _ =>
      integral_nonneg fun x => rowBandHeatSize_nonneg _ _ t x)
  set L := splittingStart (X i).time (δ i) 1 with hLdef
  set R := splittingEnd (X i).time (δ i) 1 with hRdef
  have hsub := hrows.ageBand_subset_splitInterior i
  have hLR : L < R := hrows.splitBand_lt i
  have hqU := hrows.splitBand_potential i
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) with hq
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun t x => χ (q t x)) (Icc L R ×ˢ univ) :=
    hχ.contMDiff.comp_contMDiffOn hqU
  have hsdU : Icc s d ⊆ Icc L R := fun t ht =>
    Ioo_subset_Icc_self (hsub ⟨hs.1.trans ht.1, ht.2.trans hd.2⟩)
  have hband : Icc L R ⊆ Icc (X i).kernelStart (X i).time := fun t ht =>
    ⟨(hrows.splitBand_subset_kernel i ht).1, (hrows.splitBand_subset_kernel i ht).2.le⟩
  have hks : (X i).kernelStart ≤ s := (hband (hsdU ⟨le_rfl, hsd⟩)).1
  have hid := conjugate_integral_heat_residual_eq_sub (X i).isKernel (hrows.locallySmooth i)
    hks hlt (by linarith [hd.2]) le_rfl hLR hband hsdU (X i).data.basepoint
    (fun t x => χ (q t x)) hu
  rw [show rowCutoffMass (X i) (y i) χ d - rowCutoffMass (X i) (y i) χ s = _ from hid.symm,
    intervalIntegral.integral_of_le hsd, integral_Icc_eq_integral_Ioc, ← integral_const_mul,
    ← Real.norm_eq_abs]
  have hsdB : Ioc s d ⊆ Icc ((X i).time - 2) ((X i).time - 1) := fun t ht =>
    ⟨hs.1.trans ht.1.le, ht.2.trans hd.2⟩
  refine norm_integral_le_of_norm_le
    (((hrows.ageBand_integrableOn i _ hRc).mono_set hsdB).const_mul c)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have htb := hsdB ht
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hrows.ageBand_slice_integrable i _ hRc htb).const_mul c) (Eventually.of_forall fun x => ?_)
  have htU : t ∈ Icc L R := Ioo_subset_Icc_self (hsub htb)
  have hm : Icc L R ∈ 𝓝 t := Icc_mem_nhds (hsub htb).1 (hsub htb).2
  have hqt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (q t) :=
    (contMDiff_slice_of_contMDiffOn hqU htU).of_le (by simp)
  have hqx : ContDiffOn ℝ ∞ (fun r => q r x) (Icc L R) :=
    contMDiffOn_iff_contDiffOn.mp (hqU.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      fun r hr => ⟨hr, mem_univ _⟩)
  have hdiff : DifferentiableWithinAt ℝ (fun r => q r x) (Icc L R) t :=
    hqx.differentiableOn (by simp) t htU
  have hres := heat_residualWithin_comp ((X i).data.S.base.metric t) q
    (hχ.of_le (by simp)) x (uniqueDiffOn_Icc hLR t htU) hqt hdiff
  simp only [derivWithin_of_mem_nhds hm] at hres
  rw [Real.norm_eq_abs]
  change |derivWithin (fun v => χ (q v x)) (Icc L R) t -
    laplacian (LeviCivita ((X i).data.S.base.metric t)) ((X i).data.S.base.metric t)
      (fun z => χ (q t z)) x| ≤ _
  rw [derivWithin_of_mem_nhds hm, hres]
  exact abs_chain_residual_le (hc1 _) (hc2 _) (normGradSqFun_nonneg _ _ _)

/-! ## The window child -/

/-- The real algebra of the pointwise heat size bound, at `n = 4`, `k = 2`. -/
theorem heatSize_real_bound {D Lap n0 n1 H N lam : ℝ} (hH : 0 ≤ H) (hlam : 0 < lam)
    (hL : (Lap - 2 * (4 - (n0 + n1))) ^ 2 ≤ 4 * H) :
    |D| + |Lap| + N ≤
      (|D| + H + 2 * (|n0 - 1| + |n1 - 1|) + lam / 2 * N ^ 2) + (5 + 1 / (2 * lam)) := by
  have h1 : |Lap - 2 * (4 - (n0 + n1))| ≤ Real.sqrt (4 * H) := Real.abs_le_sqrt hL
  have h4 : Real.sqrt (4 * H) = 2 * Real.sqrt H := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : 2 * Real.sqrt H ≤ H / 1 + 1 := two_sqrt_le_div_add hH one_pos
  rw [div_one] at h2
  have h3 : |Lap| ≤ |Lap - 2 * (4 - (n0 + n1))| + 4 + 2 * (|n0 - 1| + |n1 - 1|) := by
    have a := abs_sub_abs_le_abs_sub Lap (2 * (4 - (n0 + n1)))
    have b0 := abs_le.mp (le_refl |n0 - 1|)
    have c0 := neg_abs_le (n0 - 1)
    have c1 := neg_abs_le (n1 - 1)
    have d0 := le_abs_self (n0 - 1)
    have d1 := le_abs_self (n1 - 1)
    have e : |2 * (4 - (n0 + n1))| ≤ 4 + 2 * (|n0 - 1| + |n1 - 1|) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have h5 : N ≤ lam / 2 * N ^ 2 + 1 / (2 * lam) := by
    have hk : lam / 2 * N ^ 2 + 1 / (2 * lam) - N = (lam * N - 1) ^ 2 / (2 * lam) := by
      field_simp; ring
    have : 0 ≤ (lam * N - 1) ^ 2 / (2 * lam) := by positivity
    linarith
  linarith

section Window
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

/-- The time defect integrand `|∂ₜq|`. -/
def rowBandTimeDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  |deriv (fun s => almostRadialPotential X.data.S.base.metric X.kernel X.time 1
      X.data.basepoint y s x) t|

theorem SplitStaticRows.continuousOn_timeDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandTimeDefect (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hsub := hrows.ageBand_subset_splitInterior i
  have hsubI := prod_mono (hsub.trans Ioo_subset_Icc_self) (subset_refl (univ : Set (X i).data.M))
  have hD := (((hrows.splitBand_potential i).derivWithin_fst
    (uniqueDiffOn_Icc (hrows.splitBand_lt i)) (m := ∞) (by simp)).continuousOn).mono hsubI
  refine hD.abs.congr fun z hz => ?_
  have hm := Icc_mem_nhds (hsub hz.1).1 (hsub hz.1).2
  dsimp only [Pi.add_apply]
  rw [derivWithin_of_mem_nhds hm]
  rfl

/-- Clause `Dq` at `α = 0`, `r = 1`, `Y = A`, restricted to the age band. -/
theorem SplitStaticRows.ageBand_time_clause [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows 2 A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandTimeDefect (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e := by
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmooth i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, -, -, -, hDi, -, -, -, hDb, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hDi hDb
  exact (ageBand_integral_le he0 he (fun t => integral_nonneg fun x => abs_nonneg _) hDi).trans
    hDb

/-- Band integrals of row integrands are additive. -/
theorem SplitStaticRows.ageBand_integral_add (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (F G : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ)) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, (F t x + G t x)
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) =
      (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, F t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) +
      ∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, G t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t := by
  rw [← integral_add (hrows.ageBand_integrableOn i F hF) (hrows.ageBand_integrableOn i G hG)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    integral_add (hrows.ageBand_slice_integrable i F hF ht)
      (hrows.ageBand_slice_integrable i G hG ht)

/-- The window integrand: `|∂ₜq| + H + 2 Gram + (λ/2)|∇q|⁴`. -/
def rowBandWindowMajorant (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (lam t : ℝ) (x : X.data.M) : ℝ :=
  rowBandTimeDefect X y t x + rowBandHessDefect X y t x + 2 * rowBandGramDefect X y t x +
    lam / 2 * rowBandGradFourth X y t x

theorem SplitStaticRows.heatSize_le_majorant (hrows : SplitStaticRows 2 A X δ y)
    (hdim : Module.finrank ℝ E = 4) {lam : ℝ} (hlam : 0 < lam) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((X i).time - 2) ((X i).time - 1)) (x : (X i).data.M) :
    rowBandHeatSize (X i) (y i) t x ≤
      rowBandWindowMajorant (X i) (y i) lam t x + (5 + 1 / (2 * lam)) := by
  have hqt := contMDiff_slice_of_contMDiffOn (hrows.ageBand_potential i) ht
  have hL := laplacian_splitting_defect_sq_le ((X i).data.S.base.metric t) hqt
    (fun j => y i j t) 2 x
  rw [hdim] at hL
  simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hL
  unfold rowBandHeatSize rowBandWindowMajorant rowBandTimeDefect rowBandHessDefect
    rowBandGramDefect rowBandGramEntry rowBandGradFourth
  simp only [Fin.sum_univ_two]
  exact heatSize_real_bound (normSq0S_nonneg _ _ _ _) hlam hL

theorem SplitStaticRows.continuousOn_windowMajorant (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) (lam : ℝ) :
    ContinuousOn (Function.uncurry (rowBandWindowMajorant (X i) (y i) lam))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (((hrows.continuousOn_timeDefect i).add (hrows.continuousOn_hessDefect i)).add
    (continuousOn_const.mul (hrows.continuousOn_gramDefect i))).add
    (continuousOn_const.mul (hrows.continuousOn_gradFourth i))

end Window

theorem rowBandWindowMajorant_nonneg (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (x : X.data.M) :
    0 ≤ rowBandWindowMajorant X y lam t x := by
  unfold rowBandWindowMajorant
  exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (normSq0S_nonneg _ _ _ _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => abs_nonneg _)))
    (mul_nonneg (by positivity) (sq_nonneg _))

/-- **`RowSliceHeatSizeWindowLevelTwoStatement`**: the pointwise majorant
`|∂ₜq| + |Δq| + |∇q|² ≤ |∂ₜq| + H + 2 Gram + (λ/2)|∇q|⁴ + 5 + 1/(2λ)`, the band clauses `Dq`,
`Hq`, the Gram bound and the fourth-moment bound, and the window length. -/
theorem rowSliceHeatSizeWindow : RowSliceHeatSizeWindowLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows _htime hself η hη
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  set C : ℝ := 54001664 with hC
  set lam : ℝ := η / (4 * C) with hlam
  have hlam0 : 0 < lam := by positivity
  set k : ℝ := 5 + 1 / (2 * lam) with hkdef
  have hk : 0 < k := by positivity
  set e : ℝ := min (η / 8) (1 / 2) with hedef
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he : e ≤ 1 / 2 := min_le_right _ _
  have he8 : e ≤ η / 8 := min_le_left _ _
  refine ⟨min 1 (η / (4 * k)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have hthr := hrows.tolerance_tendsto.eventually
    (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)
  have hδsmall := hrows.tolerance_tendsto.eventually
    (ge_mem_nhds (show (0 : ℝ) < min (η / 32) (1 / 128) from lt_min (by linarith) (by norm_num)))
  filter_upwards [hthr, hδsmall] with i hi hi2 s hs d hd hsd hdh
  set ν := fun t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := Icc ((X i).time - 2) ((X i).time - 1) with hB
  have hWB : Icc s d ⊆ B := Icc_subset_Icc hs.1 hd.2
  have hPc := hrows.continuousOn_windowMajorant i lam
  have hRc := hrows.continuousOn_heatSize i
  have hTc := hrows.continuousOn_timeDefect i
  have hHc := hrows.continuousOn_hessDefect i
  have hGc : ContinuousOn (Function.uncurry fun t x => 2 * rowBandGramDefect (X i) (y i) t x)
      (B ×ˢ univ) := continuousOn_const.mul (hrows.continuousOn_gramDefect i)
  have hFc : ContinuousOn (Function.uncurry fun t x => lam / 2 * rowBandGradFourth (X i) (y i) t x)
      (B ×ˢ univ) := continuousOn_const.mul (hrows.continuousOn_gradFourth i)
  -- the band integral of the majorant
  have hband : ∫ t in B, ∫ x, rowBandWindowMajorant (X i) (y i) lam t x ∂ν t ≤
      e + e + 2 * (2 * δ i) + lam / 2 * C := by
    have hT := hrows.ageBand_time_clause hself he0 he hi
    have hH := (hrows.ageBand_radial_clauses hself he0 he hi).1
    have hG := hrows.ageBand_gramDefect_le i
    have hF := hrows.ageBand_gradFourth_le hdim hself (hi2.trans (min_le_right _ _))
    have s1 := hrows.ageBand_integral_add i
      (fun t x => rowBandTimeDefect (X i) (y i) t x + rowBandHessDefect (X i) (y i) t x +
        2 * rowBandGramDefect (X i) (y i) t x)
      (fun t x => lam / 2 * rowBandGradFourth (X i) (y i) t x) ((hTc.add hHc).add hGc) hFc
    have s2 := hrows.ageBand_integral_add i
      (fun t x => rowBandTimeDefect (X i) (y i) t x + rowBandHessDefect (X i) (y i) t x)
      (fun t x => 2 * rowBandGramDefect (X i) (y i) t x) (hTc.add hHc) hGc
    have s3 := hrows.ageBand_integral_add i _ _ hTc hHc
    beta_reduce at s1 s2 s3
    unfold rowBandWindowMajorant
    rw [s1, s2, s3]
    simp only [integral_const_mul]
    have := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ lam / 2)
    linarith
  -- the window integral
  have hPW := (hrows.ageBand_integrableOn i _ hPc).mono_set hWB
  have hwin : ∫ t in Icc s d, ∫ x, rowBandHeatSize (X i) (y i) t x ∂ν t ≤
      ∫ t in Icc s d, ((∫ x, rowBandWindowMajorant (X i) (y i) lam t x ∂ν t) + k) := by
    refine setIntegral_mono_on ((hrows.ageBand_integrableOn i _ hRc).mono_set hWB)
      (hPW.add continuous_const.integrableOn_Icc) measurableSet_Icc fun t ht => ?_
    have htb := hWB ht
    have := hrows.ageBand_prob i htb
    have iP := hrows.ageBand_slice_integrable i _ hPc htb
    calc ∫ x, rowBandHeatSize (X i) (y i) t x ∂ν t
        ≤ ∫ x, (rowBandWindowMajorant (X i) (y i) lam t x + k) ∂ν t :=
          integral_mono (hrows.ageBand_slice_integrable i _ hRc htb)
            (iP.add (integrable_const k)) fun x => hrows.heatSize_le_majorant hdim hlam0 i htb x
      _ = (∫ x, rowBandWindowMajorant (X i) (y i) lam t x ∂ν t) + k := by
          rw [integral_add iP (integrable_const k), integral_const, probReal_univ, one_smul]
  rw [integral_add hPW continuous_const.integrableOn_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hsd, smul_eq_mul] at hwin
  have hmono : ∫ t in Icc s d, ∫ x, rowBandWindowMajorant (X i) (y i) lam t x ∂ν t ≤
      ∫ t in B, ∫ x, rowBandWindowMajorant (X i) (y i) lam t x ∂ν t :=
    setIntegral_mono_set (hrows.ageBand_integrableOn i _ hPc)
      (Eventually.of_forall fun t => integral_nonneg fun x =>
        rowBandWindowMajorant_nonneg _ _ hlam0.le t x) hWB.eventuallyLE
  have hkd : (d - s) * k ≤ η / 4 := by
    have h1 : d - s ≤ η / (4 * k) := by linarith [min_le_right 1 (η / (4 * k))]
    calc (d - s) * k ≤ η / (4 * k) * k := mul_le_mul_of_nonneg_right h1 hk.le
      _ = η / 4 := by field_simp
  have hlC : lam / 2 * C = η / 8 := by rw [hlam]; field_simp; ring
  have hδ' : δ i ≤ η / 32 := hi2.trans (min_le_left _ _)
  linarith

/-! ## Assembly of the time regularity -/

/-- **`RowSliceSmallMassTimeRegularityLevelTwoStatement` over its two children.** With the
cutoff `χ` of `exists_radial_cutoff`, `ν_{tᵢ}{q ≤ s} ≤ ∫ χ(q) dν_{tᵢ}`,
`∫ χ(q) dν_{t'} ≤ ν_{t'}{q ≤ 2s}`, and the two cutoff masses differ by at most
`c ∫∫ (|∂ₜq| + |Δq| + |∇q|²) ≤ η` on the window between `tᵢ` and `t'`. -/
theorem rowSliceSmallMassTimeRegularity_of_children
    (hdrift : RowSliceCutoffMassDriftLevelTwoStatement.{u} E)
    (hwin : RowSliceHeatSizeWindowLevelTwoStatement.{u} E) :
    RowSliceSmallMassTimeRegularityLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself t ht s hs η hη
  obtain ⟨χ, hχ, h1, h0, h01, c, hc0, hc1, hc2⟩ := exists_radial_cutoff hs
  obtain ⟨h, hh0, hh1, hev⟩ := hwin hdim A X δ y hrows htime hself (η / (c + 1))
    (div_pos hη (by linarith))
  refine ⟨h, hh0, hh1, ?_⟩
  filter_upwards [hev] with i hi t' ht' hdist
  set ν := fun v => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint v with hν
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) with hq
  have hband : ∀ v, (X i).time - v ∈ Icc (1 : ℝ) 2 →
      v ∈ Icc ((X i).time - 2) ((X i).time - 1) := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hti := hband _ (ht i)
  have ht'b := hband _ ht'
  -- The cutoff masses differ by at most `η`.
  have hcη : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hdiff : rowCutoffMass (X i) (y i) χ (t i) ≤ rowCutoffMass (X i) (y i) χ t' + η := by
    rcases le_total (t i) t' with hle | hle
    · have hA := hdrift A X δ y hrows χ hχ c hc1 hc2 i (t i) hti t' ht'b hle
      have hB := hi (t i) hti t' ht'b hle (by linarith [(abs_le.mp hdist).2])
      have := (abs_le.mp hA).1
      nlinarith [mul_le_mul_of_nonneg_left hB hc0]
    · have hA := hdrift A X δ y hrows χ hχ c hc1 hc2 i t' ht'b (t i) hti hle
      have hB := hi t' ht'b (t i) hti hle (by linarith [(abs_le.mp hdist).1])
      have := (abs_le.mp hA).2
      nlinarith [mul_le_mul_of_nonneg_left hB hc0]
  -- The sandwich on each slice.
  have hsand : ∀ v ∈ Icc ((X i).time - 2) ((X i).time - 1),
      (ν v).real {x | q v x ≤ s} ≤ rowCutoffMass (X i) (y i) χ v ∧
        rowCutoffMass (X i) (y i) χ v ≤ (ν v).real {x | q v x ≤ 2 * s} := by
    intro v hv
    have := hrows.ageBand_prob i hv
    have hqv : Continuous (q v) :=
      (contMDiff_slice_of_contMDiffOn (hrows.ageBand_potential i) hv).continuous
    have hint := hrows.ageBand_slice_integrable i (fun v x => χ (q v x))
      (hχ.continuous.comp_continuousOn (hrows.ageBand_potential i).continuousOn) hv
    exact measureReal_le_integral_cutoff hqv.measurable h1 h0 h01 hint
  have hreal : (ν (t i)).real {x | q (t i) x ≤ s} ≤ (ν t').real {x | q t' x ≤ 2 * s} + η :=
    (hsand _ hti).1.trans (hdiff.trans (by linarith [(hsand _ ht'b).2]))
  have := hrows.ageBand_prob i hti
  have := hrows.ageBand_prob i ht'b
  calc ν (t i) {x | q (t i) x ≤ s}
      = ENNReal.ofReal ((ν (t i)).real {x | q (t i) x ≤ s}) :=
        (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal ((ν t').real {x | q t' x ≤ 2 * s} + η) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((ν t').real {x | q t' x ≤ 2 * s}) + ENNReal.ofReal η :=
        ENNReal.ofReal_add measureReal_nonneg hη.le
    _ = ν t' {x | q t' x ≤ 2 * s} + ENNReal.ofReal η := by
        rw [ofReal_measureReal (by finiteness)]


/-- **`RowSliceSmallMassTimeRegularityLevelTwoStatement`**, unconditionally. -/
theorem rowSliceSmallMassTimeRegularity :
    RowSliceSmallMassTimeRegularityLevelTwoStatement.{u} E :=
  rowSliceSmallMassTimeRegularity_of_children rowSliceCutoffMassDrift rowSliceHeatSizeWindow

end RicciFlow.Bamler.Structure
