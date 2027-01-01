/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Bamler.Structure.AlmostRadialHessianEnergy
import RicciFlow.Bamler.Structure.AlmostRadialEnergySmall
import RicciFlow.Bamler.Structure.AlmostRadialPairingSmall

/-! # Row-bound transfer on a window of smooth convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). The child
`RadialWindowTransferStatement` of `ConeLimitRadialWindow.lean` is closed here over
two named children:

* `RadialWindowDefectLimitStatement` (limit passage): on every window `R` of smooth
  convergence, for every compact time interval `[σ₀, σ₁] ⊆ (-η, η)` and compact chart
  set `K' ⊆ U`, the limit space-time defect integral against the limit Gaussian
  density `(4π(τ∞ - σ))^{-2} e^{-f∞(σ)}` is at most the `liminf` of the row defect
  integrals over `[t i + σ₀, t i + σ₁]`. The rows' defects are integrated against the
  conjugate kernel over the whole row, which dominates the chart image.
* `RadialWindowDefectContinuityStatement` (regularity): the three limit defects are
  jointly continuous in `(σ, z)` on the window, by joint smoothness of `f∞` and `y∞`.

Proved here: the row defect integrals over the window are eventually at most `ε`
(the row bounds `IsStrongSplittingMap.almostRadial_hessian_energy_small`,
`IsStrongSplittingMap.almostRadial_energy_defect_small` and
`IsStrongSplittingMap.almostRadial_pairing_l1_small` at radius one, whose band
`[T - ε⁻¹, T - ε]` contains the window for `ε < 2/5`), so the limit defect integrals
vanish; a continuous nonnegative defect with vanishing integrals against a positive
density on every small box vanishes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Row defects -/

namespace ClosedUnitRicciSource
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (w : Fin k → ℝ → X.data.M → ℝ)

/-- The row Hessian defect `∫ |∇²q - 2(g - Σ dyₐ ⊗ dyₐ)|² dν_s` at radius one. -/
def radialHessianDefect (s : ℝ) : ℝ :=
  ∫ x, normSq0S (X.data.S.base.metric s) x 2
    (hessTensorAt (X.data.S.base.metric s)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s) x -
      (2 : ℝ) • (metricTensor0S (X.data.S.base.metric s) x - ∑ a : Fin k,
        (differential1FormFun (I := 𝓘(ℝ, E)) (w a s) x).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (w a s) x)))
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s

/-- The row energy defect `∫ ||∇q|² - 4q| dν_s` at radius one. -/
def radialEnergyDefect (s : ℝ) : ℝ :=
  ∫ x, |normGradSqFun (X.data.S.base.metric s)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s) x -
    4 * almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s x|
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s

/-- The row pairing defect `∫ |⟨∇q, ∇yₐ⟩| dν_s` at radius one. -/
def radialPairingDefect (a : Fin k) (s : ℝ) : ℝ :=
  ∫ x, |(X.data.S.base.metric s).inner x
      (gradientFun (X.data.S.base.metric s)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s) x)
      (gradientFun (X.data.S.base.metric s) (w a s) x)|
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s

end ClosedUnitRicciSource

/-- The row defect integrated over the window `[t₀ + σ₀, t₀ + σ₁]`. -/
def rowWindowIntegral (F : ℝ → ℝ) (t₀ σ₀ σ₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (t₀ + σ₀) (t₀ + σ₁), ENNReal.ofReal (F s)

/-! ## Limit defects -/

namespace RadialWindow
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
  {K : Set (EuclideanSpace ℝ (Fin 4))}

/-- The limit Hessian defect `|∇²q∞(σ) - 2(g∞ - Σ dyₐ(σ) ⊗ dyₐ(σ))|²`. -/
def hessianDefect (R : RadialWindow L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  normSq0S L.metric x 2 (hessTensorAt L.metric (R.radialPotential σ) x -
    (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
      (differential1FormFun (I := 𝓡 4) (R.coordinate a σ) x).product
        (differential1FormFun (I := 𝓡 4) (R.coordinate a σ) x)))

/-- The limit energy defect `||∇q∞(σ)|² - 4q∞(σ)|`. -/
def energyDefect (R : RadialWindow L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  |normGradSqFun L.metric (R.radialPotential σ) x - 4 * R.radialPotential σ x|

/-- The limit pairing defect `|⟨∇q∞(σ), ∇yₐ(σ)⟩|`. -/
def pairingDefect (R : RadialWindow L c K) (a : Fin k) (σ : ℝ) (x : L.Limit) : ℝ :=
  |L.metric.inner x (gradFun L.metric (R.radialPotential σ) x)
    (gradFun L.metric (R.coordinate a σ) x)|

/-- The limit Gaussian density `(4π(τ∞ - σ))^{-2} e^{-f∞(σ)}` at time `σ`. -/
def density (R : RadialWindow L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  (4 * Real.pi * (L.age - σ))⁻¹ ^ 2 * Real.exp (-R.potential σ x)

/-- The limit space-time integral of a defect over `[σ₀, σ₁] × c⁻¹(K')` against the
limit Gaussian densities. -/
def windowIntegral (R : RadialWindow L c K) (D : ℝ → L.Limit → ℝ) (σ₀ σ₁ : ℝ)
    (K' : Set (EuclideanSpace ℝ (Fin 4))) : ℝ≥0∞ :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∫⁻ σ in Icc σ₀ σ₁, ∫⁻ x in c.symm '' K', ENNReal.ofReal (R.density σ x * D σ x)
    ∂riemannianVolumeMeasure (𝓡 4) L.Limit L.metric

end RadialWindow

/-! ## The two children -/

/-- **Child (limit passage).** On every window of smooth convergence, the limit
space-time defect integrals over `[σ₀, σ₁] × c⁻¹(K')` are at most the `liminf` of the
row defect integrals over `[t i + σ₀, t i + σ₁]`, along the window's subsequence. -/
def RadialWindowDefectLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin 4))) (R : RadialWindow L c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' →
    R.windowIntegral R.hessianDefect σ₀ σ₁ K' ≤ liminf (fun i =>
        rowWindowIntegral ((X (L.subsequence (R.subsequence i))).radialHessianDefect
          (y (L.subsequence (R.subsequence i)))) (t (L.subsequence (R.subsequence i))) σ₀ σ₁)
        atTop ∧
      R.windowIntegral R.energyDefect σ₀ σ₁ K' ≤ liminf (fun i =>
        rowWindowIntegral ((X (L.subsequence (R.subsequence i))).radialEnergyDefect
          (y (L.subsequence (R.subsequence i)))) (t (L.subsequence (R.subsequence i))) σ₀ σ₁)
        atTop ∧
      ∀ a : Fin k, R.windowIntegral (R.pairingDefect a) σ₀ σ₁ K' ≤ liminf (fun i =>
        rowWindowIntegral ((X (L.subsequence (R.subsequence i))).radialPairingDefect
          (y (L.subsequence (R.subsequence i))) a) (t (L.subsequence (R.subsequence i))) σ₀ σ₁)
        atTop

/-- **Child (joint continuity).** On every window of smooth convergence the three
limit defects are jointly continuous in `(σ, z)` on `(-η, η) × U`. -/
def RadialWindowDefectContinuityStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin 4))) (R : RadialWindow L c K),
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => R.hessianDefect p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => R.energyDefect p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd) ∧
      ∀ a : Fin k, ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => R.pairingDefect a p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd)

/-! ## The row step -/

/-- A nonnegative row defect, integrable on the band `[T - ε⁻¹, T - ε]` with integral at
most `B`, has window integral at most `B` once `ε < 2/5`. -/
theorem rowWindowIntegral_le_of_band {F : ℝ → ℝ} {T t₀ σ₀ σ₁ ε B : ℝ} (hF : ∀ s, 0 ≤ F s)
    (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) (hage : T - t₀ ∈ Icc (1 : ℝ) 2)
    (h0 : -1 / 2 < σ₀) (h1 : σ₁ < 1 / 2)
    (hi : IntegrableOn F (Icc (splittingStart T ε 1) (splittingEnd T ε 1)))
    (hb : (∫ s in (splittingStart T ε 1)..(splittingEnd T ε 1), F s) ≤ B) :
    rowWindowIntegral F t₀ σ₀ σ₁ ≤ ENNReal.ofReal B := by
  have hinv : 5 / 2 ≤ ε⁻¹ := by
    have h := mul_inv_cancel₀ hε.1.ne'
    have hle := mul_le_mul_of_nonneg_right hε.2.le (inv_nonneg.mpr hε.1.le)
    linarith only [h, hle]
  have hband : Icc (t₀ + σ₀) (t₀ + σ₁) ⊆ Icc (splittingStart T ε 1) (splittingEnd T ε 1) := by
    intro s hs
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith only [hs.1, hs.2, hage.1, hage.2, h0, h1, hinv, hε.2]
  have hab : splittingStart T ε 1 ≤ splittingEnd T ε 1 := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    linarith only [hinv, hε.2]
  unfold rowWindowIntegral
  calc ∫⁻ s in Icc (t₀ + σ₀) (t₀ + σ₁), ENNReal.ofReal (F s)
      ≤ ∫⁻ s in Icc (splittingStart T ε 1) (splittingEnd T ε 1), ENNReal.ofReal (F s) :=
        lintegral_mono_set hband
    _ = ENNReal.ofReal (∫ s in Icc (splittingStart T ε 1) (splittingEnd T ε 1), F s) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hF)).symm
    _ ≤ ENNReal.ofReal B := by
        apply ENNReal.ofReal_le_ofReal
        rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

section RowSteps
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **Row step, Hessian.** The row Hessian defects over the window are eventually small. -/
theorem SplitStaticRows.window_hessian_small (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {σ₀ σ₁ : ℝ} (h0 : -1 / 2 < σ₀)
    (h1 : σ₁ < 1 / 2) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∀ᶠ n in atTop, rowWindowIntegral ((X n).radialHessianDefect (y n)) (t n) σ₀ σ₁ ≤
      ENNReal.ofReal ε := by
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith only [hε.2]⟩
  have hthr := (almostRadialHessianThreshold_spec (Module.finrank ℝ E) hε.1).1
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hthr)] with n hn
  have hg := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular n)
  have h := (hrows.split n).almostRadial_hessian_energy_small (hself n) (hrows.static n)
    (X n).data.isSolution (X n).isKernel hg (hrows.kernel_start n) le_rfl
    (Ioo_subset_Icc_self.trans (hrows.regular n)) hε1 hn.le
  obtain ⟨hi, hb⟩ := h
  have hF (s : ℝ) : 0 ≤ (X n).radialHessianDefect (y n) s :=
    integral_nonneg fun _ => normSq0S_nonneg _ _ _ _
  have := rowWindowIntegral_le_of_band hF hε (hage n) h0 h1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      have := one_lt_inv₀ hε1.1 |>.mpr hε1.2
      linarith only [this, hε1.2])).mp hi) hb
  simpa only [one_pow, mul_one] using this

/-- **Row step, energy.** The row energy defects over the window are eventually small. -/
theorem SplitStaticRows.window_energy_small (hdim : Module.finrank ℝ E = 4)
    (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {σ₀ σ₁ : ℝ} (h0 : -1 / 2 < σ₀)
    (h1 : σ₁ < 1 / 2) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∀ᶠ n in atTop, rowWindowIntegral ((X n).radialEnergyDefect (y n)) (t n) σ₀ σ₁ ≤
      ENNReal.ofReal ε := by
  have _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith only [hε.2]⟩
  have hthr := (almostRadialEnergyThreshold_spec (Module.finrank ℝ E) A hε.1).1
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hthr)] with n hn
  have hg := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular n)
  have hanchor : -A ≤ pointedNashEntropy (X n).data.S.base.metric (X n).kernel
      ((X n).time - 1 ^ 2) (X n).time (X n).data.basepoint := by
    rw [one_pow]
    exact hrows.entropy n
  have h := (hrows.split n).almostRadial_energy_defect_small (hself n) (hrows.static n)
    (X n).data.isSolution (X n).isKernel hg (hrows.kernel_start n) le_rfl
    (Ioo_subset_Icc_self.trans (hrows.regular n)) hε1 hn.le hanchor
  obtain ⟨hi, hb⟩ := h
  have hF (s : ℝ) : 0 ≤ (X n).radialEnergyDefect (y n) s :=
    integral_nonneg fun _ => abs_nonneg _
  have := rowWindowIntegral_le_of_band hF hε (hage n) h0 h1 hi hb
  simpa only [one_pow, mul_one] using this

/-- **Row step, pairing.** The row pairing defects over the window are eventually small. -/
theorem SplitStaticRows.window_pairing_small (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {σ₀ σ₁ : ℝ} (h0 : -1 / 2 < σ₀)
    (h1 : σ₁ < 1 / 2) (a : Fin k) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∀ᶠ n in atTop, rowWindowIntegral ((X n).radialPairingDefect (y n) a) (t n) σ₀ σ₁ ≤
      ENNReal.ofReal ε := by
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith only [hε.2]⟩
  have hthr := (almostRadialPairingThreshold_spec (Module.finrank ℝ E) hε.1).1
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hthr)] with n hn
  have hg := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular n)
  have h := (hrows.split n).almostRadial_pairing_l1_small (hself n) (hrows.static n)
    (X n).data.isSolution (X n).isKernel hg (hrows.kernel_start n) le_rfl
    (Ioo_subset_Icc_self.trans (hrows.regular n)) hε1 hn.le a
  obtain ⟨hi, hb⟩ := h
  have hF (s : ℝ) : 0 ≤ (X n).radialPairingDefect (y n) a s :=
    integral_nonneg fun _ => abs_nonneg _
  have := rowWindowIntegral_le_of_band hF hε (hage n) h0 h1 hi hb
  simpa only [one_pow, mul_one] using this

end RowSteps

/-- A quantity bounded by the `liminf` of eventually `ε`-small row quantities, along a
subsequence, vanishes. -/
theorem eq_zero_of_le_liminf_rows {u : ℕ → ℝ≥0∞} {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) {q : ℝ≥0∞} (hq : q ≤ liminf (fun i => u (j i)) atTop)
    (hu : ∀ ε ∈ Ioo (0 : ℝ) (2 / 5), ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε) : q = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
  rw [zero_add]
  have hε' : min (ε : ℝ) (1 / 5) ∈ Ioo (0 : ℝ) (2 / 5) :=
    ⟨lt_min (by exact_mod_cast hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  calc q ≤ liminf (fun i => u (j i)) atTop := hq
    _ ≤ ENNReal.ofReal (min (ε : ℝ) (1 / 5)) :=
        liminf_le_of_frequently_le' (hj.eventually (hu _ hε')).frequently
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = ε := ENNReal.ofReal_coe_nnreal

/-! ## Positive density detects zeros on the window -/

namespace RadialWindow
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
  {K : Set (EuclideanSpace ℝ (Fin 4))}

/-- A nonnegative defect, jointly continuous on the window, whose space-time integrals
against the limit Gaussian densities vanish on every compact box, vanishes on the
window. -/
theorem eq_zero_of_windowIntegral (R : RadialWindow L c K) (hage : 1 ≤ L.age)
    {D : ℝ → L.Limit → ℝ} (hD0 : ∀ σ x, 0 ≤ D σ x)
    (hDc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => D p.1 (c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd))
    (hint : ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width → ∀ K' ⊆ R.nbhd, IsCompact K' →
      R.windowIntegral D σ₀ σ₁ K' = 0)
    {σ : ℝ} (hσ : σ ∈ Ioo (-R.width) R.width) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ R.nbhd) : D σ (c.symm z) = 0 := by
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 4) L.metric
  let O := Ioo (-R.width) R.width ×ˢ R.nbhd
  have hO : IsOpen O := isOpen_Ioo.prod R.nbhd_open
  have hw := R.width_le
  have hdens_pos (p : ℝ × EuclideanSpace ℝ (Fin 4)) (hp : p ∈ O) :
      0 < R.density p.1 (c.symm p.2) := by
    have hτ : 0 < 4 * Real.pi * (L.age - p.1) :=
      mul_pos (mul_pos four_pos Real.pi_pos) (by linarith only [hp.1.2, hw, hage])
    exact mul_pos (pow_pos (inv_pos.mpr hτ) 2) (Real.exp_pos _)
  have hpot : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      R.potential p.1 (c.symm p.2)) O := R.potential_smooth.continuousOn
  have hdens_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      R.density p.1 (c.symm p.2)) O := by
    refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) ?_) 2)
      (Real.continuous_exp.comp_continuousOn hpot.neg)
    intro p hp
    have hτ : 0 < 4 * Real.pi * (L.age - p.1) :=
      mul_pos (mul_pos four_pos Real.pi_pos) (by linarith only [hp.1.2, hw, hage])
    exact hτ.ne'
  let G : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun p =>
    R.density p.1 (c.symm p.2) * D p.1 (c.symm p.2)
  have hGc : ContinuousOn G O := hdens_c.mul hDc
  have hp0 : (σ, z) ∈ O := ⟨hσ, hz⟩
  by_contra hne
  have hDpos : 0 < D σ (c.symm z) := lt_of_le_of_ne (hD0 _ _) (Ne.symm hne)
  have hG0 : 0 < G (σ, z) := mul_pos (hdens_pos _ hp0) hDpos
  have hev := ((hGc.continuousAt (hO.mem_nhds hp0)).eventually
    (lt_mem_nhds (half_lt_self hG0))).and (hO.mem_nhds hp0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr
  have hbox (s : ℝ) (hs : s ∈ Icc (σ - ρ) (σ + ρ)) (w : EuclideanSpace ℝ (Fin 4))
      (hw' : w ∈ Metric.closedBall z ρ) : G (σ, z) / 2 < G (s, w) ∧ (s, w) ∈ O := by
    refine hball ?_
    have hs' : dist s σ ≤ ρ := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hs.1, hs.2]
    rw [Prod.dist_eq]
    exact max_lt (hs'.trans_lt (half_lt_self hr))
      ((Metric.mem_closedBall.mp hw').trans_lt (half_lt_self hr))
  have hzc : z ∈ Metric.closedBall z ρ := Metric.mem_closedBall_self hρ0.le
  have hσ0 : -R.width < σ - ρ := (hbox (σ - ρ) ⟨le_rfl, by linarith⟩ z hzc).2.1.1
  have hσ1 : σ + ρ < R.width := (hbox (σ + ρ) ⟨by linarith, le_rfl⟩ z hzc).2.1.2
  have hKsub : Metric.closedBall z ρ ⊆ R.nbhd := fun w hw' =>
    (hbox σ ⟨by linarith, by linarith⟩ w hw').2.2
  have hKc : IsCompact (Metric.closedBall z ρ) := isCompact_closedBall z ρ
  have hzero := hint (σ - ρ) (σ + ρ) hσ0 hσ1 _ hKsub hKc
  let S := c.symm '' Metric.closedBall z ρ
  have hS : MeasurableSet S :=
    (hKc.image_of_continuousOn (c.continuousOn_symm.mono
      (hKsub.trans R.nbhd_subset))).isClosed.measurableSet
  have hSpos : 0 < riemannianVolumeMeasure (𝓡 4) L.Limit L.metric S := by
    have hsub : Metric.ball z ρ ⊆ c.symm.source := by
      rw [c.symm_source]
      exact Metric.ball_subset_closedBall.trans (hKsub.trans R.nbhd_subset)
    have hopen := c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub
    have hpos := hopen.measure_pos (riemannianVolumeMeasure (𝓡 4) L.Limit L.metric)
      ⟨c.symm z, z, Metric.mem_ball_self hρ0, rfl⟩
    exact hpos.trans_le (measure_mono (image_mono Metric.ball_subset_closedBall))
  let C : ℝ≥0∞ := ENNReal.ofReal (G (σ, z) / 2)
  have hinner (s : ℝ) (hs : s ∈ Icc (σ - ρ) (σ + ρ)) :
      C * riemannianVolumeMeasure (𝓡 4) L.Limit L.metric S ≤
        ∫⁻ x in S, ENNReal.ofReal (R.density s x * D s x)
          ∂riemannianVolumeMeasure (𝓡 4) L.Limit L.metric := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_iff' hS).mpr (Eventually.of_forall ?_))
    rintro x ⟨w, hw', rfl⟩
    exact ENNReal.ofReal_le_ofReal (hbox s hs w hw').1.le
  have hlow : C * riemannianVolumeMeasure (𝓡 4) L.Limit L.metric S *
      volume (Icc (σ - ρ) (σ + ρ)) ≤ R.windowIntegral D (σ - ρ) (σ + ρ)
        (Metric.closedBall z ρ) := by
    unfold windowIntegral
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall hinner))
  rw [hzero] at hlow
  have hCpos : 0 < C := ENNReal.ofReal_pos.mpr (half_pos hG0)
  have hIpos : 0 < volume (Icc (σ - ρ) (σ + ρ)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hprod : 0 < C * riemannianVolumeMeasure (𝓡 4) L.Limit L.metric S *
      volume (Icc (σ - ρ) (σ + ρ)) :=
    ENNReal.mul_pos (ENNReal.mul_pos hCpos.ne' hSpos.ne').ne' hIpos.ne'
  exact absurd hlow (not_le.mpr hprod)

/-- The Hessian defect is nonnegative. -/
theorem hessianDefect_nonneg (R : RadialWindow L c K) (σ : ℝ) (x : L.Limit) :
    0 ≤ R.hessianDefect σ x := by
  unfold hessianDefect
  exact normSq0S_nonneg _ _ _ _

/-- The energy defect is nonnegative. -/
theorem energyDefect_nonneg (R : RadialWindow L c K) (σ : ℝ) (x : L.Limit) :
    0 ≤ R.energyDefect σ x :=
  abs_nonneg _

/-- The pairing defect is nonnegative. -/
theorem pairingDefect_nonneg (R : RadialWindow L c K) (a : Fin k) (σ : ℝ) (x : L.Limit) :
    0 ≤ R.pairingDefect a σ x :=
  abs_nonneg _

end RadialWindow

/-! ## The closure -/

/-- **Row-bound transfer**, closed over the limit-passage and joint-continuity
children. -/
theorem radialWindowTransfer_of_children {k : ℕ}
    (hlim : RadialWindowDefectLimitStatement.{u} E k)
    (hcont : RadialWindowDefectContinuityStatement.{u} E k) :
    RadialWindowTransferStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L c hc K R σ hσ z hz
  have hage1 : 1 ≤ L.age :=
    ge_of_tendsto L.age_converges (Eventually.of_forall fun i => (hage _).1)
  have hj : Tendsto (fun i => L.subsequence (R.subsequence i)) atTop atTop :=
    L.strictMono.tendsto_atTop.comp R.strictMono.tendsto_atTop
  obtain ⟨hcH, hcE, hcP⟩ := hcont X y t L c hc K R
  have hw := R.width_le
  have hH : R.hessianDefect σ (c.symm z) = 0 := by
    refine R.eq_zero_of_windowIntegral hage1 R.hessianDefect_nonneg hcH
      (fun σ₀ σ₁ h0 h1 K' hK' hK'c => ?_) hσ hz
    exact eq_zero_of_le_liminf_rows hj
      (hlim hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).1
      (hrows.window_hessian_small hself hage (by linarith) (by linarith))
  have hE : R.energyDefect σ (c.symm z) = 0 := by
    refine R.eq_zero_of_windowIntegral hage1 R.energyDefect_nonneg hcE
      (fun σ₀ σ₁ h0 h1 K' hK' hK'c => ?_) hσ hz
    exact eq_zero_of_le_liminf_rows hj
      (hlim hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).2.1
      (hrows.window_energy_small hdim hself hage (by linarith) (by linarith))
  have hP (a : Fin k) : R.pairingDefect a σ (c.symm z) = 0 := by
    refine R.eq_zero_of_windowIntegral hage1 (R.pairingDefect_nonneg a) (hcP a)
      (fun σ₀ σ₁ h0 h1 K' hK' hK'c => ?_) hσ hz
    exact eq_zero_of_le_liminf_rows hj
      ((hlim hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).2.2 a)
      (hrows.window_pairing_small hself hage (by linarith) (by linarith) a)
  refine ⟨?_, ?_, fun a => ?_⟩
  · unfold RadialWindow.hessianDefect at hH
    exact sub_eq_zero.mp ((normSq0S_eq_zero_iff _ _ _ _).mp hH)
  · unfold RadialWindow.energyDefect at hE
    exact sub_eq_zero.mp (abs_eq_zero.mp hE)
  · have h := hP a
    unfold RadialWindow.pairingDefect at h
    exact abs_eq_zero.mp h

end RicciFlow.Bamler.Structure
