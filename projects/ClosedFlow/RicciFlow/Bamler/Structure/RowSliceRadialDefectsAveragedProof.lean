/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceSmallRadialTailAveragedProof
import RicciFlow.Bamler.Structure.AlmostRadialConstruction
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # The time-averaged radial defects at level two

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4032) and its proof (lines 4034–4130).

* `rowSliceGradientDefectAveraged` proves `RowSliceGradientDefectAveragedLevelTwoStatement`:
  clause `Eq` of `IsStrongSplittingMap.almostRadial_homogeneous_estimates` at `α = 0`, `r = 1`,
  `Y = A`, on the band `[T - e⁻¹, T - e] ⊇ [T - 2, T - 1]`, `e ≤ 1/2`; integrability on the
  age band for every row is continuity of the integrand and weak continuity of `ν`.
* `rowSliceDriftDefectAveraged_of_children` proves
  `RowSliceDriftDefectAveragedLevelTwoStatement` over two children: the pointwise bound
  `RowSliceDriftPointwiseLevelTwoStatement` (from `4τ∇f = ∇q + 2Σ yⱼ∇yⱼ` and
  `Δq - 4 = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`), and the pairing moment child
  `RowSlicePairingMomentAveragedLevelTwoStatement` (source `eq_yi_nabq_naby`). The Hessian
  term is handled by `2√H ≤ H/b + b` and clause `Hq`, the Gram term by the strong splitting
  Gram bound, the energy term by clause `Eq`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Pointwise row integrands -/

/-- The Hessian defect `|∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|²` of the almost-radial potential. -/
def rowBandHessDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  normSq0S (X.data.S.base.metric t) x 2
    (hessTensorAt (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
      (2 : ℝ) • (metricTensor0S (X.data.S.base.metric t) x - ∑ j : Fin 2,
        (differential1FormFun (I := 𝓘(ℝ, E)) (y j t) x).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (y j t) x)))

/-- One diagonal Gram entry defect `||∇yⱼ|² - 1|`. -/
def rowBandGramEntry (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (j : Fin 2) (t : ℝ) (x : X.data.M) : ℝ :=
  |(X.data.S.base.metric t).inner x (gradientFun (X.data.S.base.metric t) (y j t) x)
    (gradientFun (X.data.S.base.metric t) (y j t) x) - 1|

/-- The diagonal Gram defect `Σⱼ ||∇yⱼ|² - 1|`. -/
def rowBandGramDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin 2, rowBandGramEntry X y j t x

/-- The gradient defect `||∇q|² - 4q|`. -/
def rowBandEnergyDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  |normGradSqFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
    4 * almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x|

/-- The weighted pairing defect `Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩|`. -/
def rowBandPairingDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin 2, |y j t x| * |(X.data.S.base.metric t).inner x
    (gradientFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x)
    (gradientFun (X.data.S.base.metric t) (y j t) x)|

/-- The drift integrand `Δ_f q - 4 + q/τ`, `Δ_f = Δ - ⟨∇f, ∇·⟩`, of `rowSliceDriftDefect`. -/
def rowBandDriftIntegrand (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  laplacian (LeviCivita (X.data.S.base.metric t)) (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
    (X.data.S.base.metric t).inner x
      (gradientFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x)
      (gradientFun (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x) -
    4 + almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x /
      (X.time - t)

/-! ## The two children of the drift defect -/

/-- **The pointwise drift bound** (Bamler III, `RF-30-arxiv-2.tex`, proof of
`Prop_construction_almost_radial`, lines 4034–4130, the identities behind `eq_nabq_8nk`). On
split static rows at `k = 2`, `n = 4`, at every time of age in `[1, 2]` and every point,
`|Δ_f q - 4 + q/τ| ≤ 2√H + 2 Σⱼ ||∇yⱼ|² - 1| + ||∇q|² - 4q| + Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩|`.

Why it is true. `q = 4τ(f - W) - Σ yⱼ²` is smooth at the slice, so `4τ∇f = ∇q + 2Σ yⱼ∇yⱼ` and
`Δ_f q - 4 + q/τ = (Δq - 4) - (|∇q|² - 4q)/(4τ) - Σ yⱼ⟨∇yⱼ, ∇q⟩/(2τ)`. With `Δq = tr ∇²q`,
`tr g = 4` and `tr(dyⱼ ⊗ dyⱼ) = |∇yⱼ|²`, `Δq - 4 = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`,
and `|tr B| ≤ √4 |B|` (Cauchy–Schwarz against `g`). Finally `τ ≥ 1`. -/
def RowSliceDriftPointwiseLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  ∀ i, ∀ t ∈ Icc ((X i).time - 2) ((X i).time - 1), ∀ x : (X i).data.M,
    |rowBandDriftIntegrand (X i) (y i) t x| ≤
      2 * Real.sqrt (rowBandHessDefect (X i) (y i) t x) + 2 * rowBandGramDefect (X i) (y i) t x +
        rowBandEnergyDefect (X i) (y i) t x + rowBandPairingDefect (X i) (y i) t x

/-- **The time-integrated weighted pairing tends to zero** (Bamler III, `RF-30-arxiv-2.tex`,
proof of `Prop_construction_almost_radial`, `eq_yi_nabq_naby`, lines 4100–4112). Along
`(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`,
`∫_{T-2}^{T-1} ∫ Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩| dν_t dt → 0`.

Why it is true. For `b > 0`, `|yⱼ| ≤ b⁻¹ + b yⱼ²`, so the integral is at most
`b⁻¹ ∫∫ |⟨∇q, ∇yⱼ⟩| + b (∫∫ |∇q|²)^{1/2} (∫∫ yⱼ⁴ |∇yⱼ|²)^{1/2}`. The first double integral
tends to zero by clause `Pq` (`eq_almost_radial_2`, `α = 0`), and the second factor is bounded by
`eq_nabq2_bound_C` and the moment bounds of `Prop_properties_splitting_map` and
`Prop_improved_L2` under the entropy budget. Let `δᵢ → 0`, then `b → 0`. -/
def RowSlicePairingMomentAveragedLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  Tendsto (fun i => ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandPairingDefect (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) atTop (𝓝 0)

/-! ## Elementary helpers -/

/-- A nonnegative sequence that is eventually below every small `e` tends to zero. -/
theorem tendsto_zero_of_eventually_le_small {F : ℕ → ℝ} (h0 : ∀ i, 0 ≤ F i)
    (h : ∀ e : ℝ, 0 < e → e ≤ 1 / 2 → ∀ᶠ i in atTop, F i ≤ e) :
    Tendsto F atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (h0 i),
    fun a ha => ?_⟩
  have hm : 0 < min (a / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  filter_upwards [h _ hm (min_le_right _ _)] with i hi
  linarith [min_le_left (a / 2) (1 / 2 : ℝ)]

/-- `2√H ≤ H/b + b` for `H ≥ 0`, `b > 0`. -/
theorem two_sqrt_le_div_add {H b : ℝ} (hH : 0 ≤ H) (hb : 0 < b) :
    2 * Real.sqrt H ≤ H / b + b := by
  have hs := Real.sq_sqrt hH
  have hsq := sq_nonneg (Real.sqrt H - b)
  rw [div_add' _ _ _ hb.ne', le_div_iff₀ hb]
  nlinarith

/-- The age band `[T - 2, T - 1]` lies in every unit band `[T - e⁻¹, T - e]`, `e ≤ 1/2`. -/
theorem ageBand_integral_le {T e : ℝ} {F : ℝ → ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2)
    (hF0 : ∀ t, 0 ≤ F t)
    (hi : IntegrableOn F (uIcc (splittingStart T e 1) (splittingEnd T e 1))) :
    ∫ t in Icc (T - 2) (T - 1), F t ≤
      ∫ t in (splittingStart T e 1)..(splittingEnd T e 1), F t := by
  have h2 : (2 : ℝ) ≤ e⁻¹ := by
    have := one_div_le_one_div_of_le he0 he
    simpa using this
  have hs : splittingStart T e 1 ≤ T - 2 := by
    simp only [splittingStart, one_pow, mul_one]; linarith
  have hd : T - 1 ≤ splittingEnd T e 1 := by
    simp only [splittingEnd, one_pow, mul_one]; linarith
  have hsd : splittingStart T e 1 ≤ splittingEnd T e 1 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [uIcc_of_le hsd] at hi
  exact intervalIntegral.integral_mono_interval hs (by linarith) hd
    (Eventually.of_forall hF0) ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hi)

/-! ## Row facts on the age band -/

section Band
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.ageBand_subset_split (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    Icc ((X i).time - 2) ((X i).time - 1) ⊆
      Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ hδ4
    simpa using this
  simp only [splittingStart, splittingEnd, one_pow, mul_one]
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem SplitStaticRows.ageBand_subset_kernel (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    Icc ((X i).time - 2) ((X i).time - 1) ⊆ Ico (X i).kernelStart (X i).time := by
  intro t ht
  have h1 := (hrows.ageBand_subset_split i ht).1
  exact ⟨(hrows.kernel_start i).trans h1, by linarith [ht.2]⟩

theorem SplitStaticRows.locallySmooth (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart (X i).time :=
  (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular i)

theorem SplitStaticRows.kernelStart_lt_time (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    (X i).kernelStart < (X i).time := by
  have h := hrows.ageBand_subset_kernel i
    (show (X i).time - 2 ∈ Icc ((X i).time - 2) ((X i).time - 1) from ⟨le_rfl, by linarith⟩)
  exact h.1.trans_lt h.2

theorem SplitStaticRows.ageBand_metric (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (X i).data.M =>
        (⟨p.2, ((X i).data.S.base.metric p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : (X i).data.M =>
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (hrows.locallySmooth i).contMDiffOn.mono (prod_mono
    (fun _ ht => ⟨(hrows.ageBand_subset_kernel i ht).1, (hrows.ageBand_subset_kernel i ht).2.le⟩)
    subset_rfl)

theorem SplitStaticRows.ageBand_coord (hrows : SplitStaticRows k A X δ y) (i : ℕ) (j : Fin k) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.split i).smooth j).mono (prod_mono (hrows.ageBand_subset_split i) subset_rfl)

theorem SplitStaticRows.ageBand_potential (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_contMDiffOn (X i).isKernel le_rfl (hrows.ageBand_subset_kernel i)
    (fun j => hrows.ageBand_coord i j) 1 _

theorem SplitStaticRows.ageBand_kernelPotential (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => kernelPotential (X i).data.S.base.metric (X i).kernel t
        (X i).time (X i).data.basepoint x))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (kernelPotential_contMDiffOn_earlier (X i).isKernel le_rfl (X i).data.basepoint).mono
    (prod_mono (hrows.ageBand_subset_kernel i) subset_rfl)

theorem SplitStaticRows.ageBand_prob (hrows : SplitStaticRows k A X δ y) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((X i).time - 2) ((X i).time - 1)) :
    IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint t) :=
  rowSlice_isProbabilityMeasure hrows (i := i) (t' := t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem SplitStaticRows.ageBand_slice_integrable (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc ((X i).time - 2) ((X i).time - 1)) :
    Integrable (F t) (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint t) := by
  have := hrows.ageBand_prob i ht
  exact (continuousOn_univ.mp (hF.uncurry_left t ht)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem SplitStaticRows.ageBand_integrableOn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ)) :
    IntegrableOn (fun t => ∫ x, F t x ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint t) (Icc ((X i).time - 2) ((X i).time - 1)) :=
  ((X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmooth i)
    (hrows.kernelStart_lt_time i) le_rfl _
    (fun _ ht => ⟨(hrows.ageBand_subset_kernel i ht).1, (hrows.ageBand_subset_kernel i ht).2.le⟩)
    F hF).integrableOn_Icc

end Band

/-! ## Continuity of the row integrands -/

section Continuity
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.continuousOn_hessDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHessDefect (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_hessian_error_sq_continuousOn (X i).data.S (X i).data.isSolution
    (X i).isKernel (hrows.locallySmooth i) (hrows.ageBand_subset_kernel i ⟨le_rfl, by linarith⟩).1
    (by linarith) (by linarith) le_rfl
    (fun t ht => (X i).domain.regular_subset (hrows.regular i
      ⟨(hrows.ageBand_subset_kernel i ht).1, (hrows.ageBand_subset_kernel i ht).2.le⟩))
    (fun j => hrows.ageBand_coord i j) 1 _

theorem SplitStaticRows.continuousOn_gramEntry (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (j : Fin 2) :
    ContinuousOn (Function.uncurry (rowBandGramEntry (X i) (y i) j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metric i) (y i j)
    (hrows.ageBand_coord i j)).sub continuousOn_const).abs

theorem SplitStaticRows.continuousOn_gramDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGramDefect (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin 2, rowBandGramEntry (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ => hrows.continuousOn_gramEntry i j

theorem SplitStaticRows.continuousOn_energyDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandEnergyDefect (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metric i) _
    (hrows.ageBand_potential i)).sub
    (continuousOn_const.mul (hrows.ageBand_potential i).continuousOn)).abs

theorem SplitStaticRows.continuousOn_pairingDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandPairingDefect (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M => ∑ j : Fin 2, |y i j z.1 z.2| *
    |((X i).data.S.base.metric z.1).inner z.2
      (gradientFun ((X i).data.S.base.metric z.1)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) z.1) z.2)
      (gradientFun ((X i).data.S.base.metric z.1) (y i j z.1) z.2)|) _
  exact continuousOn_finsetSum _ fun j _ =>
    (hrows.ageBand_coord i j).continuousOn.abs.mul
      (gradient_pairing_continuousOn_family _ (hrows.ageBand_metric i) _ (y i j)
        (hrows.ageBand_potential i) (hrows.ageBand_coord i j)).abs

theorem SplitStaticRows.continuousOn_driftIntegrand_abs (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) :
    ContinuousOn (fun z : ℝ × (X i).data.M => |rowBandDriftIntegrand (X i) (y i) z.1 z.2|)
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hq := hrows.ageBand_potential i
  have hm := hrows.ageBand_metric i
  have hL := (contMDiffOn_laplacian_of_joint_metric_within_normed _ hm hq).continuousOn
  have hP := gradient_pairing_continuousOn_family _ hm _ _ (hrows.ageBand_kernelPotential i) hq
  have hD : ContinuousOn (fun z : ℝ × (X i).data.M =>
      almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) z.1 z.2 / ((X i).time - z.1))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
    hq.continuousOn.div (continuousOn_const.sub continuousOn_fst) fun z hz => by
      have := hz.1.2
      linarith
  exact (((hL.sub hP).sub continuousOn_const).add hD).abs

end Continuity

/-! ## The radial clauses on the age band -/

section Clauses
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

/-- Clauses `Hq` and `Eq` at `α = 0`, `r = 1`, `Y = A`, restricted to the age band. -/
theorem SplitStaticRows.ageBand_radial_clauses [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows 2 A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandHessDefect (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e ∧
      (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandEnergyDefect (X i) (y i) t x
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
  obtain ⟨-, hHi, -, hEi, -, hHb, -, hEb, -, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hHi hHb hEi hEb
  exact ⟨(ageBand_integral_le he0 he
      (fun t => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) hHi).trans hHb,
    (ageBand_integral_le he0 he (fun t => integral_nonneg fun x => abs_nonneg _) hEi).trans hEb⟩

/-- The strong splitting Gram bound for one diagonal entry, restricted to the age band. -/
theorem SplitStaticRows.ageBand_gram_le (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (j : Fin 2) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGramEntry (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ δ i := by
  have hc := hrows.continuousOn_gramEntry i j
  have hint := hrows.ageBand_integrableOn i _ hc
  have hgram := (hrows.split i).gram j j
  have key : ENNReal.ofReal (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandGramEntry (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ ENNReal.ofReal (δ i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _)]
    refine le_trans ?_ hgram
    unfold splittingGramError
    simp only [↓reduceIte, inv_one, one_pow, ENNReal.ofReal_one, one_mul]
    calc _ = ∫⁻ t in Icc ((X i).time - 2) ((X i).time - 1), ∫⁻ x,
          ENNReal.ofReal (rowBandGramEntry (X i) (y i) j t x)
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            ofReal_integral_eq_lintegral_ofReal (hrows.ageBand_slice_integrable i _ hc ht)
              (Eventually.of_forall fun x => abs_nonneg _)
      _ ≤ _ := lintegral_mono_set (hrows.ageBand_subset_split i)
  exact (ENNReal.ofReal_le_ofReal_iff (hrows.tolerance_pos i).le).mp key

/-- The Gram defect on the age band is at most `2 δᵢ`. -/
theorem SplitStaticRows.ageBand_gramDefect_le (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGramDefect (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 2 * δ i := by
  have hc := hrows.continuousOn_gramEntry i
  calc _ = ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
        ((∫ x, rowBandGramEntry (X i) (y i) 0 t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t) +
        ∫ x, rowBandGramEntry (X i) (y i) 1 t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t) :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by
          simp only [rowBandGramDefect, Fin.sum_univ_two]
          exact integral_add (hrows.ageBand_slice_integrable i _ (hc 0) ht)
            (hrows.ageBand_slice_integrable i _ (hc 1) ht)
    _ = _ := integral_add (hrows.ageBand_integrableOn i _ (hc 0))
        (hrows.ageBand_integrableOn i _ (hc 1))
    _ ≤ δ i + δ i := add_le_add (hrows.ageBand_gram_le i 0) (hrows.ageBand_gram_le i 1)
    _ = 2 * δ i := by ring

end Clauses

/-! ## The gradient defect -/

/-- **`RowSliceGradientDefectAveragedLevelTwoStatement`**: clause `Eq` at `α = 0`, `r = 1`. -/
theorem rowSliceGradientDefectAveraged :
    RowSliceGradientDefectAveragedLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows _htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  refine ⟨fun i => hrows.ageBand_integrableOn i _ (hrows.continuousOn_energyDefect i),
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 he => ?_⟩
  filter_upwards [hrows.tolerance_tendsto.eventually
    (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)] with i hi
  exact (hrows.ageBand_radial_clauses hself he0 he hi).2

/-! ## The drift defect over its two children -/

/-- **`RowSliceDriftDefectAveragedLevelTwoStatement` over the pointwise bound and the pairing
moment child.** Slicewise, `D ≤ b⁻¹ ∫H + b + 2 ∫Gram + ∫E + ∫P` by `2√H ≤ H/b + b`;
integrate over the age band (length one) and let `δᵢ → 0`, then `b → 0`. -/
theorem rowSliceDriftDefectAveraged_of_children
    (hpt : RowSliceDriftPointwiseLevelTwoStatement.{u} E)
    (hpair : RowSlicePairingMomentAveragedLevelTwoStatement.{u} E) :
    RowSliceDriftDefectAveragedLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  -- notation for the four band integrals
  set ν := fun i t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := fun i => Icc ((X i).time - 2) ((X i).time - 1) with hB
  have hDint : ∀ i, IntegrableOn (rowSliceDriftDefect (X i) (y i)) (B i) := fun i =>
    hrows.ageBand_integrableOn i (fun t x => |rowBandDriftIntegrand (X i) (y i) t x|)
      (hrows.continuousOn_driftIntegrand_abs i)
  refine ⟨hDint, ?_⟩
  set aH := fun i => ∫ t in B i, ∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t with haH
  set aG := fun i => ∫ t in B i, ∫ x, rowBandGramDefect (X i) (y i) t x ∂ν i t with haG
  set aE := fun i => ∫ t in B i, ∫ x, rowBandEnergyDefect (X i) (y i) t x ∂ν i t with haE
  set aP := fun i => ∫ t in B i, ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t with haP
  have hthr : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e := fun e he0 =>
    hrows.tolerance_tendsto.eventually
      (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)
  have hH : Tendsto aH atTop (𝓝 0) :=
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) fun e he0 he =>
      (hthr e he0).mono fun i hi => (hrows.ageBand_radial_clauses hself he0 he hi).1
  have hE : Tendsto aE atTop (𝓝 0) :=
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 he =>
      (hthr e he0).mono fun i hi => (hrows.ageBand_radial_clauses hself he0 he hi).2
  have hG : Tendsto aG atTop (𝓝 0) := by
    refine squeeze_zero (fun i => setIntegral_nonneg measurableSet_Icc fun t _ =>
      integral_nonneg fun x => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (fun i => hrows.ageBand_gramDefect_le i) ?_
    simpa using hrows.tolerance_tendsto.const_mul 2
  have hP : Tendsto aP atTop (𝓝 0) := hpair hdim A X δ y hrows htime hself
  -- the band bound for each `b > 0`
  have hband : ∀ b : ℝ, 0 < b → ∀ i,
      ∫ t in B i, rowSliceDriftDefect (X i) (y i) t ≤
        aH i / b + b + 2 * aG i + aE i + aP i := by
    intro b hb i
    have hHc := hrows.continuousOn_hessDefect i
    have hGc := hrows.continuousOn_gramDefect i
    have hEc := hrows.continuousOn_energyDefect i
    have hPc := hrows.continuousOn_pairingDefect i
    have hslice : ∀ t ∈ B i, rowSliceDriftDefect (X i) (y i) t ≤
        (∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b + b +
          2 * (∫ x, rowBandGramDefect (X i) (y i) t x ∂ν i t) +
          (∫ x, rowBandEnergyDefect (X i) (y i) t x ∂ν i t) +
          ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t := by
      intro t ht
      have := hrows.ageBand_prob i ht
      have iH := hrows.ageBand_slice_integrable i _ hHc ht
      have iG := hrows.ageBand_slice_integrable i _ hGc ht
      have iE := hrows.ageBand_slice_integrable i _ hEc ht
      have iP := hrows.ageBand_slice_integrable i _ hPc ht
      have iD := hrows.ageBand_slice_integrable i
        (fun t x => |rowBandDriftIntegrand (X i) (y i) t x|)
        (hrows.continuousOn_driftIntegrand_abs i) ht
      have i1 : Integrable (fun x => rowBandHessDefect (X i) (y i) t x / b) (ν i t) :=
        iH.div_const b
      have i2 : Integrable (fun x => rowBandHessDefect (X i) (y i) t x / b + b) (ν i t) :=
        i1.add (integrable_const b)
      have i3 : Integrable (fun x => rowBandHessDefect (X i) (y i) t x / b + b +
          2 * rowBandGramDefect (X i) (y i) t x) (ν i t) := i2.add (iG.const_mul 2)
      have i4 : Integrable (fun x => rowBandHessDefect (X i) (y i) t x / b + b +
          2 * rowBandGramDefect (X i) (y i) t x + rowBandEnergyDefect (X i) (y i) t x)
          (ν i t) := i3.add iE
      have i5 : Integrable (fun x => rowBandHessDefect (X i) (y i) t x / b + b +
          2 * rowBandGramDefect (X i) (y i) t x + rowBandEnergyDefect (X i) (y i) t x +
          rowBandPairingDefect (X i) (y i) t x) (ν i t) := i4.add iP
      have hmono : rowSliceDriftDefect (X i) (y i) t ≤ ∫ x,
          (rowBandHessDefect (X i) (y i) t x / b + b + 2 * rowBandGramDefect (X i) (y i) t x +
            rowBandEnergyDefect (X i) (y i) t x + rowBandPairingDefect (X i) (y i) t x)
            ∂ν i t := by
        refine integral_mono iD i5 fun x => (hpt hdim A X δ y hrows i t ht x).trans ?_
        have h2 := two_sqrt_le_div_add (normSq0S_nonneg _ _ _ _) hb
          (H := rowBandHessDefect (X i) (y i) t x)
        linarith
      refine hmono.trans_eq ?_
      rw [integral_add i4 iP, integral_add i3 iE, integral_add i2 (iG.const_mul 2),
        integral_add i1 (integrable_const b), integral_div, integral_const_mul, integral_const,
        probReal_univ, one_smul]
    have hiH := hrows.ageBand_integrableOn i _ hHc
    have hiG := hrows.ageBand_integrableOn i _ hGc
    have hiE := hrows.ageBand_integrableOn i _ hEc
    have hiP := hrows.ageBand_integrableOn i _ hPc
    have j0 : IntegrableOn (fun _ : ℝ => b) (B i) := continuous_const.integrableOn_Icc
    have j1 : IntegrableOn (fun t => (∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b)
        (B i) := hiH.div_const b
    have j2 : IntegrableOn (fun t => (∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b + b)
        (B i) := j1.add j0
    have j3 : IntegrableOn (fun t => (∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b + b +
        2 * (∫ x, rowBandGramDefect (X i) (y i) t x ∂ν i t)) (B i) := j2.add (hiG.const_mul 2)
    have j4 : IntegrableOn (fun t => (∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b + b +
        2 * (∫ x, rowBandGramDefect (X i) (y i) t x ∂ν i t) +
        (∫ x, rowBandEnergyDefect (X i) (y i) t x ∂ν i t)) (B i) := j3.add hiE
    have j5 : IntegrableOn (fun t => (∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b + b +
        2 * (∫ x, rowBandGramDefect (X i) (y i) t x ∂ν i t) +
        (∫ x, rowBandEnergyDefect (X i) (y i) t x ∂ν i t) +
        ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t) (B i) := j4.add hiP
    calc ∫ t in B i, rowSliceDriftDefect (X i) (y i) t
        ≤ ∫ t in B i, ((∫ x, rowBandHessDefect (X i) (y i) t x ∂ν i t) / b + b +
          2 * (∫ x, rowBandGramDefect (X i) (y i) t x ∂ν i t) +
          (∫ x, rowBandEnergyDefect (X i) (y i) t x ∂ν i t) +
          ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t) :=
        setIntegral_mono_on (hDint i) j5 measurableSet_Icc hslice
      _ = aH i / b + b + 2 * aG i + aE i + aP i := by
        rw [integral_add j4 hiP, integral_add j3 hiE, integral_add j2 (hiG.const_mul 2),
          integral_add j1 j0, integral_div,
          integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
        simp only [smul_eq_mul, haH, haG, haE, haP]
        ring
  refine tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
    fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 _ => ?_
  have hS : Tendsto (fun i => aH i / (e / 2) + 2 * aG i + aE i + aP i) atTop (𝓝 0) := by
    have := (((hH.div_const (e / 2)).add (hG.const_mul 2)).add hE).add hP
    simpa using this
  filter_upwards [hS.eventually (ge_mem_nhds (half_pos he0))] with i hi
  have := hband (e / 2) (half_pos he0) i
  linarith

end RicciFlow.Bamler.Structure
