/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenTimeReg
import RicciFlow.Analysis.Heat.Evolving.ResidualEvolutionL1
import RicciFlow.Analysis.Heat.Evolving.ConjugateMeanReproduction
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Heat.SmoothKernelPhiGradient
import RicciFlow.Analysis.Cutoff.SmoothStepMass
import RicciFlow.Geometry.Operator.Hessian.SplittingTrace

/-! # The radial mass of the Claim in dimension `n` (import-clean)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_intint_bigger_la2` (line 5814) of the
Claim in `Thm_limit_from_almost_cone`, with `Prop_construction_almost_radial`
(lines 4010–4130), with `k` splitting coordinates and radial dimension `m = 2(n - k)`.

`rowSliceClaimRadialMassGen'_of_pos` proves `RowSliceClaimRadialMassLevelTwoStatementGen'` for
`0 < n`, ported from the `n = 4` files `RowSliceClaimTailKidsProof`,
`RowSliceClaimTailLeavesProof` and `RowSliceBoxChildrenProof`:

* the box defect `|□q + m|` along the pole has time integral over `[T - 3, T - 1]` tending to
  zero (`Δq - m = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`, `|tr B| ≤ √n |B|`,
  clauses `Dq`, `Hq` and the Gram bound `k δᵢ`);
* the forward Duhamel bound `∫ |q_t - ∫ q_σ dν_{·,t;σ} + m(t - σ)| dν ≤ ∫_σ^t ∫ |□q + m|`;
* the mean drift: off small mass, `∫ q_σ dν_{x,tᵢ;σ} ≥ q(x) - s/2` on the window, where the
  sign of `m` costs `|m| · 2τ'`, absorbed by the choice of `ℓ`;
* the radial mass with `τ' = ℓ²/(8n)`.

No `n = 4` proof module is imported.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator RicciFlow.Analysis
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Definitions -/

section Defs
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)

/-- The heat residual `∂ₜq - Δq` of the almost-radial potential, with the time derivative
taken within the wide band `[T - 3, T - 1]`. -/
def rowBandBoxResidualGn (r : ℝ) (x : X.data.M) : ℝ :=
  derivWithin (fun v => almostRadialPotential X.data.S.base.metric X.kernel X.time 1
      X.data.basepoint y v x) (Icc (X.time - 3) (X.time - 1)) r -
    sliceLaplacian X.data.S.base.metric r
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y r) x

/-- The box defect `|□q + m|` of the almost-radial potential, radial dimension `m`. -/
def rowBandBoxDefectGn (m r : ℝ) (x : X.data.M) : ℝ :=
  |rowBandBoxResidualGn X y r x + m|

/-- The re-pointed mean `∫ q_σ dν_{x,t;σ}` of the almost-radial potential. -/
def rowSliceRadialMeanGn (t σ : ℝ) (x : X.data.M) : ℝ :=
  ∫ z, almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y σ z
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x σ

/-- The re-pointed box defect `∫ |□q + m| dν_{x,t;r}`. -/
def rowSliceBoxMeanGn (m t r : ℝ) (x : X.data.M) : ℝ :=
  ∫ z, rowBandBoxDefectGn X y m r z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x r

/-- The window error `∫_{t-2τ'}^{t-τ'} ∫ |□q + m| dν_{x,t;r} dr`. -/
def rowSliceWindowErrorGn (m t τ' : ℝ) (x : X.data.M) : ℝ :=
  ∫ r in (t - 2 * τ')..(t - τ'), rowSliceBoxMeanGn X y m t r x

/-- The within time derivative `|∂ₜq| = |(∂ₜq - Δq) + Δq|` on the wide band. -/
def rowBandTimeDerivGn (r : ℝ) (x : X.data.M) : ℝ :=
  |rowBandBoxResidualGn X y r x + sliceLaplacian X.data.S.base.metric r
    (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y r) x|

end Defs

/-! ## Real algebra -/

/-- A window `[t - 2τ', t - τ']`, `τ' ≤ 1/2`, at a slice of age in `[1, 2]` lies in
`[T - 3, T - 1]`. -/
theorem window_subset_wideBandGn {T t τ' : ℝ} (ht : T - t ∈ Icc (1 : ℝ) 2)
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 2)) : Icc (t - 2 * τ') (t - τ') ⊆ Icc (T - 3) (T - 1) :=
  Icc_subset_Icc (by linarith [ht.2, hτ'.2]) (by linarith [ht.1, hτ'.1])

/-- The wide band `[T - 3, T - 1]` lies in every unit band `[T - e⁻¹, T - e]`, `e ≤ 1/3`. -/
theorem wideBand_integral_leGn {T e : ℝ} {F : ℝ → ℝ} (he0 : 0 < e) (he : e ≤ 1 / 3)
    (hi : IntegrableOn F (uIcc (splittingStart T e 1) (splittingEnd T e 1)))
    (hF0 : ∀ t, 0 ≤ F t) :
    ∫ t in (T - 3)..(T - 1), F t ≤
      ∫ t in (splittingStart T e 1)..(splittingEnd T e 1), F t := by
  have h3 : (3 : ℝ) ≤ e⁻¹ := by
    have := one_div_le_one_div_of_le he0 he
    simpa using this
  have hs : splittingStart T e 1 ≤ T - 3 := by
    simp only [splittingStart, one_pow, mul_one]; linarith
  have hd : T - 1 ≤ splittingEnd T e 1 := by
    simp only [splittingEnd, one_pow, mul_one]; linarith
  have hsd : splittingStart T e 1 ≤ splittingEnd T e 1 := by linarith
  rw [uIcc_of_le hsd] at hi
  exact intervalIntegral.integral_mono_interval hs (by linarith) hd
    (Eventually.of_forall hF0) ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hi)

/-- The real algebra of the pointwise box bound in dimension `n` with `k` coordinates:
`|R + 2(n - k)| ≤ |R + L| + (n H/(4b) + b) + 2 G` when `(L - 2(n - Sₙ))² ≤ n H` and
`|Sₙ - k| ≤ G`. -/
theorem box_real_boundGn {R Lap nn kk Sn H b Gs : ℝ} (hnn : 0 ≤ nn) (hH : 0 ≤ H) (hb : 0 < b)
    (hL : (Lap - 2 * (nn - Sn)) ^ 2 ≤ nn * H) (hG : |Sn - kk| ≤ Gs) :
    |R + 2 * (nn - kk)| ≤ |R + Lap| + (nn * H / (4 * b) + b) + 2 * Gs := by
  have h1 : |Lap - 2 * (nn - Sn)| ≤ Real.sqrt nn * Real.sqrt H := by
    rw [← Real.sqrt_mul hnn]
    exact Real.abs_le_sqrt hL
  have h2 := sqrt_mul_sqrt_le_mul_div_add hnn hH hb
  have key : R + 2 * (nn - kk) = (R + Lap) - (Lap - 2 * (nn - Sn)) + 2 * (Sn - kk) := by ring
  rw [key]
  have a0 := abs_le.mp (le_refl |R + Lap|)
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp hG
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

/-- The integral of a real function is at most that of its positive part. -/
theorem integral_le_integral_max_zeroGn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hf.pos_part fun x => le_max_left _ _
  · rw [integral_undef hf]
    exact integral_nonneg fun x => le_max_right _ _

/-! ## Row facts on the wide band -/

section Wide
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.wideBand_subsetGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    Icc ((X i).time - 3) ((X i).time - 1) ⊆
      Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ hδ4
    simpa using this
  simp only [splittingStart, splittingEnd, one_pow, mul_one]
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem SplitStaticRows.wideBand_subset_kernelGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) : Icc ((X i).time - 3) ((X i).time - 1) ⊆ Ico (X i).kernelStart (X i).time :=
  fun σ hσ =>
  ⟨(hrows.kernel_start i).trans (hrows.wideBand_subsetGn i hσ).1, by linarith [hσ.2]⟩

theorem SplitStaticRows.wideBand_coordGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (j : Fin k) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.split i).smooth j).mono (prod_mono (hrows.wideBand_subsetGn i) subset_rfl)

theorem SplitStaticRows.wideBand_potentialGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_contMDiffOn (X i).isKernel le_rfl (hrows.wideBand_subset_kernelGn i)
    (fun j => hrows.wideBand_coordGn i j) 1 _

theorem SplitStaticRows.wideBand_metricGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (X i).data.M =>
        (⟨p.2, ((X i).data.S.base.metric p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : (X i).data.M =>
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  (hrows.locallySmoothGn i).contMDiffOn.mono (prod_mono
    (fun _ ht => ⟨(hrows.wideBand_subset_kernelGn i ht).1,
      (hrows.wideBand_subset_kernelGn i ht).2.le⟩) subset_rfl)

theorem SplitStaticRows.continuousOn_boxResidualGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) : ContinuousOn (Function.uncurry (rowBandBoxResidualGn (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  (contMDiffOn_heat_residual_within _ (uniqueDiffOn_Icc (by linarith))
    (hrows.wideBand_metricGn i) (hrows.wideBand_potentialGn i)).continuousOn

theorem SplitStaticRows.continuousOn_boxDefectGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (m : ℝ) : ContinuousOn (Function.uncurry (rowBandBoxDefectGn (X i) (y i) m))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.continuousOn_boxResidualGn i).add continuousOn_const).abs

/-- Moving re-pointed means of band-continuous tests are continuous strictly before the
slice. -/
theorem SplitStaticRows.continuousOn_slice_movingGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) (x : (X i).data.M)
    {J : Set ℝ} (hJ : J ⊆ Icc ((X i).time - 3) ((X i).time - 1)) (hJt : ∀ r ∈ J, r < t i)
    (f : ℝ → (X i).data.M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ)) :
    ContinuousOn (fun r => ∫ z, f r z
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) J :=
  (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmoothGn i)
    (hrows.kernelStart_lt_slice hage i) (by linarith [(hage i).1]) x
    (fun r hr => ⟨(hrows.wideBand_subset_kernelGn i (hJ hr)).1, (hJt r hr).le⟩) f
    (hf.mono (prod_mono hJ subset_rfl))

/-- Moving pole means of band-continuous tests are continuous on the wide band. -/
theorem SplitStaticRows.wideBand_movingGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ)) :
    ContinuousOn (fun r => ∫ x, F r x ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint r) (Icc ((X i).time - 3) ((X i).time - 1)) :=
  (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmoothGn i)
    (hrows.kernelStart_lt_timeGn i) le_rfl _
    (fun _ hr => ⟨(hrows.wideBand_subset_kernelGn i hr).1,
      (hrows.wideBand_subset_kernelGn i hr).2.le⟩) F hF

/-- The pole's box mean is continuous on the wide band. -/
theorem SplitStaticRows.continuousOn_poleBoxMeanGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (m : ℝ) : ContinuousOn (fun r => rowSliceBoxMeanGn (X i) (y i) m (X i).time r
      (X i).data.basepoint) (Icc ((X i).time - 3) ((X i).time - 1)) :=
  hrows.wideBand_movingGn i _ (hrows.continuousOn_boxDefectGn i m)

/-- Re-pointed box means at a band time before the slice: continuity and reproduction. -/
theorem SplitStaticRows.sliceBoxMean_factsGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) (m : ℝ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) (hrt : r < t i) :
    Continuous (rowSliceBoxMeanGn (X i) (y i) m (t i) r) ∧
      (∫ x, rowSliceBoxMeanGn (X i) (y i) m (t i) r x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint (t i)) =
        rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint :=
  (X i).isKernel.continuous_and_integral_conjugate_mean
    (hrows.wideBand_subset_kernelGn i hr).1 hrt (by linarith [(hage i).1]) le_rfl _
    (continuousOn_univ.mp ((hrows.continuousOn_boxDefectGn i m).uncurry_left r hr))
    (X i).data.basepoint

/-- Re-pointed radial means at a band time before the slice are continuous. -/
theorem SplitStaticRows.continuous_radialMeanGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {σ : ℝ}
    (hσ : σ ∈ Icc ((X i).time - 3) ((X i).time - 1)) (hσt : σ < t i) :
    Continuous (rowSliceRadialMeanGn (X i) (y i) (t i) σ) :=
  ((X i).isKernel.continuous_and_integral_conjugate_mean
    (hrows.wideBand_subset_kernelGn i hσ).1 hσt (by linarith [(hage i).1]) le_rfl _
    (continuousOn_univ.mp ((hrows.wideBand_potentialGn i).continuousOn.uncurry_left σ hσ))
    (X i).data.basepoint).1

theorem SplitStaticRows.wideBand_gramEntryGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (j : Fin k) :
    ContinuousOn (Function.uncurry (rowBandGramEntryGen (X i) (y i) j))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.wideBand_metricGn i) (y i j)
    (hrows.wideBand_coordGn i j)).sub continuousOn_const).abs

theorem SplitStaticRows.wideBand_gramDefectGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGramDefectGen (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin k, rowBandGramEntryGen (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ => hrows.wideBand_gramEntryGn i j

theorem SplitStaticRows.wideBand_hessDefectGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHessDefectGen (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_hessian_error_sq_continuousOn (X i).data.S (X i).data.isSolution
    (X i).isKernel (hrows.locallySmoothGn i)
    (hrows.wideBand_subset_kernelGn i ⟨le_rfl, by linarith⟩).1
    (by linarith) (by linarith) le_rfl
    (fun t ht => (X i).domain.regular_subset (hrows.regular i
      ⟨(hrows.wideBand_subset_kernelGn i ht).1, (hrows.wideBand_subset_kernelGn i ht).2.le⟩))
    (fun j => hrows.wideBand_coordGn i j) 1 _

theorem SplitStaticRows.wideBand_timeDerivGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandTimeDerivGn (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.continuousOn_boxResidualGn i).add (contMDiffOn_laplacian_of_joint_metric_within_normed
    _ (hrows.wideBand_metricGn i) (hrows.wideBand_potentialGn i)).continuousOn).abs

theorem SplitStaticRows.wideBand_probGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) :
    IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint r) :=
  (X i).isKernel.isProbabilityMeasure_conjugate (hrows.wideBand_subset_kernelGn i hr).1
    (hrows.wideBand_subset_kernelGn i hr).2.le le_rfl (X i).data.basepoint

theorem SplitStaticRows.wideBand_slice_integrableGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ))
    {r : ℝ} (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) :
    Integrable (F r) (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint r) := by
  have := hrows.wideBand_probGn i hr
  exact (continuousOn_univ.mp (hF.uncurry_left r hr)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The strong splitting Gram bound for one diagonal entry on the wide band. -/
theorem SplitStaticRows.wideBand_gram_leGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (j : Fin k) :
    (∫ t in Icc ((X i).time - 3) ((X i).time - 1), ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ δ i := by
  have hc := hrows.wideBand_gramEntryGn i j
  have hint := (hrows.wideBand_movingGn i _ hc).integrableOn_Icc (μ := volume)
  have hgram := (hrows.split i).gram j j
  have key : ENNReal.ofReal (∫ t in Icc ((X i).time - 3) ((X i).time - 1),
      ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ ENNReal.ofReal (δ i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _)]
    refine le_trans ?_ hgram
    unfold splittingGramError
    simp only [↓reduceIte, inv_one, one_pow, ENNReal.ofReal_one, one_mul]
    calc _ = ∫⁻ t in Icc ((X i).time - 3) ((X i).time - 1), ∫⁻ x,
          ENNReal.ofReal (rowBandGramEntryGen (X i) (y i) j t x)
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            ofReal_integral_eq_lintegral_ofReal (hrows.wideBand_slice_integrableGn i _ hc ht)
              (Eventually.of_forall fun x => abs_nonneg _)
      _ ≤ _ := lintegral_mono_set (hrows.wideBand_subsetGn i)
  exact (ENNReal.ofReal_le_ofReal_iff (hrows.tolerance_pos i).le).mp key

/-- The Gram defect on the wide band is at most `k δᵢ`. -/
theorem SplitStaticRows.wideBand_gramDefect_leGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    (∫ t in ((X i).time - 3)..((X i).time - 1), ∫ x, rowBandGramDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ k * δ i := by
  have hc := hrows.wideBand_gramEntryGn i
  have hI (j : Fin k) := (hrows.wideBand_movingGn i _ (hc j)).integrableOn_Icc (μ := volume)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have h1 : (∫ t in Icc ((X i).time - 3) ((X i).time - 1),
      ∫ x, rowBandGramDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) =
      ∫ t in Icc ((X i).time - 3) ((X i).time - 1), ∑ j : Fin k,
        ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by
      unfold rowBandGramDefectGen
      exact integral_finsetSum _ fun j _ => hrows.wideBand_slice_integrableGn i _ (hc j) ht
  rw [h1, integral_finsetSum _ fun j _ => hI j]
  calc _ ≤ ∑ _j : Fin k, δ i := Finset.sum_le_sum fun j _ => hrows.wideBand_gram_leGn i j
    _ = k * δ i := by simp

/-- The pointwise box bound on the wide band. -/
theorem SplitStaticRows.wideBand_box_pointwiseGn {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hrows : SplitStaticRows k A X δ y) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) (x : (X i).data.M) {b : ℝ} (hb : 0 < b) :
    rowBandBoxDefectGn (X i) (y i) (radialDimGen n k) r x ≤ rowBandTimeDerivGn (X i) (y i) r x +
      (n * rowBandHessDefectGen (X i) (y i) r x / (4 * b) + b) +
      2 * rowBandGramDefectGen (X i) (y i) r x := by
  have hqt := contMDiff_slice_of_contMDiffOnGn (hrows.wideBand_potentialGn i) hr
  have hL := laplacian_splitting_defect_sq_le ((X i).data.S.base.metric r) hqt
    (fun j => y i j r) 2 x
  rw [hdim] at hL
  set g := (X i).data.S.base.metric r with hg
  have hG : |∑ j : Fin k, normGradSqFun g (y i j r) x - (k : ℝ)| ≤
      rowBandGramDefectGen (X i) (y i) r x := by
    have he : ∑ j : Fin k, normGradSqFun g (y i j r) x - (k : ℝ) =
        ∑ j : Fin k, (normGradSqFun g (y i j r) x - 1) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [he]
    exact Finset.abs_sum_le_sum_abs _ _
  have hmain := box_real_boundGn (R := rowBandBoxResidualGn (X i) (y i) r x)
    (Nat.cast_nonneg n) (normSq0S_nonneg _ _ _ _) hb hL hG
  unfold rowBandBoxDefectGn rowBandTimeDerivGn radialDimGen rowBandHessDefectGen
  exact hmain

/-- The slice box bound at a wide-band time. -/
theorem SplitStaticRows.wideBand_box_sliceGn {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hrows : SplitStaticRows k A X δ y) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) {b : ℝ} (hb : 0 < b) :
    rowSliceBoxMeanGn (X i) (y i) (radialDimGen n k) (X i).time r (X i).data.basepoint ≤
      (∫ x, rowBandTimeDerivGn (X i) (y i) r x ∂conjugateKernelMeasure (X i).data.S.base.metric
        (X i).kernel (X i).time (X i).data.basepoint r) +
      (n * (∫ x, rowBandHessDefectGen (X i) (y i) r x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint r) / (4 * b) + b) +
      2 * ∫ x, rowBandGramDefectGen (X i) (y i) r x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint r := by
  have := hrows.wideBand_probGn i hr
  have hB := hrows.wideBand_slice_integrableGn i _
    (hrows.continuousOn_boxDefectGn i (radialDimGen n k)) hr
  have hD := hrows.wideBand_slice_integrableGn i _ (hrows.wideBand_timeDerivGn i) hr
  have hH := hrows.wideBand_slice_integrableGn i _ (hrows.wideBand_hessDefectGn i) hr
  have hG := hrows.wideBand_slice_integrableGn i _ (hrows.wideBand_gramDefectGn i) hr
  set ν := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint r with hν
  set D := rowBandTimeDerivGn (X i) (y i) r with hDdef
  set H := rowBandHessDefectGen (X i) (y i) r with hHdef
  set G := rowBandGramDefectGen (X i) (y i) r with hGdef
  have hHb : Integrable (fun x => n * H x / (4 * b)) ν := (hH.const_mul _).div_const _
  have hc : Integrable (fun _ : (X i).data.M => b) ν := integrable_const b
  have h1 : Integrable (fun x => n * H x / (4 * b) + b) ν := hHb.add hc
  have h2 : Integrable (fun x => D x + (n * H x / (4 * b) + b)) ν := hD.add h1
  have h3 : Integrable (fun x => 2 * G x) ν := hG.const_mul 2
  have hm : (∫ x, rowBandBoxDefectGn (X i) (y i) (radialDimGen n k) r x ∂ν) ≤
      ∫ x, (D x + (n * H x / (4 * b) + b) + 2 * G x) ∂ν :=
    integral_mono hB (h2.add h3) fun x => hrows.wideBand_box_pointwiseGn hdim i hr x hb
  have e1 : (∫ x, (D x + (n * H x / (4 * b) + b) + 2 * G x) ∂ν) =
      (∫ x, (D x + (n * H x / (4 * b) + b)) ∂ν) + ∫ x, 2 * G x ∂ν := integral_add h2 h3
  have e2 : (∫ x, (D x + (n * H x / (4 * b) + b)) ∂ν) =
      (∫ x, D x ∂ν) + ∫ x, (n * H x / (4 * b) + b) ∂ν :=
    integral_add hD h1
  have e3 : (∫ x, (n * H x / (4 * b) + b) ∂ν) =
      (∫ x, n * H x / (4 * b) ∂ν) + ∫ _x, b ∂ν := integral_add hHb hc
  have e4 : (∫ x, n * H x / (4 * b) ∂ν) = n * (∫ x, H x ∂ν) / (4 * b) := by
    rw [integral_div, integral_const_mul]
  have e5 : (∫ _x, b ∂ν) = b := by simp
  have e6 : (∫ x, 2 * G x ∂ν) = 2 * ∫ x, G x ∂ν := integral_const_mul 2 G
  rw [e1, e2, e3, e4, e5, e6] at hm
  exact hm

end Wide

/-! ## The two box children -/

/-- **The forward Duhamel bound for the box defect** (line 5814, `□q ≈ -m`). On split static
rows, for `T - 3 ≤ σ < t ≤ T - 1`,
`∫ |q_t - ∫ q_σ dν_{·,t;σ} + m(t - σ)| dν_{pole;t} ≤ ∫_σ^t ∫ |□q + m| dν_{pole;r} dr`. -/
theorem SplitStaticRows.boxDuhamelGn {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (m : ℝ) (i : ℕ) {σ t : ℝ} (hσ : (X i).time - 3 ≤ σ) (hσt : σ < t)
    (ht : t ≤ (X i).time - 1) :
    (∫ x, |almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) t x - rowSliceRadialMeanGn (X i) (y i) t σ x + m * (t - σ)|
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) ≤
      ∫ r in σ..t, rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint := by
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) with hqdef
  let u : ℝ → (X i).data.M → ℝ := fun r x => q r x - m * (σ - r)
  have hband : Icc σ t ⊆ Icc ((X i).time - 3) ((X i).time - 1) :=
    Icc_subset_Icc hσ ht
  have hqb := hrows.wideBand_potentialGn i
  have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (X i).data.M => m * (σ - p.1)) (Icc σ t ×ˢ univ) :=
    (contMDiff_const.mul (contMDiff_const.sub contMDiff_fst)).contMDiffOn
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc σ t ×ˢ univ) :=
    (hqb.mono (prod_mono hband subset_rfl)).sub hlin
  have hσa : (X i).kernelStart ≤ σ :=
    (hrows.wideBand_subset_kernelGn i ⟨hσ, by linarith⟩).1
  have htT : t < (X i).time := by linarith
  have h := conjugate_integral_abs_sub_kernelEvolution_le_heat_residual (X i).isKernel
    (hrows.locallySmoothGn i) hσa hσt.le htT le_rfl (X i).data.basepoint u hu
  have hus : u σ = q σ := by funext x; simp only [u, sub_self, mul_zero, sub_zero]
  rw [hus] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change |q t x - rowSliceRadialMeanGn (X i) (y i) t σ x + m * (t - σ)| =
      |q t x - m * (σ - t) - kernelEvolution (X i).data.S.base.metric (X i).kernel σ (q σ) t x|
    rw [(X i).isKernel.kernelEvolution_eq_integral hσa hσt.le htT.le x (q σ)]
    unfold rowSliceRadialMeanGn
    congr 1
    ring
  · refine intervalIntegral.integral_congr_Ioo_of_le hσt.le fun r hr => ?_
    unfold rowSliceBoxMeanGn rowBandBoxDefectGn rowBandBoxResidualGn
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hrb : r ∈ Ioo ((X i).time - 3) ((X i).time - 1) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hqt : DifferentiableAt ℝ (fun v => q v x) r :=
      ((hqb.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun v hv => ⟨hv, mem_univ x⟩)).contDiffOn.contDiffAt
          (Icc_mem_nhds hrb.1 hrb.2)).differentiableAt (by simp)
    have hc : HasDerivAt (fun v : ℝ => m * (σ - v)) (-m) r := by
      simpa only [id_eq, mul_neg, mul_one] using ((hasDerivAt_id r).const_sub σ).const_mul m
    have hd1 : derivWithin (fun v => u v x) (Icc σ t) r = deriv (fun v => q v x) r + m := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      have h2 : HasDerivAt (fun v => q v x - m * (σ - v)) (deriv (fun v => q v x) r - -m) r :=
        hqt.hasDerivAt.sub hc
      change deriv (fun v => q v x - m * (σ - v)) r = _
      rw [h2.deriv]
      ring
    have hd2 : derivWithin (fun v => q v x) (Icc ((X i).time - 3) ((X i).time - 1)) r =
        deriv (fun v => q v x) r :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hrb.1 hrb.2)
    have hsp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (q r) :=
      contMDiff_slice_of_contMDiffOnGn hqb (Ioo_subset_Icc_self hrb)
    have hL : sliceLaplacian (X i).data.S.base.metric r (u r) x =
        sliceLaplacian (X i).data.S.base.metric r (q r) x :=
      laplacian_sub_const (LeviCivita _) _ (m * (σ - r))
        (fun z => hsp.mdifferentiableAt (by simp)) x
    beta_reduce
    rw [hd1, hL]
    change _ = |derivWithin (fun v => q v x) (Icc ((X i).time - 3) ((X i).time - 1)) r -
      sliceLaplacian (X i).data.S.base.metric r (q r) x + m|
    rw [hd2]
    congr 1
    ring

/-- **The box defect along the pole tends to zero** (`Prop_construction_almost_radial`,
clauses `Dq`, `Hq`, and the Gram bound). Along `(k, δᵢ, 1)`-split, static and selfsimilar rows
in dimension `n > 0`, `∫_{T-3}^{T-1} ∫ |□q + 2(n - k)| dν_{pole;r} dr → 0`. -/
theorem rowSliceBoxDefectBandGn {n k : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 0 < n)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) :
    Tendsto (fun i => ∫ r in ((X i).time - 3)..((X i).time - 1),
      rowSliceBoxMeanGn (X i) (y i) (radialDimGen n k) (X i).time r (X i).data.basepoint)
      atTop (𝓝 0) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine tendsto_zero_of_forall_small_eventually_le (fun i => intervalIntegral.integral_nonneg
    (by linarith) fun r _ => integral_nonneg fun z => abs_nonneg _) fun ε hε0 hε => ?_
  set e : ℝ := ε ^ 2 / (8 * ((n : ℝ) + 1)) with hedef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have he0 : 0 < e := by positivity
  have hεe : e ≤ ε / 16 := by
    rw [hedef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have he3 : e ≤ 1 / 3 := by linarith
  have hb : 0 < ε / 8 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  filter_upwards [hrows.tolerance_tendsto.eventually
      (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1),
    hrows.tolerance_tendsto.eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < ε / (16 * ((k : ℝ) + 1))))]
    with i hsm hδ
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmoothGn i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, hHi, -, -, hDi, hHb, -, -, hDb, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hHi hHb hDi hDb
  have hband : (X i).time - 3 ≤ (X i).time - 1 := by linarith
  let ν := fun r => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint r
  let Dm : ℝ → ℝ := fun r => ∫ x, rowBandTimeDerivGn (X i) (y i) r x ∂ν r
  let Hm : ℝ → ℝ := fun r => ∫ x, rowBandHessDefectGen (X i) (y i) r x ∂ν r
  let Gm : ℝ → ℝ := fun r => ∫ x, rowBandGramDefectGen (X i) (y i) r x ∂ν r
  set c : ℝ := n / (4 * (ε / 8)) with hcdef
  have hDc : ContinuousOn Dm (Icc ((X i).time - 3) ((X i).time - 1)) :=
    hrows.wideBand_movingGn i _ (hrows.wideBand_timeDerivGn i)
  have hHc : ContinuousOn Hm (Icc ((X i).time - 3) ((X i).time - 1)) :=
    hrows.wideBand_movingGn i _ (hrows.wideBand_hessDefectGn i)
  have hGc : ContinuousOn Gm (Icc ((X i).time - 3) ((X i).time - 1)) :=
    hrows.wideBand_movingGn i _ (hrows.wideBand_gramDefectGn i)
  have iD : IntervalIntegrable Dm volume ((X i).time - 3) ((X i).time - 1) :=
    hDc.intervalIntegrable_of_Icc hband
  have iHb : IntervalIntegrable (fun r => c * Hm r) volume ((X i).time - 3)
      ((X i).time - 1) := (continuousOn_const.mul hHc).intervalIntegrable_of_Icc hband
  have ic : IntervalIntegrable (fun _ : ℝ => ε / 8) volume ((X i).time - 3) ((X i).time - 1) :=
    intervalIntegrable_const
  have i1 : IntervalIntegrable (fun r => c * Hm r + ε / 8) volume ((X i).time - 3)
      ((X i).time - 1) := iHb.add ic
  have i2 : IntervalIntegrable (fun r => Dm r + (c * Hm r + ε / 8)) volume
      ((X i).time - 3) ((X i).time - 1) := iD.add i1
  have i3 : IntervalIntegrable (fun r => 2 * Gm r) volume ((X i).time - 3) ((X i).time - 1) :=
    (continuousOn_const.mul hGc).intervalIntegrable_of_Icc hband
  have hm : (∫ r in ((X i).time - 3)..((X i).time - 1),
      rowSliceBoxMeanGn (X i) (y i) (radialDimGen n k) (X i).time r (X i).data.basepoint) ≤
      ∫ r in ((X i).time - 3)..((X i).time - 1), (Dm r + (c * Hm r + ε / 8) + 2 * Gm r) :=
    intervalIntegral.integral_mono_on hband
      ((hrows.continuousOn_poleBoxMeanGn i _).intervalIntegrable_of_Icc hband) (i2.add i3)
      fun r hr => by
        have h := hrows.wideBand_box_sliceGn hdim i hr hb
        have hce : (n : ℝ) * Hm r / (4 * (ε / 8)) = c * Hm r := by
          rw [hcdef]; ring
        change _ ≤ Dm r + ((n : ℝ) * Hm r / (4 * (ε / 8)) + ε / 8) + 2 * Gm r at h
        rw [hce] at h
        exact h
  have e1 : (∫ r in ((X i).time - 3)..((X i).time - 1),
      (Dm r + (c * Hm r + ε / 8) + 2 * Gm r)) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), (Dm r + (c * Hm r + ε / 8))) +
        ∫ r in ((X i).time - 3)..((X i).time - 1), 2 * Gm r :=
    intervalIntegral.integral_add i2 i3
  have e2 : (∫ r in ((X i).time - 3)..((X i).time - 1), (Dm r + (c * Hm r + ε / 8))) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), Dm r) +
        ∫ r in ((X i).time - 3)..((X i).time - 1), (c * Hm r + ε / 8) :=
    intervalIntegral.integral_add iD i1
  have e3 : (∫ r in ((X i).time - 3)..((X i).time - 1), (c * Hm r + ε / 8)) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), c * Hm r) +
        ∫ _r in ((X i).time - 3)..((X i).time - 1), ε / 8 :=
    intervalIntegral.integral_add iHb ic
  have e4 : (∫ r in ((X i).time - 3)..((X i).time - 1), c * Hm r) =
      c * ∫ r in ((X i).time - 3)..((X i).time - 1), Hm r :=
    intervalIntegral.integral_const_mul c Hm
  have e5 : (∫ _r in ((X i).time - 3)..((X i).time - 1), ε / 8) = ε / 4 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have e6 : (∫ r in ((X i).time - 3)..((X i).time - 1), 2 * Gm r) =
      2 * ∫ r in ((X i).time - 3)..((X i).time - 1), Gm r :=
    intervalIntegral.integral_const_mul 2 Gm
  rw [e1, e2, e3, e4, e5, e6] at hm
  have hDeq : (∫ r in ((X i).time - 3)..((X i).time - 1), Dm r) =
      ∫ r in ((X i).time - 3)..((X i).time - 1), ∫ x,
        |deriv (fun s => almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time
          1 (X i).data.basepoint (y i) s x) r| ∂ν r := by
    refine intervalIntegral.integral_congr_Ioo_of_le hband fun r hr => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change |derivWithin _ _ r - _ + _| = _
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2), sub_add_cancel]
  have hD' : (∫ r in ((X i).time - 3)..((X i).time - 1), Dm r) ≤ e := by
    rw [hDeq]
    exact (wideBand_integral_leGn he0 he3 hDi
      (fun t => integral_nonneg fun x => abs_nonneg _)).trans hDb
  have hH' : (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r) ≤ e :=
    (wideBand_integral_leGn he0 he3 hHi
      (fun t => integral_nonneg fun x => normSq0S_nonneg _ _ _ _)).trans hHb
  have hG' : (∫ r in ((X i).time - 3)..((X i).time - 1), Gm r) ≤ k * δ i :=
    hrows.wideBand_gramDefect_leGn i
  have hc0 : 0 ≤ c := by positivity
  have hcH : c * (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r) ≤ ε / 4 := by
    have h1 : c * (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r) ≤ c * e :=
      mul_le_mul_of_nonneg_left hH' hc0
    have h2 : c * e = n * ε / (4 * ((n : ℝ) + 1)) := by
      rw [hcdef, hedef]; field_simp
    have h3 : (n : ℝ) * ε / (4 * ((n : ℝ) + 1)) ≤ ε / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hkδ : (k : ℝ) * δ i ≤ ε / 16 := by
    have h1 : (k : ℝ) * δ i ≤ ((k : ℝ) + 1) * (ε / (16 * ((k : ℝ) + 1))) := by
      have := (hrows.tolerance_pos i).le
      nlinarith
    have h2 : ((k : ℝ) + 1) * (ε / (16 * ((k : ℝ) + 1))) = ε / 16 := by
      field_simp
    linarith
  nlinarith

/-! ## The window and the mean drift -/

section Drift
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- **The drift inside the window** (strictly before the slice). For `σ` in the window,
`∫ q_σ dν_{x,tᵢ;σ} ≥ ∫ q_{tᵢ-τ'} dν_{x,tᵢ;tᵢ-τ'} - E(x) + m (tᵢ - τ' - σ)`, by the conjugate
residual identity and `□q ≤ |□q + m| - m`. -/
theorem SplitStaticRows.window_drift_leGn (hrows : SplitStaticRows k A X δ y) {t : ℕ → ℝ}
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (m : ℝ) {τ' : ℝ}
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 2))
    (i : ℕ) (x : (X i).data.M) {σ : ℝ} (hσ : σ ∈ Icc (t i - 2 * τ') (t i - τ')) :
    rowSliceRadialMeanGn (X i) (y i) (t i) (t i - τ') x -
        rowSliceWindowErrorGn (X i) (y i) m (t i) τ' x + m * (t i - τ' - σ) ≤
      rowSliceRadialMeanGn (X i) (y i) (t i) σ x := by
  have hW := window_subset_wideBandGn (hage i) hτ'
  have ha := hage i
  have hτ := hτ'.1
  have htT : t i ≤ (X i).time := by linarith [ha.1]
  have hWt : ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), r < t i := fun r hr => by linarith [hr.2]
  have hE0 (r : ℝ) : 0 ≤ rowSliceBoxMeanGn (X i) (y i) m (t i) r x :=
    integral_nonneg fun z => abs_nonneg _
  have hEint : IntervalIntegrable (fun r => rowSliceBoxMeanGn (X i) (y i) m (t i) r x) volume
      (t i - 2 * τ') (t i - τ') :=
    (hrows.continuousOn_slice_movingGn hage i x hW hWt _
      (hrows.continuousOn_boxDefectGn i m)).intervalIntegrable_of_Icc (by linarith)
  have hmono : (∫ r in σ..(t i - τ'), rowSliceBoxMeanGn (X i) (y i) m (t i) r x) ≤
      rowSliceWindowErrorGn (X i) (y i) m (t i) τ' x := by
    unfold rowSliceWindowErrorGn
    exact intervalIntegral.integral_mono_interval hσ.1 hσ.2 le_rfl
      (Eventually.of_forall fun r => hE0 r) hEint
  rcases hσ.2.eq_or_lt with heq | hlt
  · rw [heq, intervalIntegral.integral_same] at hmono
    rw [heq]
    have : m * (t i - τ' - (t i - τ')) = 0 := by ring
    linarith
  have hJ : Icc σ (t i - τ') ⊆ Icc (t i - 2 * τ') (t i - τ') := Icc_subset_Icc hσ.1 le_rfl
  have hJt : ∀ r ∈ Icc σ (t i - τ'), r < t i := fun r hr => hWt r (hJ hr)
  have hσa : (X i).kernelStart ≤ σ := (hrows.wideBand_subset_kernelGn i (hW hσ)).1
  have hres := conjugate_integral_heat_residual_eq_sub (X i).isKernel (hrows.locallySmoothGn i)
    hσa hlt (by linarith : t i - τ' < t i) htT
    (by linarith : (X i).time - 3 < (X i).time - 1)
    (fun r hr => ⟨(hrows.wideBand_subset_kernelGn i hr).1,
      (hrows.wideBand_subset_kernelGn i hr).2.le⟩) (hJ.trans hW) x _
    (hrows.wideBand_potentialGn i)
  change (∫ r in σ..(t i - τ'), ∫ z, rowBandBoxResidualGn (X i) (y i) r z
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) =
    rowSliceRadialMeanGn (X i) (y i) (t i) (t i - τ') x -
      rowSliceRadialMeanGn (X i) (y i) (t i) σ x at hres
  have hRc := hrows.continuousOn_slice_movingGn hage i x (hJ.trans hW) hJt _
    (hrows.continuousOn_boxResidualGn i)
  have hBc : ContinuousOn (fun r => rowSliceBoxMeanGn (X i) (y i) m (t i) r x)
      (Icc σ (t i - τ')) := hrows.continuousOn_slice_movingGn hage i x (hJ.trans hW) hJt _
    (hrows.continuousOn_boxDefectGn i m)
  have hBc' : ContinuousOn (fun r => rowSliceBoxMeanGn (X i) (y i) m (t i) r x - m)
      (Icc σ (t i - τ')) := hBc.sub continuousOn_const
  have hle : (∫ r in σ..(t i - τ'), ∫ z, rowBandBoxResidualGn (X i) (y i) r z
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) ≤
      ∫ r in σ..(t i - τ'), (rowSliceBoxMeanGn (X i) (y i) m (t i) r x - m) := by
    refine intervalIntegral.integral_mono_on hlt.le (hRc.intervalIntegrable_of_Icc hlt.le)
      (hBc'.intervalIntegrable_of_Icc hlt.le) fun r hr => ?_
    have hrb := hW (hJ hr)
    have hP := (X i).isKernel.isProbabilityMeasure_conjugate
      (hrows.wideBand_subset_kernelGn i hrb).1 (hJt r hr).le htT x
    have hc := continuousOn_univ.mp ((hrows.continuousOn_boxResidualGn i).uncurry_left r hrb)
    have hi1 : Integrable (rowBandBoxResidualGn (X i) (y i) r)
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun z => |rowBandBoxResidualGn (X i) (y i) r z + m| - m)
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) :=
      (((hc.add continuous_const).abs).sub continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun z => |rowBandBoxResidualGn (X i) (y i) r z + m|)
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) :=
      ((hc.add continuous_const).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmon := integral_mono hi1 hi2 fun z => by
      have := le_abs_self (rowBandBoxResidualGn (X i) (y i) r z + m)
      change rowBandBoxResidualGn (X i) (y i) r z ≤
        |rowBandBoxResidualGn (X i) (y i) r z + m| - m
      linarith
    rw [integral_sub hi3 (integrable_const m)] at hmon
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmon
    unfold rowSliceBoxMeanGn rowBandBoxDefectGn
    exact hmon
  rw [intervalIntegral.integral_sub (hBc.intervalIntegrable_of_Icc hlt.le)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hle
  have : (t i - τ' - σ) * m = m * (t i - τ' - σ) := by ring
  linarith

/-- **The window error is small in slice mass** (Tonelli and the reproduction formula,
strictly before the slice): `ν_{pole;tᵢ}{E ≥ c} ≤ c⁻¹ ∫_{window} ∫ |□q + m| dν_{pole;r} dr`. -/
theorem SplitStaticRows.windowError_mass_leGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (m : ℝ) {τ' : ℝ}
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 2)) (i : ℕ) {c : ℝ} (hc : 0 < c) :
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) {x | c ≤ rowSliceWindowErrorGn (X i) (y i) m (t i) τ' x} ≤
      ENNReal.ofReal ((∫ r in (t i - 2 * τ')..(t i - τ'),
        rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint) / c) := by
  have hW := window_subset_wideBandGn (hage i) hτ'
  have ha := hage i
  have hτ := hτ'.1
  have hle : t i - 2 * τ' ≤ t i - τ' := by linarith
  have hWt : ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), r < t i := fun r hr => by linarith [hr.2]
  have htT : t i ≤ (X i).time := by linarith [ha.1]
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  obtain ⟨P, hPc, hPmem, hPeq⟩ : ∃ P : ℝ → ℝ, Continuous P ∧
      (∀ r, P r ∈ Icc (t i - 2 * τ') (t i - τ')) ∧
      ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), P r = r :=
    ⟨fun r => projIcc _ _ hle r, continuous_subtype_val.comp continuous_projIcc,
      fun r => (projIcc _ _ hle r).2, fun r hr => by simp only [projIcc_of_mem hle hr]⟩
  have hfacts (r : ℝ) (hr : r ∈ Icc (t i - 2 * τ') (t i - τ')) :=
    hrows.sliceBoxMean_factsGn hage i m (hW hr) (hWt r hr)
  have hGc (x : (X i).data.M) :
      Continuous (fun r => rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x) :=
    (hrows.continuousOn_slice_movingGn hage i x hW hWt _
      (hrows.continuousOn_boxDefectGn i m)).comp_continuous hPc hPmem
  have hG0 (r : ℝ) (x : (X i).data.M) : 0 ≤ rowSliceBoxMeanGn (X i) (y i) m (t i) r x :=
    integral_nonneg fun z => abs_nonneg _
  have hGm : Measurable (Function.uncurry fun r x =>
      rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun r x => rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x) hGc
      (fun r => (hfacts (P r) (hPmem r)).1.measurable)
  have hsw : Measurable fun z : (X i).data.M × ℝ =>
      ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P z.2) z.1) :=
    (hGm.comp measurable_swap).ennreal_ofReal
  have hΦm : Measurable fun x => ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
      ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x) :=
    Measurable.lintegral_prod_right' hsw
  have hEl (x : (X i).data.M) :
      ENNReal.ofReal (rowSliceWindowErrorGn (X i) (y i) m (t i) τ' x) =
      ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
        ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x) := by
    have hE : rowSliceWindowErrorGn (X i) (y i) m (t i) τ' x =
        ∫ r in Ioc (t i - 2 * τ') (t i - τ'), rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x := by
      unfold rowSliceWindowErrorGn
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [hPeq r (Ioc_subset_Icc_self hr)]
    rw [hE]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hGc x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun r => hG0 _ x)
  have hswap : (∫⁻ x, (∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
      ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x))
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) =
      ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'), ∫⁻ x,
        ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x)
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i) :=
    lintegral_lintegral_swap (by exact hsw.aemeasurable)
  have hpole := ((hrows.continuousOn_poleBoxMeanGn i m).mono hW).integrableOn_Icc
    (μ := volume)
  have hinner : (∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'), ∫⁻ x,
        ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x)
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)) =
      ENNReal.ofReal (∫ r in (t i - 2 * τ')..(t i - τ'),
        rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint) := by
    rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
      (hpole.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun r => integral_nonneg fun z => abs_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr' := Ioc_subset_Icc_self hr
    rw [hPeq r hr', ← (hfacts r hr').2, ofReal_integral_eq_lintegral_ofReal
      ((hfacts r hr').1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun x => hG0 r x)]
  calc _ ≤ conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) {x | ENNReal.ofReal c ≤
          ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
          ENNReal.ofReal (rowSliceBoxMeanGn (X i) (y i) m (t i) (P r) x)} :=
        measure_mono fun x hx => by
          change ENNReal.ofReal c ≤ _
          rw [← hEl x]
          exact ENNReal.ofReal_le_ofReal hx
    _ ≤ _ := meas_ge_le_lintegral_div hΦm.aemeasurable
        (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
    _ = _ := by rw [hswap, hinner, ENNReal.ofReal_div_of_pos hc]

/-- **Window integrability.** For `τ' ∈ (0, 1/2]` the averaged positive part
`σ ↦ ∫ q_σ⁺ dν_{x,tᵢ;σ}` is interval integrable on `[tᵢ - 2τ', tᵢ - τ']`. -/
theorem SplitStaticRows.window_intervalIntegrableGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {τ' : ℝ}
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 2)) (i : ℕ) (x : (X i).data.M) :
    IntervalIntegrable (fun σ => ∫ z, max (almostRadialPotential (X i).data.S.base.metric
        (X i).kernel (X i).time 1 (X i).data.basepoint (y i) σ z) 0
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ)
      volume (t i - 2 * τ') (t i - τ') := by
  have hW := window_subset_wideBandGn (hage i) hτ'
  have hWt : ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), r < t i := fun r hr => by
    linarith [hr.2, hτ'.1]
  have hf : ContinuousOn (Function.uncurry fun σ z => max (almostRadialPotential
      (X i).data.S.base.metric (X i).kernel (X i).time 1 (X i).data.basepoint (y i) σ z) 0)
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
    (ContinuousOn.sup (hrows.wideBand_potentialGn i).continuousOn continuousOn_const).congr
      fun _ _ => rfl
  exact (hrows.continuousOn_slice_movingGn hage i x hW hWt _ hf).intervalIntegrable_of_Icc
    (by linarith [hτ'.1])

/-- **The mean drift of `q` along the slice kernels** (`eq_intint_bigger_la2`, line 5814). For
`s > 0`, `η > 0` and `τ' ∈ (0, 1/2]` with `|m| · 2τ' ≤ s/4`, eventually the slices give mass at
most `η` to the points `x` with `∫ q_σ dν_{x,tᵢ;σ} < q_{tᵢ}(x) - s/2` for some `σ` in the window
`[tᵢ - 2τ', tᵢ - τ']`. Off the window-error tail and the Duhamel tail (thresholds `s/8`),
`∫ q_σ dν_{x,tᵢ;σ} ≥ q_{tᵢ}(x) - D - E + m(tᵢ - σ) > q_{tᵢ}(x) - s/2`. -/
theorem SplitStaticRows.claimMeanDriftGn {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 0 < n) (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {s : ℝ} (hs : 0 < s)
    {η : ℝ} (hη : 0 < η) {τ' : ℝ} (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 2))
    (hmτ : |radialDimGen n k| * (2 * τ') ≤ s / 4) :
    ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ∃ σ ∈ Icc (t i - 2 * τ') (t i - τ'),
        ∫ z, almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) σ z
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ <
        almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) (t i) x - s / 2} ≤
      ENNReal.ofReal η := by
  set m := radialDimGen n k with hmdef
  have hc : 0 < η * s / 16 := by positivity
  filter_upwards [(rowSliceBoxDefectBandGn hdim hn hrows hself).eventually (gt_mem_nhds hc)]
    with i hi
  obtain ⟨ha1, ha2⟩ := hage i
  have hτ := hτ'.1
  have hτ1 := hτ'.2
  have htT : t i ≤ (X i).time := by linarith
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hW := window_subset_wideBandGn (hage i) hτ'
  have hp0 (r : ℝ) : 0 ≤ rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint :=
    integral_nonneg fun z => abs_nonneg _
  have hpI := (hrows.continuousOn_poleBoxMeanGn i m).intervalIntegrable_of_Icc (μ := volume)
    (by linarith : (X i).time - 3 ≤ (X i).time - 1)
  have hm1 : (∫ r in (t i - 2 * τ')..(t i - τ'),
      rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint) ≤
      ∫ r in ((X i).time - 3)..((X i).time - 1),
        rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun r => hp0 r) hpI
  have hm2 : (∫ r in (t i - τ')..(t i),
      rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint) ≤
      ∫ r in ((X i).time - 3)..((X i).time - 1),
        rowSliceBoxMeanGn (X i) (y i) m (X i).time r (X i).data.basepoint :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun r => hp0 r) hpI
  have hE := hrows.windowError_mass_leGn hage m hτ' i (c := s / 8) (by positivity)
  have hD := hrows.boxDuhamelGn m i (σ := t i - τ') (t := t i) (by linarith) (by linarith)
    (by linarith)
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  have htb : t i ∈ Icc ((X i).time - 3) ((X i).time - 1) := ⟨by linarith, by linarith⟩
  have hqc := continuousOn_univ.mp ((hrows.wideBand_potentialGn i).continuousOn.uncurry_left
    (t i) htb)
  have hFc := hrows.continuous_radialMeanGn hage i (hW ⟨by linarith, le_rfl⟩)
    (by linarith : t i - τ' < t i)
  have hDc : Continuous (fun x => |almostRadialPotential (X i).data.S.base.metric
      (X i).kernel (X i).time 1 (X i).data.basepoint (y i) (t i) x -
      rowSliceRadialMeanGn (X i) (y i) (t i) (t i - τ') x + m * (t i - (t i - τ'))|) :=
    ((hqc.sub hFc).add continuous_const).abs
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _)
    (hDc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) (s / 8)
  have hreal : (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)).real {x | s / 8 ≤
        |almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x -
          rowSliceRadialMeanGn (X i) (y i) (t i) (t i - τ') x + m * (t i - (t i - τ'))|} ≤
      η / 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < s / 8)
    linarith
  have hsub : {x | ∃ σ ∈ Icc (t i - 2 * τ') (t i - τ'),
      ∫ z, almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) σ z
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ <
      almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x - s / 2} ⊆
      {x | s / 8 ≤ rowSliceWindowErrorGn (X i) (y i) m (t i) τ' x} ∪
      {x | s / 8 ≤ |almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x -
          rowSliceRadialMeanGn (X i) (y i) (t i) (t i - τ') x + m * (t i - (t i - τ'))|} := by
    intro x hx
    obtain ⟨σ, hσ, hlt⟩ := hx
    have hdr := hrows.window_drift_leGn hage m hτ' i x hσ
    change rowSliceRadialMeanGn (X i) (y i) (t i) σ x < _ at hlt
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
    have habs := le_abs_self (almostRadialPotential (X i).data.S.base.metric (X i).kernel
      (X i).time 1 (X i).data.basepoint (y i) (t i) x -
      rowSliceRadialMeanGn (X i) (y i) (t i) (t i - τ') x + m * (t i - (t i - τ')))
    have hm0 : -(s / 4) ≤ m * (t i - σ) := by
      have h1 : |m * (t i - σ)| ≤ |m| * (2 * τ') := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [hσ.2], by linarith [hσ.1]⟩) (abs_nonneg m)
      linarith [neg_abs_le (m * (t i - σ))]
    have hsplit : m * (t i - (t i - τ')) + m * (t i - τ' - σ) = m * (t i - σ) := by ring
    linarith [hno.1, hno.2]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        refine add_le_add (hE.trans (ENNReal.ofReal_le_ofReal ?_))
          ((ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal hreal))
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Drift

/-! ## The radial mass -/

/-- **`RowSliceClaimRadialMassLevelTwoStatementGen'` in positive dimension.** With
`ℓ = min (1/2) (s / (2(|m| + 1)))` and `τ' = ℓ²/(8n) ≤ ℓ²/8`, one has `ℓ² ≤ s/2` and
`|m| · 2τ' ≤ s/4`; off the drift tail, a point with `q > s` has
`∫ q₊ dν_{x,tᵢ;σ} ≥ ∫ q dν_{x,tᵢ;σ} ≥ q(x) - s/2 > s/2` on the whole window, so the window
average is `≥ s/2 ≥ ℓ²`. -/
theorem rowSliceClaimRadialMassGen'_of_pos {n k : ℕ} (hn : 0 < n) :
    RowSliceClaimRadialMassLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows _htime hself t hage η hη s hs
  set m := radialDimGen n k with hmdef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 0 < |m| + 1 := by positivity
  set ℓ : ℝ := min (1 / 2) (s / (2 * (|m| + 1))) with hℓdef
  have hℓ0 : 0 < ℓ := lt_min (by norm_num) (by positivity)
  have hℓ1 : ℓ ≤ 1 / 2 := min_le_left _ _
  have hℓs : ℓ ≤ s / (2 * (|m| + 1)) := min_le_right _ _
  have hℓsq : ℓ ^ 2 ≤ ℓ / 2 := by nlinarith
  have hℓm : (|m| + 1) * ℓ ≤ s / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|m| + 1))).mp hℓs
    linarith
  have hℓ2 : ℓ ^ 2 ≤ s / 2 := by nlinarith [abs_nonneg m]
  set τ' : ℝ := ℓ ^ 2 / (8 * (n : ℝ)) with hτ'def
  have hτpos : 0 < τ' := by positivity
  have hτle : τ' ≤ ℓ ^ 2 / 8 := by
    rw [hτ'def]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hτpos, by nlinarith⟩
  have hmτ : |m| * (2 * τ') ≤ s / 4 := by
    have h1 : |m| * (2 * τ') ≤ |m| * (ℓ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h2 : |m| * ℓ ^ 2 ≤ |m| * (ℓ / 2) := mul_le_mul_of_nonneg_left hℓsq (abs_nonneg m)
    nlinarith [abs_nonneg m]
  refine ⟨ℓ, ⟨hℓ0, by linarith⟩, ?_⟩
  filter_upwards [hrows.claimMeanDriftGn hdim hn hself hage hs hη hτ' hmτ] with i hi
  refine le_trans (measure_mono ?_) hi
  intro x hx
  obtain ⟨hq, havg⟩ := hx
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  refine (not_le.mpr havg) ?_
  have hlow : ∀ σ ∈ Icc (t i - 2 * τ') (t i - τ'), s / 2 ≤
      ∫ z, max (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) σ z) 0
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ := by
    intro σ hσ
    have h := hnot σ hσ
    have h' := integral_le_integral_max_zeroGn
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ)
      (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) σ)
    linarith
  have hab : t i - 2 * τ' ≤ t i - τ' := by linarith
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hrows.window_intervalIntegrableGn hage hτ' i x) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : t i - τ' - (t i - 2 * τ') = τ' := by ring
  rw [hlen] at hmono
  rw [le_inv_mul_iff₀ hτpos]
  nlinarith

end RicciFlow.Bamler.Structure
