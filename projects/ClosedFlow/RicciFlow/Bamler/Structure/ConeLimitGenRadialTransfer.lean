/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadialWindow
import RicciFlow.Bamler.Structure.ConeLimitRadialDefects

/-! # Row-bound transfer on a window of smooth convergence, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` mirror of
`ConeLimitRadialTransfer` and of the window part of `ConeLimitRadialDefects`.
`radialWindowTransferGen_of_chartConvergence` closes `RadialWindowTransferStatementGen` over
the single child `RadialWindowChartConvergenceStatementGen`:

* the row defect integrals over the window are eventually at most `ε` (the row bounds
  `IsStrongSplittingMap.almostRadial_hessian_energy_small`,
  `IsStrongSplittingMap.almostRadial_energy_defect_small`,
  `IsStrongSplittingMap.almostRadial_pairing_l1_small` at radius one, which are dimension
  generic; the four-dimensional row steps `SplitStaticRows.window_hessian_small` and
  `SplitStaticRows.window_pairing_small` are reused, and the energy step only needs
  `dim ≠ 0`, `SplitStaticRows.window_energy_smallGen`);
* the limit defects are jointly continuous (`radialWindowDefectContinuityGen`);
* a continuous nonnegative defect whose integrals against the positive limit Gaussian
  density `(4π(τ∞ - σ))^{-n/2} e^{-f∞(σ)}` vanish on every small box vanishes;
* the limit passage (`radialWindowDefectLimitGen_of_children`) from the chart child.

The only change in the numerics is the normalization `(4πτ)^{-2} → heatNormalizationGen n τ
= (4πτ)^{-n/2}`, which is positive and continuous for `τ > 0`
(`heatNormalizationGen_pos`, `continuousOn_heatNormalizationGen`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The normalization `(4πτ)^{-n/2}` -/

/-- The normalization is positive for positive time. -/
theorem heatNormalizationGen_pos {n : ℕ} {τ : ℝ} (hτ : 0 < τ) : 0 < heatNormalizationGen n τ :=
  Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) _

/-- The normalization is continuous for positive time. -/
theorem continuousOn_heatNormalizationGen (n : ℕ) :
    ContinuousOn (heatNormalizationGen n) (Ioi 0) := by
  intro τ hτ
  have hτ' : (0 : ℝ) < τ := hτ
  have hx : 4 * Real.pi * τ ≠ 0 := by positivity
  unfold heatNormalizationGen
  exact ((continuousAt_const.mul continuousAt_id).inv₀ hx).rpow_const
    (Or.inr (by positivity)) |>.continuousWithinAt

/-- In dimension `n` a positive kernel is `(4π(T - s))^{-n/2} e^{-f}` with its potential. -/
theorem heatNormalizationGen_mul_exp_neg_kernelPotential {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (hdim : Module.finrank ℝ F = n) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {s T : ℝ} {p q : M} (hK : 0 < K p T q s) (hT : 0 < T - s) :
    heatNormalizationGen n (T - s) * Real.exp (-kernelPotential g K s T p q) = K p T q s := by
  have hx : 0 < 4 * Real.pi * (T - s) := by positivity
  unfold heatNormalizationGen kernelPotential
  rw [hdim, Real.rpow_def_of_pos (inv_pos.mpr hx), Real.log_inv, ← Real.exp_add]
  convert Real.exp_log hK using 2
  ring

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Limit defects -/

namespace RadialWindowGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
  {K : Set (EuclideanSpace ℝ (Fin n))}

/-- The limit Hessian defect `|∇²q∞(σ) - 2(g∞ - Σ dyₐ(σ) ⊗ dyₐ(σ))|²`. -/
def hessianDefect (R : RadialWindowGen L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  normSq0S L.metric x 2 (hessTensorAt L.metric (R.radialPotential σ) x -
    (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
      (differential1FormFun (I := 𝓡 n) (R.coordinate a σ) x).product
        (differential1FormFun (I := 𝓡 n) (R.coordinate a σ) x)))

/-- The limit energy defect `||∇q∞(σ)|² - 4q∞(σ)|`. -/
def energyDefect (R : RadialWindowGen L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  |normGradSqFun L.metric (R.radialPotential σ) x - 4 * R.radialPotential σ x|

/-- The limit pairing defect `|⟨∇q∞(σ), ∇yₐ(σ)⟩|`. -/
def pairingDefect (R : RadialWindowGen L c K) (a : Fin k) (σ : ℝ) (x : L.Limit) : ℝ :=
  |L.metric.inner x (gradFun L.metric (R.radialPotential σ) x)
    (gradFun L.metric (R.coordinate a σ) x)|

/-- The limit Gaussian density `(4π(τ∞ - σ))^{-n/2} e^{-f∞(σ)}` at time `σ`. -/
def density (R : RadialWindowGen L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  heatNormalizationGen n (L.age - σ) * Real.exp (-R.potential σ x)

/-- The limit space-time integral of a defect over `[σ₀, σ₁] × c⁻¹(K')` against the
limit Gaussian densities. -/
def windowIntegral (R : RadialWindowGen L c K) (D : ℝ → L.Limit → ℝ) (σ₀ σ₁ : ℝ)
    (K' : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∫⁻ σ in Icc σ₀ σ₁, ∫⁻ x in c.symm '' K', ENNReal.ofReal (R.density σ x * D σ x)
    ∂riemannianVolumeMeasure (𝓡 n) L.Limit L.metric

end RadialWindowGen

/-! ## The two children -/

/-- **Child (limit passage).** On every window of smooth convergence, the limit
space-time defect integrals over `[σ₀, σ₁] × c⁻¹(K')` are at most the `liminf` of the
row defect integrals over `[t i + σ₀, t i + σ₁]`, along the window's subsequence. -/
def RadialWindowDefectLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (R : RadialWindowGen L c K),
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
def RadialWindowDefectContinuityStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (R : RadialWindowGen L c K),
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => R.hessianDefect p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => R.energyDefect p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd) ∧
      ∀ a : Fin k, ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => R.pairingDefect a p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd)


/-! ## The row step -/

section RowSteps
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **Row step, energy.** The row energy defects over the window are eventually small; only
`dim ≠ 0` is used (`SplitStaticRows.window_energy_small` with the dimension hypothesis
weakened). -/
theorem SplitStaticRows.window_energy_smallGen (hE : Module.finrank ℝ E ≠ 0)
    (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {σ₀ σ₁ : ℝ} (h0 : -1 / 2 < σ₀)
    (h1 : σ₁ < 1 / 2) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∀ᶠ n in atTop, rowWindowIntegral ((X n).radialEnergyDefect (y n)) (t n) σ₀ σ₁ ≤
      ENNReal.ofReal ε := by
  have _ : NeZero (Module.finrank ℝ E) := ⟨hE⟩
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

end RowSteps

/-! ## Positive density detects zeros on the window -/

namespace RadialWindowGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
  {K : Set (EuclideanSpace ℝ (Fin n))}

/-- A nonnegative defect, jointly continuous on the window, whose space-time integrals
against the limit Gaussian densities vanish on every compact box, vanishes on the
window. -/
theorem eq_zero_of_windowIntegral (R : RadialWindowGen L c K) (hage : 1 ≤ L.age)
    {D : ℝ → L.Limit → ℝ} (hD0 : ∀ σ x, 0 ≤ D σ x)
    (hDc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => D p.1 (c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd))
    (hint : ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width → ∀ K' ⊆ R.nbhd, IsCompact K' →
      R.windowIntegral D σ₀ σ₁ K' = 0)
    {σ : ℝ} (hσ : σ ∈ Ioo (-R.width) R.width) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ R.nbhd) : D σ (c.symm z) = 0 := by
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 n) L.metric
  let O := Ioo (-R.width) R.width ×ˢ R.nbhd
  have hO : IsOpen O := isOpen_Ioo.prod R.nbhd_open
  have hw := R.width_le
  have hdens_pos (p : ℝ × EuclideanSpace ℝ (Fin n)) (hp : p ∈ O) :
      0 < R.density p.1 (c.symm p.2) := by
    exact mul_pos (heatNormalizationGen_pos (by linarith only [hp.1.2, hw, hage]))
      (Real.exp_pos _)
  have hpot : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      R.potential p.1 (c.symm p.2)) O := R.potential_smooth.continuousOn
  have hdens_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      R.density p.1 (c.symm p.2)) O := by
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn hpot.neg)
    refine (continuousOn_heatNormalizationGen n).comp (by fun_prop) fun p hp => ?_
    exact mem_Ioi.mpr (by linarith only [hp.1.2, hw, hage])
  let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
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
  have hbox (s : ℝ) (hs : s ∈ Icc (σ - ρ) (σ + ρ)) (w : EuclideanSpace ℝ (Fin n))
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
  have hSpos : 0 < riemannianVolumeMeasure (𝓡 n) L.Limit L.metric S := by
    have hsub : Metric.ball z ρ ⊆ c.symm.source := by
      rw [c.symm_source]
      exact Metric.ball_subset_closedBall.trans (hKsub.trans R.nbhd_subset)
    have hopen := c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub
    have hpos := hopen.measure_pos (riemannianVolumeMeasure (𝓡 n) L.Limit L.metric)
      ⟨c.symm z, z, Metric.mem_ball_self hρ0, rfl⟩
    exact hpos.trans_le (measure_mono (image_mono Metric.ball_subset_closedBall))
  let C : ℝ≥0∞ := ENNReal.ofReal (G (σ, z) / 2)
  have hinner (s : ℝ) (hs : s ∈ Icc (σ - ρ) (σ + ρ)) :
      C * riemannianVolumeMeasure (𝓡 n) L.Limit L.metric S ≤
        ∫⁻ x in S, ENNReal.ofReal (R.density s x * D s x)
          ∂riemannianVolumeMeasure (𝓡 n) L.Limit L.metric := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_iff' hS).mpr (Eventually.of_forall ?_))
    rintro x ⟨w, hw', rfl⟩
    exact ENNReal.ofReal_le_ofReal (hbox s hs w hw').1.le
  have hlow : C * riemannianVolumeMeasure (𝓡 n) L.Limit L.metric S *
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
  have hprod : 0 < C * riemannianVolumeMeasure (𝓡 n) L.Limit L.metric S *
      volume (Icc (σ - ρ) (σ + ρ)) :=
    ENNReal.mul_pos (ENNReal.mul_pos hCpos.ne' hSpos.ne').ne' hIpos.ne'
  exact absurd hlow (not_le.mpr hprod)

/-- The Hessian defect is nonnegative. -/
theorem hessianDefect_nonneg (R : RadialWindowGen L c K) (σ : ℝ) (x : L.Limit) :
    0 ≤ R.hessianDefect σ x := by
  unfold hessianDefect
  exact normSq0S_nonneg _ _ _ _

/-- The energy defect is nonnegative. -/
theorem energyDefect_nonneg (R : RadialWindowGen L c K) (σ : ℝ) (x : L.Limit) :
    0 ≤ R.energyDefect σ x :=
  abs_nonneg _

/-- The pairing defect is nonnegative. -/
theorem pairingDefect_nonneg (R : RadialWindowGen L c K) (a : Fin k) (σ : ℝ) (x : L.Limit) :
    0 ≤ R.pairingDefect a σ x :=
  abs_nonneg _

end RadialWindowGen

/-! ## The closure -/

/-- **Row-bound transfer**, closed over the limit-passage and joint-continuity
children. -/
theorem radialWindowTransferGen_of_children {n k : ℕ}
    (hlim : RadialWindowDefectLimitStatementGen.{u} E n k)
    (hcont : RadialWindowDefectContinuityStatementGen.{u} E n k) :
    RadialWindowTransferStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows hself t hage L c hc K R σ hσ z hz
  have hE : Module.finrank ℝ E ≠ 0 := by omega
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
      (hlim hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).1
      (hrows.window_hessian_small hself hage (by linarith) (by linarith))
  have hE : R.energyDefect σ (c.symm z) = 0 := by
    refine R.eq_zero_of_windowIntegral hage1 R.energyDefect_nonneg hcE
      (fun σ₀ σ₁ h0 h1 K' hK' hK'c => ?_) hσ hz
    exact eq_zero_of_le_liminf_rows hj
      (hlim hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).2.1
      (hrows.window_energy_smallGen hE hself hage (by linarith) (by linarith))
  have hP (a : Fin k) : R.pairingDefect a σ (c.symm z) = 0 := by
    refine R.eq_zero_of_windowIntegral hage1 (R.pairingDefect_nonneg a) (hcP a)
      (fun σ₀ σ₁ h0 h1 K' hK' hK'c => ?_) hσ hz
    exact eq_zero_of_le_liminf_rows hj
      ((hlim hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).2.2 a)
      (hrows.window_pairing_small hself hage (by linarith) (by linarith) a)
  refine ⟨?_, ?_, fun a => ?_⟩
  · unfold RadialWindowGen.hessianDefect at hH
    exact sub_eq_zero.mp ((normSq0S_eq_zero_iff _ _ _ _).mp hH)
  · unfold RadialWindowGen.energyDefect at hE
    exact sub_eq_zero.mp (abs_eq_zero.mp hE)
  · have h := hP a
    unfold RadialWindowGen.pairingDefect at h
    exact abs_eq_zero.mp h


/-! ## Joint continuity of the limit defects -/

/-- A family whose chart expression is smooth on `J × V` is smooth on `J × c⁻¹(V)`. -/
theorem contMDiffOn_uncurry_of_chartGen {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) N) {J : Set ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V ⊆ c.target) {u : ℝ → N → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 (c.symm p.2))
      (J ×ˢ V)) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ (c.symm '' V)) := by
  have hP : ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 (c.symm p.2)) (J ×ˢ V) := by
    have h := hu.contMDiffOn
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hchart : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hφ : ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × N => (p.1, c p.2)) (univ ×ˢ c.source) :=
    contMDiffOn_fst.prodMk (hchart.comp contMDiffOn_snd fun p hp => hp.2)
  refine (hP.comp (hφ.mono (prod_mono (subset_univ _) ?_)) ?_).congr ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hV hz)
  · rintro p ⟨hp1, z, hz, hzp⟩
    refine ⟨hp1, ?_⟩
    change c p.2 ∈ V
    rw [← hzp, c.right_inv (hV hz)]
    exact hz
  · rintro p ⟨-, z, hz, hzp⟩
    change u p.1 p.2 = u p.1 (c.symm (c p.2))
    rw [← hzp, c.right_inv (hV hz)]

/-- **Joint continuity of the limit defects** on every window of smooth convergence. -/
theorem radialWindowDefectContinuityGen {n k : ℕ} :
    RadialWindowDefectContinuityStatementGen.{u} E n k := by
  intro X y t L c hc K R
  have hsub : R.nbhd ⊆ c.symm.source := by
    rw [c.symm_source]
    exact R.nbhd_subset
  have hO : IsOpen (c.symm '' R.nbhd) := c.symm.isOpen_image_of_subset_source R.nbhd_open hsub
  have hf := contMDiffOn_uncurry_of_chartGen hc R.nbhd_subset R.potential_smooth
  have hy (a : Fin k) := contMDiffOn_uncurry_of_chartGen hc R.nbhd_subset (R.coordinate_smooth a)
  obtain ⟨hH, hE, hP⟩ := radialDefects_continuousOn L.metric L.age L.entropy isOpen_Ioo hO hf hy
  have hφ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => R.nbhd_subset hp.2)
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) (Ioo (-R.width) R.width ×ˢ (c.symm '' R.nbhd)) :=
    fun p hp => ⟨hp.1, p.2, hp.2, rfl⟩
  have e (σ : ℝ) : R.radialPotential σ =
      radialCombination L.age L.entropy R.potential R.coordinate σ := rfl
  refine ⟨(hH.comp hφ hmaps).congr fun p _ => ?_, (hE.comp hφ hmaps).congr fun p _ => ?_,
    fun a => ((hP a).comp hφ hmaps).congr fun p _ => ?_⟩
  · simp only [Function.comp_apply, RadialWindowGen.hessianDefect, e]
  · simp only [Function.comp_apply, RadialWindowGen.energyDefect, e]
  · simp only [Function.comp_apply, RadialWindowGen.pairingDefect, e]


/-! ## The limit passage -/

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The row conjugate measure at time `s` pulled back to the limit through the `i`-th
chart, as in the compact-test field of `SplitStaticLimit`. -/
def pullbackMeasure (L : SplitStaticLimitGen n k X y t) (i : ℕ) (s : ℝ) :
    @Measure L.Limit (borel L.Limit) :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  Measure.map Subtype.val (((X (L.subsequence i)).rowMeasure s).comap
    ((L.domain i).domRestrict (L.chart i)))

end SplitStaticLimitGen

namespace RadialWindowGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
  {K : Set (EuclideanSpace ℝ (Fin n))}

/-- The limit slice integral of a defect over `c⁻¹(K')` at time `σ`. -/
def sliceIntegral (R : RadialWindowGen L c K) (D : ℝ → L.Limit → ℝ) (σ : ℝ)
    (K' : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∫⁻ x in c.symm '' K', ENNReal.ofReal (R.density σ x * D σ x)
    ∂riemannianVolumeMeasure (𝓡 n) L.Limit L.metric

/-- The `i`-th row slice integral of a row integrand over `c⁻¹(K')` at time `t + σ`,
against the pulled back row conjugate measure. -/
def rowSliceIntegral (_R : RadialWindowGen L c K) (i : ℕ)
    (D : ℝ → (X (L.subsequence i)).data.M → ℝ) (σ : ℝ)
    (K' : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∫⁻ x in c.symm '' K', ENNReal.ofReal (D (t (L.subsequence i) + σ) (L.chart i x))
    ∂L.pullbackMeasure i (t (L.subsequence i) + σ)

end RadialWindowGen

/-- **Child (chart convergence), dimension `n`.** On every window of smooth convergence, for
every compact time interval and compact chart set, the limit slice integrals are, uniformly
in time and up to any error `ε`, eventually at most the row slice integrals pulled back
through the charts. -/
def RadialWindowChartConvergenceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (R : RadialWindowGen L c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁,
    R.sliceIntegral R.hessianDefect σ K' ≤
        R.rowSliceIntegral (R.subsequence i)
          ((X (L.subsequence (R.subsequence i))).radialHessianIntegrand
            (y (L.subsequence (R.subsequence i)))) σ K' + ENNReal.ofReal ε ∧
      R.sliceIntegral R.energyDefect σ K' ≤
        R.rowSliceIntegral (R.subsequence i)
          ((X (L.subsequence (R.subsequence i))).radialEnergyIntegrand
            (y (L.subsequence (R.subsequence i)))) σ K' + ENNReal.ofReal ε ∧
      ∀ a : Fin k, R.sliceIntegral (R.pairingDefect a) σ K' ≤
        R.rowSliceIntegral (R.subsequence i)
          ((X (L.subsequence (R.subsequence i))).radialPairingIntegrand
            (y (L.subsequence (R.subsequence i))) a) σ K' + ENNReal.ofReal ε

/-- **Limit passage**, closed over the chart-convergence child. -/
theorem radialWindowDefectLimitGen_of_children {n k : ℕ}
    (hconv : RadialWindowChartConvergenceStatementGen.{u} E n k) :
    RadialWindowDefectLimitStatementGen.{u} E n k := by
  have hint := radialRowIntegrandIntegrable (E := E) (k := k)
  intro hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have hw := R.width_le
  have hconv' := hconv hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  have hwin (σ : ℝ) (hσ : σ ∈ Icc σ₀ σ₁) : σ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hdom (i : ℕ) (s : ℝ) (D : (X (L.subsequence (R.subsequence i))).data.M → ℝ)
      (hD0 : ∀ x, 0 ≤ D x)
      (hDi : Integrable D ((X (L.subsequence (R.subsequence i))).rowMeasure s)) :
      ∫⁻ x in c.symm '' K', ENNReal.ofReal (D (L.chart (R.subsequence i) x))
        ∂L.pullbackMeasure (R.subsequence i) s ≤
        ENNReal.ofReal (∫ x, D x ∂(X (L.subsequence (R.subsequence i))).rowMeasure s) :=
    lintegral_comap_domRestrict_le ((L.domain_open _).measurableSet)
      (L.chart_embedding (R.subsequence i)) _ hD0 hDi _
  refine ⟨lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_,
    lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_,
    fun a => lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_⟩
  · filter_upwards [hconv' ε hε] with i hi σ hσ
    refine (hi σ hσ).1.trans (add_le_add_left ?_ _)
    exact hdom i _ _ (fun _ => normSq0S_nonneg _ _ _ _)
      (hint A X δ y hrows t hage _ σ (hwin σ hσ)).1
  · filter_upwards [hconv' ε hε] with i hi σ hσ
    refine (hi σ hσ).2.1.trans (add_le_add_left ?_ _)
    exact hdom i _ _ (fun _ => abs_nonneg _) (hint A X δ y hrows t hage _ σ (hwin σ hσ)).2.1
  · filter_upwards [hconv' ε hε] with i hi σ hσ
    refine ((hi σ hσ).2.2 a).trans (add_le_add_left ?_ _)
    exact hdom i _ _ (fun _ => abs_nonneg _) ((hint A X δ y hrows t hage _ σ (hwin σ hσ)).2.2 a)

/-- **Row-bound transfer**, closed over the chart-convergence child alone. -/
theorem radialWindowTransferGen_of_chartConvergence {n k : ℕ}
    (hconv : RadialWindowChartConvergenceStatementGen.{u} E n k) :
    RadialWindowTransferStatementGen.{u} E n k :=
  radialWindowTransferGen_of_children (radialWindowDefectLimitGen_of_children hconv)
    radialWindowDefectContinuityGen

end RicciFlow.Bamler.Structure
