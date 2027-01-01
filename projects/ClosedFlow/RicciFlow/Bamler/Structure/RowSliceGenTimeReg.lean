/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenDrift
import RicciFlow.Analysis.Heat.Evolving.ConjugateResidualIdentity
import RicciFlow.Analysis.Parabolic.HeatResidualComposition

/-! # Time regularity of the small radial mass in dimension `n` (import-clean)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4032), read through `Thm_limit_from_almost_cone` (lines 5742–5856).

`rowSliceSmallMassTimeRegularityGen'` proves `RowSliceSmallMassTimeRegularityLevelTwoStatementGen'`
through the smooth cutoff `χ`, `1_{x ≤ s} ≤ χ ≤ 1_{x ≤ 2s}`:

* the cutoff mass drift: the conjugate residual identity on the splitting band and the scalar
  chain rule `□χ(q) = χ'(q)□q - χ''(q)|∇q|²` give
  `|∫ χ(q_d) dν_d - ∫ χ(q_s) dν_s| ≤ c ∫_s^d ∫ (|∂ₜq| + |Δq| + |∇q|²) dν_t dt`;
* the heat size is small on short windows: pointwise, with `tr g = n`,
  `|Δq| ≤ (n/4) |∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|² + 1 + 2|n - k| + 2 Σ ||∇yⱼ|² - 1|` and
  `|∇q|² ≤ (λ/2)|∇q|⁴ + 1/(2λ)`; the clauses `Dq`, `Hq`, the Gram bound and the fourth-moment
  bound control the band integrals, and the constants are paid by the window length.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

section Defs
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)

/-- The cutoff mass `∫ χ(q_t) dν_t`. -/
def rowCutoffMassGn (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, χ (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x)
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-- The heat size integrand `|∂ₜq| + |Δq| + |∇q|²` of the almost-radial potential. -/
def rowBandHeatSizeGn (t : ℝ) (x : X.data.M) : ℝ :=
  |deriv (fun s => almostRadialPotential X.data.S.base.metric X.kernel X.time 1
      X.data.basepoint y s x) t| +
    |laplacian (LeviCivita (X.data.S.base.metric t)) (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x| +
    normGradSqFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x

/-- The time defect integrand `|∂ₜq|`. -/
def rowBandTimeDefectGn (t : ℝ) (x : X.data.M) : ℝ :=
  |deriv (fun s => almostRadialPotential X.data.S.base.metric X.kernel X.time 1
      X.data.basepoint y s x) t|

/-- The window majorant `|∂ₜq| + (n/4) H + 2 Gram + (λ/2)|∇q|⁴`. -/
def rowBandWindowMajorantGn (c lam t : ℝ) (x : X.data.M) : ℝ :=
  rowBandTimeDefectGn X y t x + c * rowBandHessDefectGen X y t x +
    2 * rowBandGramDefectGen X y t x + lam / 2 * rowBandGradFourthGn X y t x

end Defs

theorem rowBandHeatSizeGn_nonneg (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) : 0 ≤ rowBandHeatSizeGn X y t x :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (normGradSqFun_nonneg _ _ _)

theorem rowBandWindowMajorantGn_nonneg (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) (t : ℝ)
    (x : X.data.M) : 0 ≤ rowBandWindowMajorantGn X y c lam t x := by
  unfold rowBandWindowMajorantGn rowBandTimeDefectGn rowBandGradFourthGn
  exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg hc (normSq0S_nonneg _ _ _ _)))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => abs_nonneg _)))
    (mul_nonneg (by positivity) (sq_nonneg _))

/-- The real algebra of the pointwise heat size bound in dimension `n`. -/
theorem heatSize_real_boundGn {D Lap N H nn kk Sn Gs lam : ℝ} (hH : 0 ≤ H) (hnn : 0 ≤ nn)
    (hlam : 0 < lam) (hL : (Lap - 2 * (nn - Sn)) ^ 2 ≤ nn * H) (hG : |Sn - kk| ≤ Gs) :
    |D| + |Lap| + N ≤
      (|D| + nn / 4 * H + 2 * Gs + lam / 2 * N ^ 2) + (1 + 2 * |nn - kk| + 1 / (2 * lam)) := by
  have h1 : |Lap - 2 * (nn - Sn)| ≤ Real.sqrt nn * Real.sqrt H := by
    rw [← Real.sqrt_mul hnn]
    exact Real.abs_le_sqrt hL
  have h2 := sqrt_mul_sqrt_le_mul_div_add hnn hH one_pos
  have h3 : |Lap| ≤ |Lap - 2 * (nn - Sn)| + 2 * |nn - kk| + 2 * |Sn - kk| := by
    have e : Lap = (Lap - 2 * (nn - Sn)) + 2 * (nn - kk) - 2 * (Sn - kk) := by ring
    calc |Lap| = |(Lap - 2 * (nn - Sn)) + 2 * (nn - kk) - 2 * (Sn - kk)| := by rw [← e]
      _ ≤ |(Lap - 2 * (nn - Sn)) + 2 * (nn - kk)| + |2 * (Sn - kk)| := abs_sub _ _
      _ ≤ |Lap - 2 * (nn - Sn)| + |2 * (nn - kk)| + |2 * (Sn - kk)| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_two]
  have h5 : N ≤ lam / 2 * N ^ 2 + 1 / (2 * lam) := by
    have hk : lam / 2 * N ^ 2 + 1 / (2 * lam) - N = (lam * N - 1) ^ 2 / (2 * lam) := by
      field_simp; ring
    have : 0 ≤ (lam * N - 1) ^ 2 / (2 * lam) := by positivity
    linarith
  have h6 : nn * H / (4 * 1) = nn / 4 * H := by ring
  linarith

section Band
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.splitBand_subset_kernelGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ⊆
      Ico (X i).kernelStart (X i).time := fun t ht =>
  ⟨(hrows.kernel_start i).trans ht.1, ht.2.trans_lt (by
    simp only [splittingEnd, one_pow, mul_one]; linarith [hrows.tolerance_pos i])⟩

theorem SplitStaticRows.ageBand_subset_splitInteriorGn (hrows : SplitStaticRows k A X δ y)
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

theorem SplitStaticRows.splitBand_ltGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    splittingStart (X i).time (δ i) 1 < splittingEnd (X i).time (δ i) 1 := by
  have h := hrows.ageBand_subset_splitInteriorGn i
    (show (X i).time - 2 ∈ Icc ((X i).time - 2) ((X i).time - 1) from ⟨le_rfl, by linarith⟩)
  exact h.1.trans h.2

theorem SplitStaticRows.splitBand_potentialGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)))
      (Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ×ˢ univ) :=
  almostRadialPotential_contMDiffOn (X i).isKernel le_rfl (hrows.splitBand_subset_kernelGn i)
    (fun j => (hrows.split i).smooth j) 1 _

theorem SplitStaticRows.splitBand_metricGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (X i).data.M =>
        (⟨p.2, ((X i).data.S.base.metric p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : (X i).data.M =>
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ×ˢ univ) :=
  (hrows.locallySmoothGn i).contMDiffOn.mono (prod_mono
    (fun _ ht => ⟨(hrows.splitBand_subset_kernelGn i ht).1,
      (hrows.splitBand_subset_kernelGn i ht).2.le⟩) subset_rfl)

/-- The time defect integrand is jointly continuous on the age band. -/
theorem SplitStaticRows.continuousOn_timeDefectGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandTimeDefectGn (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hsub := hrows.ageBand_subset_splitInteriorGn i
  have hsubI := prod_mono (hsub.trans Ioo_subset_Icc_self)
    (subset_refl (univ : Set (X i).data.M))
  have hD := (((hrows.splitBand_potentialGn i).derivWithin_fst
    (uniqueDiffOn_Icc (hrows.splitBand_ltGn i)) (m := ∞) (by simp)).continuousOn).mono hsubI
  refine hD.abs.congr fun z hz => ?_
  have hm := Icc_mem_nhds (hsub hz.1).1 (hsub hz.1).2
  dsimp only [Pi.add_apply]
  rw [derivWithin_of_mem_nhds hm]
  rfl

/-- The heat size integrand is jointly continuous on the age band. -/
theorem SplitStaticRows.continuousOn_heatSizeGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHeatSizeGn (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hsub := hrows.ageBand_subset_splitInteriorGn i
  have hsubI := prod_mono (hsub.trans Ioo_subset_Icc_self)
    (subset_refl (univ : Set (X i).data.M))
  have hD := (((hrows.splitBand_potentialGn i).derivWithin_fst
    (uniqueDiffOn_Icc (hrows.splitBand_ltGn i)) (m := ∞) (by simp)).continuousOn).mono hsubI
  have hL := ((contMDiffOn_laplacian_of_joint_metric_within_normed _
    (hrows.splitBand_metricGn i) (hrows.splitBand_potentialGn i)).continuousOn).mono hsubI
  have hN := gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metricGn i) _
    (hrows.ageBand_potentialGn i)
  refine ((hD.abs.add hL.abs).add hN).congr fun z hz => ?_
  have hm := Icc_mem_nhds (hsub hz.1).1 (hsub hz.1).2
  dsimp only [Pi.add_apply]
  rw [derivWithin_of_mem_nhds hm]
  rfl

theorem SplitStaticRows.continuousOn_windowMajorantGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (c lam : ℝ) :
    ContinuousOn (Function.uncurry (rowBandWindowMajorantGn (X i) (y i) c lam))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (((hrows.continuousOn_timeDefectGn i).add
    (continuousOn_const.mul (hrows.continuousOn_hessDefectGn i))).add
    (continuousOn_const.mul (hrows.continuousOn_gramDefectGn i))).add
    (continuousOn_const.mul (hrows.continuousOn_gradFourthGn i))

/-- Clause `Dq` at `α = 0`, `r = 1`, `Y = A`, on the age band. -/
theorem SplitStaticRows.ageBand_time_clauseGn [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandTimeDefectGn (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e := by
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmoothGn i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, -, -, -, hDi, -, -, -, hDb, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hDi hDb
  exact (ageBand_integral_leGn he0 he (fun t => integral_nonneg fun x => abs_nonneg _)
    hDi).trans hDb

theorem SplitStaticRows.heatSize_le_majorantGn {n : ℕ} (hrows : SplitStaticRows k A X δ y)
    (hdim : Module.finrank ℝ E = n) {lam : ℝ} (hlam : 0 < lam) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((X i).time - 2) ((X i).time - 1)) (x : (X i).data.M) :
    rowBandHeatSizeGn (X i) (y i) t x ≤
      rowBandWindowMajorantGn (X i) (y i) ((n : ℝ) / 4) lam t x +
        (1 + 2 * |(n : ℝ) - k| + 1 / (2 * lam)) := by
  have hqt := contMDiff_slice_of_contMDiffOnGn (hrows.ageBand_potentialGn i) ht
  have hL := laplacian_splitting_defect_sq_le ((X i).data.S.base.metric t) hqt
    (fun j => y i j t) 2 x
  rw [hdim] at hL
  have hG : |∑ j : Fin k, normGradSqFun ((X i).data.S.base.metric t) (y i j t) x - (k : ℝ)| ≤
      rowBandGramDefectGen (X i) (y i) t x := by
    have he : ∑ j : Fin k, normGradSqFun ((X i).data.S.base.metric t) (y i j t) x - (k : ℝ) =
        ∑ j : Fin k, (normGradSqFun ((X i).data.S.base.metric t) (y i j t) x - 1) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [he]
    exact Finset.abs_sum_le_sum_abs _ _
  unfold rowBandHeatSizeGn rowBandWindowMajorantGn rowBandTimeDefectGn rowBandGradFourthGn
  exact heatSize_real_boundGn (normSq0S_nonneg _ _ _ _) (Nat.cast_nonneg n) hlam hL hG

end Band

/-- **The cutoff mass drifts by at most the heat size** (the conjugate residual identity on
the splitting band and the scalar chain rule). -/
theorem rowSliceCutoffMassDriftGn {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {c : ℝ} (hc1 : ∀ x, |deriv χ x| ≤ c)
    (hc2 : ∀ x, |deriv (deriv χ) x| ≤ c) (i : ℕ)
    {s : ℝ} (hs : s ∈ Icc ((X i).time - 2) ((X i).time - 1))
    {d : ℝ} (hd : d ∈ Icc ((X i).time - 2) ((X i).time - 1)) (hsd : s ≤ d) :
    |rowCutoffMassGn (X i) (y i) χ d - rowCutoffMassGn (X i) (y i) χ s| ≤
      c * ∫ t in Icc s d, ∫ x, rowBandHeatSizeGn (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc1 0)
  have hRc := hrows.continuousOn_heatSizeGn i
  rcases eq_or_lt_of_le hsd with heq | hlt
  · subst heq
    rw [sub_self, abs_zero]
    exact mul_nonneg hc0 (setIntegral_nonneg measurableSet_Icc fun t _ =>
      integral_nonneg fun x => rowBandHeatSizeGn_nonneg _ _ t x)
  set L := splittingStart (X i).time (δ i) 1 with hLdef
  set R := splittingEnd (X i).time (δ i) 1 with hRdef
  have hsub := hrows.ageBand_subset_splitInteriorGn i
  have hLR : L < R := hrows.splitBand_ltGn i
  have hqU := hrows.splitBand_potentialGn i
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) with hq
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun t x => χ (q t x)) (Icc L R ×ˢ univ) :=
    hχ.contMDiff.comp_contMDiffOn hqU
  have hsdU : Icc s d ⊆ Icc L R := fun t ht =>
    Ioo_subset_Icc_self (hsub ⟨hs.1.trans ht.1, ht.2.trans hd.2⟩)
  have hband : Icc L R ⊆ Icc (X i).kernelStart (X i).time := fun t ht =>
    ⟨(hrows.splitBand_subset_kernelGn i ht).1, (hrows.splitBand_subset_kernelGn i ht).2.le⟩
  have hks : (X i).kernelStart ≤ s := (hband (hsdU ⟨le_rfl, hsd⟩)).1
  have hid := conjugate_integral_heat_residual_eq_sub (X i).isKernel (hrows.locallySmoothGn i)
    hks hlt (by linarith [hd.2]) le_rfl hLR hband hsdU (X i).data.basepoint
    (fun t x => χ (q t x)) hu
  rw [show rowCutoffMassGn (X i) (y i) χ d - rowCutoffMassGn (X i) (y i) χ s = _ from hid.symm,
    intervalIntegral.integral_of_le hsd, integral_Icc_eq_integral_Ioc, ← integral_const_mul,
    ← Real.norm_eq_abs]
  have hsdB : Ioc s d ⊆ Icc ((X i).time - 2) ((X i).time - 1) := fun t ht =>
    ⟨hs.1.trans ht.1.le, ht.2.trans hd.2⟩
  refine norm_integral_le_of_norm_le
    (((hrows.ageBand_integrableOnGn i _ hRc).mono_set hsdB).const_mul c)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have htb := hsdB ht
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hrows.ageBand_slice_integrableGn i _ hRc htb).const_mul c)
    (Eventually.of_forall fun x => ?_)
  have htU : t ∈ Icc L R := Ioo_subset_Icc_self (hsub htb)
  have hm : Icc L R ∈ 𝓝 t := Icc_mem_nhds (hsub htb).1 (hsub htb).2
  have hqt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (q t) :=
    (contMDiff_slice_of_contMDiffOnGn hqU htU).of_le (by simp)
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
  exact abs_mul_sub_mul_le_chain (hc1 _) (hc2 _) (normGradSqFun_nonneg _ _ _)

/-- **The heat size is uniformly small on short windows**, in dimension `n`. -/
theorem rowSliceHeatSizeWindowGn {n k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hdim : Module.finrank ℝ E = n)
    (hn : 0 < n) (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ᶠ i in atTop,
      ∀ s ∈ Icc ((X i).time - 2) ((X i).time - 1),
      ∀ d ∈ Icc ((X i).time - 2) ((X i).time - 1), s ≤ d → d ≤ s + h →
        ∫ t in Icc s d, ∫ x, rowBandHeatSizeGn (X i) (y i) t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t ≤ η := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set C : ℝ := gradFourthConstGn n k with hC
  have hCpos : 0 < C := by rw [hC]; unfold gradFourthConstGn; positivity
  set lam : ℝ := η / (4 * C) with hlam
  have hlam0 : 0 < lam := by positivity
  set c : ℝ := (n : ℝ) / 4 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set K : ℝ := 1 + 2 * |(n : ℝ) - k| + 1 / (2 * lam) with hKdef
  have hK : 0 < K := by positivity
  set e : ℝ := min (η / (8 * (1 + c))) (1 / 2) with hedef
  have he0 : 0 < e := lt_min (by positivity) (by norm_num)
  have he : e ≤ 1 / 2 := min_le_right _ _
  have he8 : e * (1 + c) ≤ η / 8 := by
    have := min_le_left (η / (8 * (1 + c))) (1 / 2)
    rw [← hedef] at this
    calc e * (1 + c) ≤ η / (8 * (1 + c)) * (1 + c) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = η / 8 := by field_simp
  refine ⟨min 1 (η / (4 * K)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have hthr := hrows.tolerance_tendsto.eventually
    (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)
  have hδpos : (0 : ℝ) < min (η / (16 * (k + 1))) (1 / 128) :=
    lt_min (by positivity) (by norm_num)
  have hδsmall := hrows.tolerance_tendsto.eventually (ge_mem_nhds hδpos)
  filter_upwards [hthr, hδsmall] with i hi hi2 s hs d hd hsd hdh
  set ν := fun t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := Icc ((X i).time - 2) ((X i).time - 1) with hB
  have hWB : Icc s d ⊆ B := Icc_subset_Icc hs.1 hd.2
  have hPc := hrows.continuousOn_windowMajorantGn i c lam
  have hRc := hrows.continuousOn_heatSizeGn i
  have hTc := hrows.continuousOn_timeDefectGn i
  have hHc : ContinuousOn (Function.uncurry fun t x => c * rowBandHessDefectGen (X i) (y i) t x)
      (B ×ˢ univ) := continuousOn_const.mul (hrows.continuousOn_hessDefectGn i)
  have hGc : ContinuousOn (Function.uncurry fun t x => 2 * rowBandGramDefectGen (X i) (y i) t x)
      (B ×ˢ univ) := continuousOn_const.mul (hrows.continuousOn_gramDefectGn i)
  have hFc : ContinuousOn
      (Function.uncurry fun t x => lam / 2 * rowBandGradFourthGn (X i) (y i) t x)
      (B ×ˢ univ) := continuousOn_const.mul (hrows.continuousOn_gradFourthGn i)
  have hδ' : δ i ≤ η / (16 * (k + 1)) := hi2.trans (min_le_left _ _)
  have hkδ : 2 * (k * δ i) ≤ η / 8 := by
    have h1 : (k : ℝ) * δ i ≤ k * (η / (16 * (k + 1))) :=
      mul_le_mul_of_nonneg_left hδ' hk0
    have h2 : (k : ℝ) * (η / (16 * (k + 1))) ≤ η / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- the band integral of the majorant
  have hband : ∫ t in B, ∫ x, rowBandWindowMajorantGn (X i) (y i) c lam t x ∂ν t ≤
      e + c * e + 2 * (k * δ i) + lam / 2 * C := by
    have hT := hrows.ageBand_time_clauseGn hself he0 he hi
    have hH := (hrows.ageBand_radial_clausesGn hself he0 he hi).1
    have hG := hrows.ageBand_gramDefect_leGn i
    have hF := hrows.ageBand_gradFourth_leGn hdim hself (hi2.trans (min_le_right _ _))
    have s1 := hrows.ageBand_integral_addGn i
      (fun t x => rowBandTimeDefectGn (X i) (y i) t x +
        c * rowBandHessDefectGen (X i) (y i) t x + 2 * rowBandGramDefectGen (X i) (y i) t x)
      (fun t x => lam / 2 * rowBandGradFourthGn (X i) (y i) t x) ((hTc.add hHc).add hGc) hFc
    have s2 := hrows.ageBand_integral_addGn i
      (fun t x => rowBandTimeDefectGn (X i) (y i) t x +
        c * rowBandHessDefectGen (X i) (y i) t x)
      (fun t x => 2 * rowBandGramDefectGen (X i) (y i) t x) (hTc.add hHc) hGc
    have s3 := hrows.ageBand_integral_addGn i _ _ hTc hHc
    beta_reduce at s1 s2 s3
    unfold rowBandWindowMajorantGn
    rw [s1, s2, s3]
    simp only [integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ lam / 2)
    have h2 := mul_le_mul_of_nonneg_left hH hc0
    linarith
  -- the window integral
  have hPW := (hrows.ageBand_integrableOnGn i _ hPc).mono_set hWB
  have hwin : ∫ t in Icc s d, ∫ x, rowBandHeatSizeGn (X i) (y i) t x ∂ν t ≤
      ∫ t in Icc s d, ((∫ x, rowBandWindowMajorantGn (X i) (y i) c lam t x ∂ν t) + K) := by
    refine setIntegral_mono_on ((hrows.ageBand_integrableOnGn i _ hRc).mono_set hWB)
      (hPW.add continuous_const.integrableOn_Icc) measurableSet_Icc fun t ht => ?_
    have htb := hWB ht
    have := hrows.ageBand_probGn i htb
    have iP := hrows.ageBand_slice_integrableGn i _ hPc htb
    calc ∫ x, rowBandHeatSizeGn (X i) (y i) t x ∂ν t
        ≤ ∫ x, (rowBandWindowMajorantGn (X i) (y i) c lam t x + K) ∂ν t :=
          integral_mono (hrows.ageBand_slice_integrableGn i _ hRc htb)
            (iP.add (integrable_const K)) fun x => hrows.heatSize_le_majorantGn hdim hlam0 i htb x
      _ = (∫ x, rowBandWindowMajorantGn (X i) (y i) c lam t x ∂ν t) + K := by
          rw [integral_add iP (integrable_const K), integral_const, probReal_univ, one_smul]
  rw [integral_add hPW continuous_const.integrableOn_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hsd, smul_eq_mul] at hwin
  have hmono : ∫ t in Icc s d, ∫ x, rowBandWindowMajorantGn (X i) (y i) c lam t x ∂ν t ≤
      ∫ t in B, ∫ x, rowBandWindowMajorantGn (X i) (y i) c lam t x ∂ν t :=
    setIntegral_mono_set (hrows.ageBand_integrableOnGn i _ hPc)
      (Eventually.of_forall fun t => integral_nonneg fun x =>
        rowBandWindowMajorantGn_nonneg _ _ hc0 hlam0.le t x) hWB.eventuallyLE
  have hkd : (d - s) * K ≤ η / 4 := by
    have h1 : d - s ≤ η / (4 * K) := by linarith [min_le_right 1 (η / (4 * K))]
    calc (d - s) * K ≤ η / (4 * K) * K := mul_le_mul_of_nonneg_right h1 hK.le
      _ = η / 4 := by field_simp
  have hlC : lam / 2 * C = η / 8 := by rw [hlam]; field_simp; ring
  have hce : e + c * e = e * (1 + c) := by ring
  linarith

/-- **`RowSliceSmallMassTimeRegularityLevelTwoStatementGen'` in positive dimension.** With the
cutoff `χ` of `exists_smoothStep_cutoff`, `ν_{tᵢ}{q ≤ s} ≤ ∫ χ(q) dν_{tᵢ}`,
`∫ χ(q) dν_{t'} ≤ ν_{t'}{q ≤ 2s}`, and the two cutoff masses differ by at most
`c ∫∫ (|∂ₜq| + |Δq| + |∇q|²) ≤ η`. The radial clauses of `AlmostRadialConstruction` are stated
under `NeZero (finrank ℝ E)`, whence `0 < n`. -/
theorem rowSliceSmallMassTimeRegularityGen'_of_pos {n k : ℕ} (hn : 0 < n) :
    RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows _htime hself t ht s hs η hη
  obtain ⟨χ, hχ, h1, h0, h01, c, hc0, hc1, hc2⟩ := exists_smoothStep_cutoff hs
  obtain ⟨h, hh0, hh1, hev⟩ := rowSliceHeatSizeWindowGn hdim hn hrows hself
    (η := η / (c + 1)) (div_pos hη (by linarith))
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
  have hcη : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hdiff : rowCutoffMassGn (X i) (y i) χ (t i) ≤ rowCutoffMassGn (X i) (y i) χ t' + η := by
    rcases le_total (t i) t' with hle | hle
    · have hA := rowSliceCutoffMassDriftGn hrows hχ hc1 hc2 i hti ht'b hle
      have hB := hi (t i) hti t' ht'b hle (by linarith [(abs_le.mp hdist).2])
      have := (abs_le.mp hA).1
      nlinarith [mul_le_mul_of_nonneg_left hB hc0]
    · have hA := rowSliceCutoffMassDriftGn hrows hχ hc1 hc2 i ht'b hti hle
      have hB := hi t' ht'b (t i) hti hle (by linarith [(abs_le.mp hdist).1])
      have := (abs_le.mp hA).2
      nlinarith [mul_le_mul_of_nonneg_left hB hc0]
  have hsand : ∀ v ∈ Icc ((X i).time - 2) ((X i).time - 1),
      (ν v).real {x | q v x ≤ s} ≤ rowCutoffMassGn (X i) (y i) χ v ∧
        rowCutoffMassGn (X i) (y i) χ v ≤ (ν v).real {x | q v x ≤ 2 * s} := by
    intro v hv
    have := hrows.ageBand_probGn i hv
    have hqv : Continuous (q v) :=
      (contMDiff_slice_of_contMDiffOnGn (hrows.ageBand_potentialGn i) hv).continuous
    have hint := hrows.ageBand_slice_integrableGn i (fun v x => χ (q v x))
      (hχ.continuous.comp_continuousOn (hrows.ageBand_potentialGn i).continuousOn) hv
    exact measureReal_le_integral_smoothStep hqv.measurable h1 h0 h01 hint
  have hreal : (ν (t i)).real {x | q (t i) x ≤ s} ≤ (ν t').real {x | q t' x ≤ 2 * s} + η :=
    (hsand _ hti).1.trans (hdiff.trans (by linarith [(hsand _ ht'b).2]))
  have := hrows.ageBand_probGn i hti
  have := hrows.ageBand_probGn i ht'b
  calc ν (t i) {x | q (t i) x ≤ s}
      = ENNReal.ofReal ((ν (t i)).real {x | q (t i) x ≤ s}) :=
        (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal ((ν t').real {x | q t' x ≤ 2 * s} + η) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((ν t').real {x | q t' x ≤ 2 * s}) + ENNReal.ofReal η :=
        ENNReal.ofReal_add measureReal_nonneg hη.le
    _ = ν t' {x | q t' x ≤ 2 * s} + ENNReal.ofReal η := by
        rw [ofReal_measureReal (by finiteness)]

/-- **`RowSliceSmallMassTimeRegularityLevelTwoStatementGen'` for every `n`, over its
dimension-zero instance.** -/
theorem rowSliceSmallMassTimeRegularityGen'_of_dimZero {n k : ℕ}
    (h0 : RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E 0 k) :
    RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E n k := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact h0
  · exact rowSliceSmallMassTimeRegularityGen'_of_pos hn

end RicciFlow.Bamler.Structure
