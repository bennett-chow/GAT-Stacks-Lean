/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceClaimTailLeavesProof
import RicciFlow.Bamler.Structure.RowSliceDriftChildrenProof
import RicciFlow.Analysis.Heat.Evolving.ResidualEvolutionL1
import RicciFlow.Geometry.Operator.Hessian.SplittingTrace
import RicciFlow.Bamler.Structure.RowSliceSmallRadialTailClosed
import RicciFlow.Bamler.Structure.RowSliceRadiusTailLevelTwoProof

/-! # The two box children of the Claim's mean drift at level two

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4130) and line 5814 of the Claim in `Thm_limit_from_almost_cone`.

* `rowSliceBoxDuhamelLevelTwo` proves `RowSliceBoxDuhamelLevelTwoStatement`: the test
  `u_r = q_r - 4(σ - r)` has heat residual `□q + 4` inside `(σ, t)`, its initial trace is `q_σ`,
  and `conjugate_integral_abs_sub_kernelEvolution_le_heat_residual` at the pole (`t < T`),
  with `kernelEvolution_eq_integral`, gives the forward Duhamel bound.
* `rowSliceBoxDefectBandLevelTwo` proves `RowSliceBoxDefectBandLevelTwoStatement`: pointwise
  `|□q + 4| ≤ |∂ₜq| + H/b + b + 2 Σⱼ ||∇yⱼ|² - 1|` (trace bound and `2√H ≤ H/b + b`), then
  clauses `Dq`, `Hq` of `almostRadial_homogeneous_estimates` on `[T - e⁻¹, T - e] ⊇ [T - 3, T - 1]`
  (`e ≤ 1/3`) and the strong splitting Gram bound on `[T - δ⁻¹, T - δ] ⊇ [T - 3, T - 1]`.
* `rowSliceRadiusClaimTailLevelTwo` and `rowSliceRadiusTailLevelTwo` close the Claim tail and the
  level-two radius tail with no open children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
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

/-! ## The forward Duhamel bound -/

/-- **`RowSliceBoxDuhamelLevelTwoStatement`.** -/
theorem rowSliceBoxDuhamelLevelTwo : RowSliceBoxDuhamelLevelTwoStatement.{u} E := by
  intro A X δ y hrows i σ t hσ hσt ht
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) with hqdef
  let u : ℝ → (X i).data.M → ℝ := fun r x => q r x - 4 * (σ - r)
  have hband : Icc σ t ⊆ Icc ((X i).time - 3) ((X i).time - 1) :=
    Icc_subset_Icc hσ ht
  have hqb := hrows.wideBand_potential i
  have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (X i).data.M => 4 * (σ - p.1)) (Icc σ t ×ˢ univ) :=
    (contMDiff_const.mul (contMDiff_const.sub contMDiff_fst)).contMDiffOn
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc σ t ×ˢ univ) :=
    (hqb.mono (prod_mono hband subset_rfl)).sub hlin
  have hσa : (X i).kernelStart ≤ σ :=
    (hrows.wideBand_subset_kernel i ⟨hσ, by linarith⟩).1
  have htT : t < (X i).time := by linarith
  have h := conjugate_integral_abs_sub_kernelEvolution_le_heat_residual (X i).isKernel
    (hrows.locallySmooth i) hσa hσt.le htT le_rfl (X i).data.basepoint u hu
  have hus : u σ = q σ := by funext x; simp only [u, sub_self, mul_zero, sub_zero]
  rw [hus] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change |q t x - rowSliceRadialMean (X i) (y i) t σ x + 4 * (t - σ)| =
      |q t x - 4 * (σ - t) - kernelEvolution (X i).data.S.base.metric (X i).kernel σ (q σ) t x|
    rw [(X i).isKernel.kernelEvolution_eq_integral hσa hσt.le htT.le x (q σ)]
    unfold rowSliceRadialMean
    congr 1
    ring
  · refine intervalIntegral.integral_congr_Ioo_of_le hσt.le fun r hr => ?_
    unfold rowSliceBoxMean rowBandBoxDefect rowBandBoxResidual
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hrb : r ∈ Ioo ((X i).time - 3) ((X i).time - 1) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hqt : DifferentiableAt ℝ (fun v => q v x) r :=
      ((hqb.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun v hv => ⟨hv, mem_univ x⟩)).contDiffOn.contDiffAt
          (Icc_mem_nhds hrb.1 hrb.2)).differentiableAt (by simp)
    have hc : HasDerivAt (fun v : ℝ => 4 * (σ - v)) (-4) r := by
      simpa only [id_eq, mul_neg, mul_one] using ((hasDerivAt_id r).const_sub σ).const_mul 4
    have hd1 : derivWithin (fun v => u v x) (Icc σ t) r = deriv (fun v => q v x) r + 4 := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      have h2 : HasDerivAt (fun v => q v x - 4 * (σ - v)) (deriv (fun v => q v x) r - -4) r :=
        hqt.hasDerivAt.sub hc
      change deriv (fun v => q v x - 4 * (σ - v)) r = _
      rw [h2.deriv]
      ring
    have hd2 : derivWithin (fun v => q v x) (Icc ((X i).time - 3) ((X i).time - 1)) r =
        deriv (fun v => q v x) r :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hrb.1 hrb.2)
    have hsp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (q r) :=
      contMDiff_slice_of_contMDiffOn hqb (Ioo_subset_Icc_self hrb)
    have hL : sliceLaplacian (X i).data.S.base.metric r (u r) x =
        sliceLaplacian (X i).data.S.base.metric r (q r) x :=
      laplacian_sub_const (LeviCivita _) _ (4 * (σ - r))
        (fun z => hsp.mdifferentiableAt (by simp)) x
    beta_reduce
    rw [hd1, hL]
    change _ = |derivWithin (fun v => q v x) (Icc ((X i).time - 3) ((X i).time - 1)) r -
      sliceLaplacian (X i).data.S.base.metric r (q r) x + 4|
    rw [hd2]
    congr 1
    ring

/-! ## The box defect along the pole -/

/-- The real algebra of the pointwise box bound: `|R + 4| ≤ |R + L| + (H/b + b) + 2Σ|nⱼ - 1|`
when `(L - 2(4 - n₀ - n₁))² ≤ 4H`. -/
theorem box_real_bound {R Lap n0 n1 H b : ℝ} (hH : 0 ≤ H) (hb : 0 < b)
    (hL : (Lap - 2 * (4 - (n0 + n1))) ^ 2 ≤ 4 * H) :
    |R + 4| ≤ |R + Lap| + (H / b + b) + 2 * (|n0 - 1| + |n1 - 1|) := by
  have h1 : |Lap - 2 * (4 - (n0 + n1))| ≤ 2 * Real.sqrt H := by
    have hsq : (Lap - 2 * (4 - (n0 + n1))) ^ 2 ≤ (2 * Real.sqrt H) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hH]
      linarith
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt H)] at this
  have h2 := two_sqrt_le_div_add hH hb
  have key : R + 4 = (R + Lap) - (Lap - 2 * (4 - (n0 + n1))) + 2 * (n0 - 1) + 2 * (n1 - 1) := by
    ring
  rw [key]
  have a0 := abs_le.mp (le_refl |R + Lap|)
  have a1 := abs_le.mp h1
  have b0 := abs_le.mp (le_refl |n0 - 1|)
  have b1 := abs_le.mp (le_refl |n1 - 1|)
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, b0.1, b0.2, b1.1, b1.2]

/-- The wide band `[T - 3, T - 1]` lies in every unit band `[T - e⁻¹, T - e]`, `e ≤ 1/3`. -/
theorem wideBand_integral_le {T e : ℝ} {F : ℝ → ℝ} (he0 : 0 < e) (he : e ≤ 1 / 3)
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

section Wide
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.wideBand_coord (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (j : Fin 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.split i).smooth j).mono (prod_mono (hrows.wideBand_subset i) subset_rfl)

theorem SplitStaticRows.wideBand_metric (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (X i).data.M =>
        (⟨p.2, ((X i).data.S.base.metric p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : (X i).data.M =>
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  (hrows.locallySmooth i).contMDiffOn.mono (prod_mono
    (fun _ ht => ⟨(hrows.wideBand_subset_kernel i ht).1,
      (hrows.wideBand_subset_kernel i ht).2.le⟩) subset_rfl)

theorem SplitStaticRows.wideBand_gramEntry (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (j : Fin 2) :
    ContinuousOn (Function.uncurry (rowBandGramEntry (X i) (y i) j))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.wideBand_metric i) (y i j)
    (hrows.wideBand_coord i j)).sub continuousOn_const).abs

theorem SplitStaticRows.wideBand_gramDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGramDefect (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin 2, rowBandGramEntry (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ => hrows.wideBand_gramEntry i j

theorem SplitStaticRows.wideBand_hessDefect (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHessDefect (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_hessian_error_sq_continuousOn (X i).data.S (X i).data.isSolution
    (X i).isKernel (hrows.locallySmooth i)
    (hrows.wideBand_subset_kernel i ⟨le_rfl, by linarith⟩).1
    (by linarith) (by linarith) le_rfl
    (fun t ht => (X i).domain.regular_subset (hrows.regular i
      ⟨(hrows.wideBand_subset_kernel i ht).1, (hrows.wideBand_subset_kernel i ht).2.le⟩))
    (fun j => hrows.wideBand_coord i j) 1 _

/-- The within time derivative `∂ₜq = (∂ₜq - Δq) + Δq` on the wide band, in absolute value. -/
def rowBandTimeDeriv (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (r : ℝ) (x : X.data.M) : ℝ :=
  |rowBandBoxResidual X y r x + sliceLaplacian X.data.S.base.metric r
    (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y r) x|

theorem SplitStaticRows.wideBand_timeDeriv (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandTimeDeriv (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.continuousOn_boxResidual i).add (contMDiffOn_laplacian_of_joint_metric_within_normed
    _ (hrows.wideBand_metric i) (hrows.wideBand_potential i)).continuousOn).abs

theorem SplitStaticRows.wideBand_prob (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) :
    IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint r) :=
  (X i).isKernel.isProbabilityMeasure_conjugate (hrows.wideBand_subset_kernel i hr).1
    (hrows.wideBand_subset_kernel i hr).2.le le_rfl (X i).data.basepoint

theorem SplitStaticRows.wideBand_slice_integrable (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ))
    {r : ℝ} (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) :
    Integrable (F r) (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint r) := by
  have := hrows.wideBand_prob i hr
  exact (continuousOn_univ.mp (hF.uncurry_left r hr)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem SplitStaticRows.wideBand_moving (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ)) :
    ContinuousOn (fun r => ∫ x, F r x ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint r) (Icc ((X i).time - 3) ((X i).time - 1)) :=
  (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmooth i)
    (hrows.kernelStart_lt_time i) le_rfl _
    (fun _ hr => ⟨(hrows.wideBand_subset_kernel i hr).1,
      (hrows.wideBand_subset_kernel i hr).2.le⟩) F hF

/-- The strong splitting Gram bound for one diagonal entry on the wide band. -/
theorem SplitStaticRows.wideBand_gram_le (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (j : Fin 2) :
    (∫ t in Icc ((X i).time - 3) ((X i).time - 1), ∫ x, rowBandGramEntry (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ δ i := by
  have hc := hrows.wideBand_gramEntry i j
  have hint := (hrows.wideBand_moving i _ hc).integrableOn_Icc (μ := volume)
  have hgram := (hrows.split i).gram j j
  have key : ENNReal.ofReal (∫ t in Icc ((X i).time - 3) ((X i).time - 1),
      ∫ x, rowBandGramEntry (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ ENNReal.ofReal (δ i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _)]
    refine le_trans ?_ hgram
    unfold splittingGramError
    simp only [↓reduceIte, inv_one, one_pow, ENNReal.ofReal_one, one_mul]
    calc _ = ∫⁻ t in Icc ((X i).time - 3) ((X i).time - 1), ∫⁻ x,
          ENNReal.ofReal (rowBandGramEntry (X i) (y i) j t x)
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            ofReal_integral_eq_lintegral_ofReal (hrows.wideBand_slice_integrable i _ hc ht)
              (Eventually.of_forall fun x => abs_nonneg _)
      _ ≤ _ := lintegral_mono_set (hrows.wideBand_subset i)
  exact (ENNReal.ofReal_le_ofReal_iff (hrows.tolerance_pos i).le).mp key

/-- The Gram defect on the wide band is at most `2 δᵢ`. -/
theorem SplitStaticRows.wideBand_gramDefect_le (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    (∫ t in ((X i).time - 3)..((X i).time - 1), ∫ x, rowBandGramDefect (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 2 * δ i := by
  have hc := hrows.wideBand_gramEntry i
  have hI (j : Fin 2) := (hrows.wideBand_moving i _ (hc j)).integrableOn_Icc (μ := volume)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  calc _ = ∫ t in Icc ((X i).time - 3) ((X i).time - 1),
        ((∫ x, rowBandGramEntry (X i) (y i) 0 t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t) +
        ∫ x, rowBandGramEntry (X i) (y i) 1 t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t) :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by
          simp only [rowBandGramDefect, Fin.sum_univ_two]
          exact integral_add (hrows.wideBand_slice_integrable i _ (hc 0) ht)
            (hrows.wideBand_slice_integrable i _ (hc 1) ht)
    _ = _ := integral_add (hI 0) (hI 1)
    _ ≤ δ i + δ i := add_le_add (hrows.wideBand_gram_le i 0) (hrows.wideBand_gram_le i 1)
    _ = 2 * δ i := by ring

/-- The pointwise box bound on the wide band. -/
theorem SplitStaticRows.wideBand_box_pointwise (hdim : Module.finrank ℝ E = 4)
    (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) (x : (X i).data.M) {b : ℝ} (hb : 0 < b) :
    rowBandBoxDefect (X i) (y i) r x ≤ rowBandTimeDeriv (X i) (y i) r x +
      (rowBandHessDefect (X i) (y i) r x / b + b) + 2 * rowBandGramDefect (X i) (y i) r x := by
  have hqt := contMDiff_slice_of_contMDiffOn (hrows.wideBand_potential i) hr
  have hL := laplacian_splitting_defect_sq_le ((X i).data.S.base.metric r) hqt
    (fun j => y i j r) 2 x
  rw [hdim] at hL
  simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hL
  unfold rowBandBoxDefect rowBandTimeDeriv rowBandHessDefect rowBandGramDefect rowBandGramEntry
  simp only [Fin.sum_univ_two]
  exact box_real_bound (normSq0S_nonneg _ _ _ _) hb hL

/-- The slice box bound at a wide-band time. -/
theorem SplitStaticRows.wideBand_box_slice (hdim : Module.finrank ℝ E = 4)
    (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) {b : ℝ} (hb : 0 < b) :
    rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint ≤
      (∫ x, rowBandTimeDeriv (X i) (y i) r x ∂conjugateKernelMeasure (X i).data.S.base.metric
        (X i).kernel (X i).time (X i).data.basepoint r) +
      ((∫ x, rowBandHessDefect (X i) (y i) r x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint r) / b + b) +
      2 * ∫ x, rowBandGramDefect (X i) (y i) r x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint r := by
  have := hrows.wideBand_prob i hr
  have hB := hrows.wideBand_slice_integrable i _ (hrows.continuousOn_boxDefect i) hr
  have hD := hrows.wideBand_slice_integrable i _ (hrows.wideBand_timeDeriv i) hr
  have hH := hrows.wideBand_slice_integrable i _ (hrows.wideBand_hessDefect i) hr
  have hG := hrows.wideBand_slice_integrable i _ (hrows.wideBand_gramDefect i) hr
  set ν := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint r with hν
  set D := rowBandTimeDeriv (X i) (y i) r with hDdef
  set H := rowBandHessDefect (X i) (y i) r with hHdef
  set G := rowBandGramDefect (X i) (y i) r with hGdef
  have hHb : Integrable (fun x => H x / b) ν := hH.div_const b
  have hc : Integrable (fun _ : (X i).data.M => b) ν := integrable_const b
  have h1 : Integrable (fun x => H x / b + b) ν := hHb.add hc
  have h2 : Integrable (fun x => D x + (H x / b + b)) ν := hD.add h1
  have h3 : Integrable (fun x => 2 * G x) ν := hG.const_mul 2
  have hm : (∫ x, rowBandBoxDefect (X i) (y i) r x ∂ν) ≤
      ∫ x, (D x + (H x / b + b) + 2 * G x) ∂ν :=
    integral_mono hB (h2.add h3) fun x => hrows.wideBand_box_pointwise hdim i hr x hb
  have e1 : (∫ x, (D x + (H x / b + b) + 2 * G x) ∂ν) =
      (∫ x, (D x + (H x / b + b)) ∂ν) + ∫ x, 2 * G x ∂ν := integral_add h2 h3
  have e2 : (∫ x, (D x + (H x / b + b)) ∂ν) = (∫ x, D x ∂ν) + ∫ x, (H x / b + b) ∂ν :=
    integral_add hD h1
  have e3 : (∫ x, (H x / b + b) ∂ν) = (∫ x, H x / b ∂ν) + ∫ _x, b ∂ν := integral_add hHb hc
  have e4 : (∫ x, H x / b ∂ν) = (∫ x, H x ∂ν) / b := integral_div b H
  have e5 : (∫ _x, b ∂ν) = b := by simp
  have e6 : (∫ x, 2 * G x ∂ν) = 2 * ∫ x, G x ∂ν := integral_const_mul 2 G
  rw [e1, e2, e3, e4, e5, e6] at hm
  exact hm

end Wide

/-- **`RowSliceBoxDefectBandLevelTwoStatement`.** -/
theorem rowSliceBoxDefectBandLevelTwo : RowSliceBoxDefectBandLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows _htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  refine tendsto_zero_of_eventually_le_small (fun i => intervalIntegral.integral_nonneg
    (by linarith) fun r _ => integral_nonneg fun z => abs_nonneg _) fun ε hε0 hε => ?_
  have he0 : 0 < ε ^ 2 / 32 := by positivity
  have he3 : ε ^ 2 / 32 ≤ 1 / 3 := by nlinarith
  have hb : 0 < ε / 8 := by positivity
  filter_upwards [hrows.tolerance_tendsto.eventually
      (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1),
    hrows.tolerance_tendsto.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 16))]
    with i hsm hδ
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmooth i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, hHi, -, -, hDi, hHb, -, -, hDb, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hHi hHb hDi hDb
  have hband : (X i).time - 3 ≤ (X i).time - 1 := by linarith
  let ν := fun r => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint r
  let Dm : ℝ → ℝ := fun r => ∫ x, rowBandTimeDeriv (X i) (y i) r x ∂ν r
  let Hm : ℝ → ℝ := fun r => ∫ x, rowBandHessDefect (X i) (y i) r x ∂ν r
  let Gm : ℝ → ℝ := fun r => ∫ x, rowBandGramDefect (X i) (y i) r x ∂ν r
  have hDc : ContinuousOn Dm (Icc ((X i).time - 3) ((X i).time - 1)) :=
    hrows.wideBand_moving i _ (hrows.wideBand_timeDeriv i)
  have hHc : ContinuousOn Hm (Icc ((X i).time - 3) ((X i).time - 1)) :=
    hrows.wideBand_moving i _ (hrows.wideBand_hessDefect i)
  have hGc : ContinuousOn Gm (Icc ((X i).time - 3) ((X i).time - 1)) :=
    hrows.wideBand_moving i _ (hrows.wideBand_gramDefect i)
  have iD : IntervalIntegrable Dm volume ((X i).time - 3) ((X i).time - 1) :=
    hDc.intervalIntegrable_of_Icc hband
  have iHb : IntervalIntegrable (fun r => Hm r / (ε / 8)) volume ((X i).time - 3)
      ((X i).time - 1) := (hHc.div_const _).intervalIntegrable_of_Icc hband
  have ic : IntervalIntegrable (fun _ : ℝ => ε / 8) volume ((X i).time - 3) ((X i).time - 1) :=
    intervalIntegrable_const
  have i1 : IntervalIntegrable (fun r => Hm r / (ε / 8) + ε / 8) volume ((X i).time - 3)
      ((X i).time - 1) := iHb.add ic
  have i2 : IntervalIntegrable (fun r => Dm r + (Hm r / (ε / 8) + ε / 8)) volume
      ((X i).time - 3) ((X i).time - 1) := iD.add i1
  have i3 : IntervalIntegrable (fun r => 2 * Gm r) volume ((X i).time - 3) ((X i).time - 1) :=
    (continuousOn_const.mul hGc).intervalIntegrable_of_Icc hband
  have hm : (∫ r in ((X i).time - 3)..((X i).time - 1),
      rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint) ≤
      ∫ r in ((X i).time - 3)..((X i).time - 1), (Dm r + (Hm r / (ε / 8) + ε / 8) + 2 * Gm r) :=
    intervalIntegral.integral_mono_on hband
      ((hrows.continuousOn_poleBoxMean i).intervalIntegrable_of_Icc hband) (i2.add i3)
      fun r hr => hrows.wideBand_box_slice hdim i hr hb
  have e1 : (∫ r in ((X i).time - 3)..((X i).time - 1),
      (Dm r + (Hm r / (ε / 8) + ε / 8) + 2 * Gm r)) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), (Dm r + (Hm r / (ε / 8) + ε / 8))) +
        ∫ r in ((X i).time - 3)..((X i).time - 1), 2 * Gm r :=
    intervalIntegral.integral_add i2 i3
  have e2 : (∫ r in ((X i).time - 3)..((X i).time - 1), (Dm r + (Hm r / (ε / 8) + ε / 8))) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), Dm r) +
        ∫ r in ((X i).time - 3)..((X i).time - 1), (Hm r / (ε / 8) + ε / 8) :=
    intervalIntegral.integral_add iD i1
  have e3 : (∫ r in ((X i).time - 3)..((X i).time - 1), (Hm r / (ε / 8) + ε / 8)) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r / (ε / 8)) +
        ∫ _r in ((X i).time - 3)..((X i).time - 1), ε / 8 :=
    intervalIntegral.integral_add iHb ic
  have e4 : (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r / (ε / 8)) =
      (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r) / (ε / 8) :=
    intervalIntegral.integral_div _ Hm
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
  have hD' : (∫ r in ((X i).time - 3)..((X i).time - 1), Dm r) ≤ ε ^ 2 / 32 := by
    rw [hDeq]
    exact (wideBand_integral_le he0 he3 hDi
      (fun t => integral_nonneg fun x => abs_nonneg _)).trans hDb
  have hH' : (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r) ≤ ε ^ 2 / 32 :=
    (wideBand_integral_le he0 he3 hHi
      (fun t => integral_nonneg fun x => normSq0S_nonneg _ _ _ _)).trans hHb
  have hG' : (∫ r in ((X i).time - 3)..((X i).time - 1), Gm r) ≤ 2 * δ i :=
    hrows.wideBand_gramDefect_le i
  have hHd : (∫ r in ((X i).time - 3)..((X i).time - 1), Hm r) / (ε / 8) ≤ ε / 4 := by
    rw [div_le_iff₀ hb]
    nlinarith
  nlinarith

/-! ## Closed assemblies -/

/-- **`RowSliceRadiusClaimTailLevelTwoStatement`**, with both box children proved. -/
theorem rowSliceRadiusClaimTailLevelTwo : RowSliceRadiusClaimTailLevelTwoStatement.{u} E :=
  rowSliceRadiusClaimTailLevelTwo_of_boxChildren rowSliceBoxDefectBandLevelTwo
    rowSliceBoxDuhamelLevelTwo

/-- **`RowSliceRadiusTailLevelTwoStatement`**: the Claim tail and the small-`q` tail. -/
theorem rowSliceRadiusTailLevelTwo : RowSliceRadiusTailLevelTwoStatement.{u} E :=
  rowSliceRadiusTailLevelTwo_of_children rowSliceRadiusClaimTailLevelTwo
    rowSliceSmallRadialTailLevelTwo

end RicciFlow.Bamler.Structure
