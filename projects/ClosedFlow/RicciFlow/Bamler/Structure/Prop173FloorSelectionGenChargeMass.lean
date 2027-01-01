/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargeMassRow
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargeMassPrefix
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargeMassHessian

/-! # The mass of the `k`-coordinate charge (`Lem_R_omega_n2_omega`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_R_omega_n2_omega` (line 6575).
This file proves the frozen child `SplitStoppingChargeMassStatementGen E n` of
`Prop173FloorSelectionGenStoppingTest` (`splitStoppingChargeMassStatementGen_holds`), the
`k = n - 2` form of `original_slicing_charge_measure_finite_and_le`.

On an original row with tolerance `δ ≤ chargeMassToleranceGen n`, `α ≤ 1/(5120 (n + 2))` and
`β > 0`, the charge density `|R| u_{k,β} + Σ_l (8 W_l - □ u_{l,β})` is continuous on the band
and nonnegative (`abs_regularizedPrefixJacobianGen_heat_le`), so the charge measure is finite
with mass `∫∫ χ Q e^{αf} dν`. This splits into the scalar term and the `k + 1` prefix terms
(`chargeMass_scalar_term_le`, `chargeMass_prefix_term_le`), bounded with the Gram-Jacobian
`L²` error (`splitPrefixRegularized_error_sq_le_chargeMass`) and the weighted Hessian bound
(`splitHessianSummand_weighted_le_chargeMass`). The budget `chargeMassBoundGen n A k δ β` is
jointly continuous and vanishes at `(0, 0)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The parameters -/

/-- The row tolerance in dimension `d`. -/
def chargeMassToleranceGen (d : ℕ) : ℝ :=
  1 / (32 * (16 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4)) ^ 2)

theorem chargeMassToleranceGen_pos (d : ℕ) : 0 < chargeMassToleranceGen d := by
  unfold chargeMassToleranceGen
  positivity

/-- The tolerance meets the three smallness conditions used on a row. -/
theorem chargeMassToleranceGen_le (d : ℕ) :
    chargeMassToleranceGen d ≤ 1 / 8 ∧
      chargeMassToleranceGen d ≤ (1 / (2 * (d : ℝ) + 4)) ^ 2 / 32 ∧
      chargeMassToleranceGen d ≤ (min (1 / 4 : ℝ) (16 * ((d : ℝ) + 1))⁻¹) ^ 2 / 2 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA : (1 : ℝ) ≤ 16 * ((d : ℝ) + 1) := by linarith only [hd]
  have hB : (4 : ℝ) ≤ 2 * (d : ℝ) + 4 := by linarith only [hd]
  have hD1 : 16 * ((d : ℝ) + 1) ≤ 16 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4) :=
    le_mul_of_one_le_right (by positivity) (by linarith only [hB])
  have hD2 : 2 * (d : ℝ) + 4 ≤ 16 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4) :=
    le_mul_of_one_le_left (by positivity) hA
  have hD0 : 0 < 16 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4) := by positivity
  set D := 16 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4) with hDdef
  have hD4 : 4 ≤ D := hB.trans hD2
  unfold chargeMassToleranceGen
  rw [← hDdef]
  refine ⟨?_, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hD4]
  · rw [div_pow, one_pow, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h := pow_le_pow_left₀ (by positivity) hD2 2
    nlinarith only [h]
  · have hmin : min (1 / 4 : ℝ) (16 * ((d : ℝ) + 1))⁻¹ = (16 * ((d : ℝ) + 1))⁻¹ := by
      apply min_eq_right
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hd])
    rw [hmin, inv_pow, ← one_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h := pow_le_pow_left₀ (by positivity) hD1 2
    nlinarith only [h]

/-- The mass budget of the `k`-coordinate charge in dimension `d`. -/
def chargeMassBoundGen (d : ℕ) (A : ℝ) (k : ℕ) (δ β : ℝ) : ℝ :=
  Real.sqrt ((d : ℝ) * δ) * Real.sqrt (chargeMassWeightConstantGen d A) +
    Real.sqrt (7 / 2 * (2 * chargeMassGramErrorGen d k δ + 2 * β ^ 2)) *
      Real.sqrt (chargeMassWeightConstantGen d A) +
    ((k : ℝ) + 1) * (8 * chargeMassHessianBoundGen d d k δ +
      Real.sqrt (7 / 2 * (2 * chargeMassGramErrorGen d k δ + 2 * β ^ 2)) *
        Real.sqrt (chargeMassWeightConstantGen d A))

theorem continuous_chargeMassBoundGen (d : ℕ) (A : ℝ) (k : ℕ) :
    Continuous (fun z : ℝ × ℝ => chargeMassBoundGen d A k z.1 z.2) := by
  unfold chargeMassBoundGen chargeMassGramErrorGen chargeMassHessianBoundGen
  fun_prop

theorem chargeMassBoundGen_zero (d : ℕ) (A : ℝ) (k : ℕ) : chargeMassBoundGen d A k 0 0 = 0 := by
  simp [chargeMassBoundGen, chargeMassGramErrorGen, chargeMassHessianBoundGen]

/-! ## One row -/

/-- **The charge of one original row is finite with mass at most the budget.** -/
theorem ClosedUnitRicciSource.splitStoppingChargeMeasureGen_finite_and_le
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α β : ℝ} (hδ : 0 < δ)
    (hδ0 : δ ≤ chargeMassToleranceGen (Module.finrank ℝ E))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2)))) (hβ : 0 < β) :
    IsFiniteMeasure (X.splitStoppingChargeMeasureGen y α β) ∧
      X.splitStoppingChargeMeasureGen y α β univ ≤
        ENNReal.ofReal (chargeMassBoundGen (Module.finrank ℝ E) A k δ β) := by
  classical
  obtain ⟨hδ8, hδG, hδH⟩ := chargeMassToleranceGen_le (Module.finrank ℝ E)
  have hδI : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ, hδ0.trans hδ8⟩
  let d := Module.finrank ℝ E
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let p := X.data.basepoint
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let χ := macroJacobianTimeCutoff
  let w := fun t x => Real.exp (α * kernelPotential g K t 0 p x)
  let U := fun l : Fin (k + 1) => splitPrefixRegularizedJacobianGen X y l β
  let SC := fun t x => |metricScalarAt (g t) x| * U (Fin.last k) t x
  let Q := fun (l : Fin (k + 1)) t x => 8 * splitHessianSummandGen X y l t x -
    (derivWithin (fun r => U l r x) (Icc (-4 : ℝ) (-1 / 2)) t - sliceLaplacian g t (U l t) x)
  let F := fun t x => χ t * splitStoppingChargeDensityGen X y β t x * w t x
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδI.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ha8 : a ≤ -8 := by linarith only [haδ, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδI.2]
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hgD : LocallySmoothOn g D := (show LocallySmoothOn g (Icc a 0) from hg).mono hDtime
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hRF : RicciFlow.Geometry.Flow.IsRicciFlowOn g D :=
    X.data.isSolution.isRicciFlowOn_Icc hgD (hDtime.trans hcarrier)
      (Ioo_subset_Icc_self.trans (hDtime.trans hJ))
  have hf (l : Fin (k + 1)) : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (splitPrefixCoordinatesGen y l i)) (D ×ˢ (univ : Set X.data.M)) :=
    fun i => (hy.smooth _).mono (prod_mono hsub Subset.rfl)
  have hheat (l : Fin (k + 1)) : ∀ i s, s ∈ D → ∀ z : X.data.M,
      HasDerivWithinAt (fun r => splitPrefixCoordinatesGen y l i r z)
        (laplacian (LeviCivita (g s)) (g s) (splitPrefixCoordinatesGen y l i s) z) D s :=
    fun i s hs z => (hy.heat _ s (hsub hs) z).mono hsub
  have hU (l : Fin (k + 1)) :
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry (U l)) (D ×ˢ univ) :=
    regularizedPrefixJacobianGen_contMDiffOn g (splitPrefixCoordinatesGen y l) hgD (hf l) hβ
  -- continuity
  have hQc (l : Fin (k + 1)) : ContinuousOn (Function.uncurry (Q l)) (D ×ˢ univ) := by
    have hW := X.splitHessianSummandGen_continuousOn_chargeMass hδI ha hJ y hy l
    have hR := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
      hmetric (hU l)).continuousOn
    exact ((continuousOn_const.mul hW).sub hR).congr fun _ _ => rfl
  have hRc : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hSCc : ContinuousOn (Function.uncurry SC) (D ×ˢ univ) :=
    (hRc.abs.mul (hU (Fin.last k)).continuousOn).congr fun _ _ => rfl
  have hf0 := (kernelPotential_contMDiffOn_earlier hK le_rfl p).mono
    (prod_mono hbefore Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf0.continuousOn.const_mul α)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => χ z.1) (D ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hdens : ContinuousOn (Function.uncurry (splitStoppingChargeDensityGen X y β))
      (D ×ˢ univ) :=
    (hSCc.add (continuousOn_finsetSum Finset.univ fun l _ => hQc l)).congr fun _ _ => rfl
  have hFc : ContinuousOn (Function.uncurry F) (D ×ˢ univ) :=
    ((hχc.mul hdens).mul hwc).congr fun _ _ => rfl
  -- nonnegativity
  have hQ0 (l : Fin (k + 1)) (t : ℝ) (ht : t ∈ D) (x : X.data.M) : 0 ≤ Q l t x := by
    have h := abs_regularizedPrefixJacobianGen_heat_le g (splitPrefixCoordinatesGen y l)
      (-4) (-1 / 2) (by norm_num) hRF (hf l) (hheat l) x t ht hβ
    change 0 ≤ 8 * splitHessianSummandGen X y l t x -
      (derivWithin (fun r => U l r x) (Icc (-4 : ℝ) (-1 / 2)) t - sliceLaplacian g t (U l t) x)
    rw [splitHessianSummandGen_eq_prefixHessianWeightGen]
    exact (abs_nonneg _).trans h
  have hF0 : ∀ t ∈ D, ∀ x, 0 ≤ F t x := by
    intro t ht x
    have hSC : 0 ≤ SC t x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hsum : 0 ≤ ∑ l, Q l t x := Finset.sum_nonneg fun l _ => hQ0 l t ht x
    have hχ := (macroJacobianTimeCutoff_mem_Icc t).1
    have hw : 0 ≤ w t x := Real.exp_nonneg _
    change 0 ≤ χ t * (SC t x + ∑ l, Q l t x) * w t x
    positivity
  have hfinite := hK.conjugateSpacetimeChargeMeasure_isFiniteMeasure hg
    (by linarith only [ha8] : a < -4) (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (by norm_num : (-1 / 2 : ℝ) < 0) p F hFc hF0
  refine ⟨hfinite, ?_⟩
  change conjugateSpacetimeChargeMeasure g K 0 p (-4) (-1 / 2) F univ ≤ _
  rw [hK.conjugateSpacetimeChargeMeasure_univ hg (by linarith only [ha8] : a < -4)
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) p F hFc hF0]
  apply ENNReal.ofReal_le_ofReal
  -- the two families of estimates
  have hn' : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hα8 : α ∈ Icc (0 : ℝ) (1 / 8) := ⟨hα.1, hα.2.trans (by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hn'])⟩
  have hP (l : Fin (k + 1)) : ∀ t ∈ D, (∫ x, (U l t x - 1) ^ 2 ∂ν t) ≤
      2 * chargeMassGramErrorGen d k δ + 2 * β ^ 2 := fun t ht =>
    X.splitPrefixRegularized_error_sq_le_chargeMass htime hδ d (hδ0.trans hδG) ha hJ hk y hy
      l hβ ht
  have hH (l : Fin (k + 1)) := (X.splitHessianSummand_weighted_le_chargeMass htime hδ d
    (hδ0.trans hδH) ha hJ (hk.trans (Nat.le_add_right _ 3)) y hy hα8 l).2
  have hTerm (l : Fin (k + 1)) := X.chargeMass_prefix_term_le hn A htime hδI ha hJ hN hstatic hα
    y hy hβ l (hH l) (hP l)
  have hScalar := X.chargeMass_scalar_term_le hn A htime hδI ha hJ hN hstatic hα y hy hβ
    (hP (Fin.last k))
  -- the decomposition of the mass
  have hi (V : ℝ → X.data.M → ℝ) (hV : ContinuousOn (Function.uncurry V) (D ×ˢ univ))
      (t : ℝ) (ht : t ∈ D) : Integrable (V t) (ν t) := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl p
    exact (continuousOn_univ.mp (hV.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSCw : ContinuousOn (Function.uncurry fun t x => χ t * SC t x * w t x) (D ×ˢ univ) :=
    ((hχc.mul hSCc).mul hwc).congr fun _ _ => rfl
  have hQw (l : Fin (k + 1)) :
      ContinuousOn (Function.uncurry fun t x => χ t * Q l t x * w t x) (D ×ˢ univ) :=
    ((hχc.mul (hQc l)).mul hwc).congr fun _ _ => rfl
  have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, F t x ∂ν t) =
      (∫ x, χ t * SC t x * w t x ∂ν t) + ∑ l, ∫ x, χ t * Q l t x * w t x ∂ν t := by
    have hpt : (fun x => F t x) =
        fun x => χ t * SC t x * w t x + ∑ l, χ t * Q l t x * w t x := by
      funext x
      change χ t * (SC t x + ∑ l, Q l t x) * w t x = _
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    calc (∫ x, F t x ∂ν t)
        = ∫ x, (χ t * SC t x * w t x + ∑ l, χ t * Q l t x * w t x) ∂ν t := by rw [hpt]
      _ = (∫ x, χ t * SC t x * w t x ∂ν t) + ∫ x, ∑ l, χ t * Q l t x * w t x ∂ν t :=
        integral_add (hi _ hSCw t ht)
          (integrable_finsetSum Finset.univ fun l _ => hi _ (hQw l) t ht)
      _ = _ := by rw [integral_finsetSum Finset.univ fun l _ => hi _ (hQw l) t ht]
  have hiQ (l : Fin (k + 1)) : IntervalIntegrable
      (fun t => ∫ x, χ t * Q l t x * w t x ∂ν t) volume (-4) (-1 / 2) := (hTerm l).1
  have hiSum : IntervalIntegrable
      (fun t => ∑ l, ∫ x, χ t * Q l t x * w t x ∂ν t) volume (-4) (-1 / 2) := by
    have h := IntervalIntegrable.sum Finset.univ fun l _ => hiQ l
    rwa [Finset.sum_fn] at h
  have htime_eq : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, F t x ∂ν t) =
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * SC t x * w t x ∂ν t) +
        ∑ l, ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * Q l t x * w t x ∂ν t := by
    rw [← intervalIntegral.integral_finsetSum fun l _ => hiQ l,
      ← intervalIntegral.integral_add hScalar.1 hiSum]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ -1 / 2)] at ht
    exact hspace t ht
  change (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, F t x ∂ν t) ≤ _
  rw [htime_eq]
  have hsum : (∑ l : Fin (k + 1), ∫ t in (-4 : ℝ)..(-1 / 2),
      ∫ x, χ t * Q l t x * w t x ∂ν t) ≤
      ∑ _l : Fin (k + 1), (8 * chargeMassHessianBoundGen d d k δ +
        Real.sqrt (7 / 2 * (2 * chargeMassGramErrorGen d k δ + 2 * β ^ 2)) *
          Real.sqrt (chargeMassWeightConstantGen d A)) :=
    Finset.sum_le_sum fun l _ => (hTerm l).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  exact add_le_add hScalar.2 hsum

/-! ## The child -/

/-- **`Lem_R_omega_n2_omega` holds.** -/
theorem splitStoppingChargeMassStatementGen_holds {n : ℕ} :
    SplitStoppingChargeMassStatementGen.{u} E n := by
  intro hdim hn A
  subst hdim
  refine ⟨1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2)), by positivity, fun α hα => ?_⟩
  refine ⟨fun δ β => chargeMassBoundGen (Module.finrank ℝ E) A (Module.finrank ℝ E - 2) δ β,
    continuous_chargeMassBoundGen _ A _, chargeMassBoundGen_zero _ A _,
    chargeMassToleranceGen (Module.finrank ℝ E), chargeMassToleranceGen_pos _, ?_⟩
  intro X δ y hrow hδ β hβ
  obtain ⟨htime, hδ0, -, ha, hJ, hN, hy, -, hstatic⟩ := hrow
  exact X.splitStoppingChargeMeasureGen_finite_and_le (by omega) A htime hδ0 hδ ha hJ hN
    hstatic (by omega) y hy ⟨hα.1.le, hα.2⟩ hβ

end RicciFlow.Bamler.Structure
