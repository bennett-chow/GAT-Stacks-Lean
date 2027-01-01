/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusDominationGaussian
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadius
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargeMass
import RicciFlow.Bamler.Structure.BadCenterChargeDomination

/-! # The annulus charge domination for `k` coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`,
`Cl_splitting_x_pp` and the charge estimate (lines 6903–6940).

This file proves the frozen child `SplitChargedRadiusDominationStatementGen E n` of
`Prop173FloorSelectionGenChargedRadius` (`splitChargedRadiusDominationStatementGen_holds`), the
general-`n` form of `uniform_annulus_charge_domination`. The constants are `α₀ = 1/2`,
`κ = stoppingWindowGaussianDecayRate α / 4`, `L₀ = 2 √(2 H_n) + 2`, `δ₀ = 1/512` and
`C = (C₁ + C₂) (16π)^{nα/2}` with `C₁`, `C₂` from the general-`n` Gaussian localization and
tail (`Prop173FloorSelectionGenChargedRadiusDominationGaussian`).

On the window `[t - ρ², t - σρ²]` the pole kernel is dominated pointwise by
`C K(p, 0) e^{α f} (Σ_{j<N} w_j 1_{P_j} + w_N)` (`le_mul_weighted_indicator_sum`); the charge
density is nonnegative and continuous on the band, so Tonelli over the conjugate charge
(`lintegral_conjugateSpacetimeChargeMeasure`) and the weighted ball masses
(`lintegral_le_weighted_ball_masses`) give the bound. The dyadic summation is dimension-free.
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
open RicciFlow.Bamler.Variance RicciFlow.Bamler.Transport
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

/-- The `k`-coordinate charge density is continuous and nonnegative on the band
`[-4, -1/2]` (as in `splitStoppingChargeMeasureGen_finite_and_le`). -/
private theorem ClosedUnitRicciSource.crDom_density_continuousOn_nonneg
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} (hδI : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (Function.uncurry (splitStoppingChargeDensityGen X y β))
        (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) ∧
      ∀ t ∈ Icc (-4 : ℝ) (-1 / 2), ∀ x, 0 ≤ splitStoppingChargeDensityGen X y β t x := by
  classical
  let g := X.data.S.base.metric
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let U := fun l : Fin (k + 1) => splitPrefixRegularizedJacobianGen X y l β
  let SC := fun t x => |metricScalarAt (g t) x| * U (Fin.last k) t x
  let Q := fun (l : Fin (k + 1)) t x => 8 * splitHessianSummandGen X y l t x -
    (derivWithin (fun r => U l r x) (Icc (-4 : ℝ) (-1 / 2)) t - sliceLaplacian g t (U l t) x)
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδI.1]
    linarith only [hδI.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ha8 : a ≤ -8 := by linarith only [haδ, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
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
  have hQc (l : Fin (k + 1)) : ContinuousOn (Function.uncurry (Q l)) (D ×ˢ univ) := by
    have hW := X.splitHessianSummandGen_continuousOn_chargeMass hδI ha hJ y hy l
    have hR := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
      hmetric (hU l)).continuousOn
    exact ((continuousOn_const.mul hW).sub hR).congr fun _ _ => rfl
  have hRc : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hSCc : ContinuousOn (Function.uncurry SC) (D ×ˢ univ) :=
    (hRc.abs.mul (hU (Fin.last k)).continuousOn).congr fun _ _ => rfl
  refine ⟨(hSCc.add (continuousOn_finsetSum Finset.univ fun l _ => hQc l)).congr
    fun _ _ => rfl, ?_⟩
  have hQ0 (l : Fin (k + 1)) (t : ℝ) (ht : t ∈ D) (x : X.data.M) : 0 ≤ Q l t x := by
    have h := abs_regularizedPrefixJacobianGen_heat_le g (splitPrefixCoordinatesGen y l)
      (-4) (-1 / 2) (by norm_num) hRF (hf l) (hheat l) x t ht hβ
    change 0 ≤ 8 * splitHessianSummandGen X y l t x -
      (derivWithin (fun r => U l r x) (Icc (-4 : ℝ) (-1 / 2)) t - sliceLaplacian g t (U l t) x)
    rw [splitHessianSummandGen_eq_prefixHessianWeightGen]
    exact (abs_nonneg _).trans h
  intro t ht x
  have hSC : 0 ≤ SC t x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsum : 0 ≤ ∑ l, Q l t x := Finset.sum_nonneg fun l _ => hQ0 l t ht x
  change 0 ≤ SC t x + ∑ l, Q l t x
  positivity

/-- **The annulus charge domination for `k = n - 2` coordinates holds.** -/
theorem splitChargedRadiusDominationStatementGen_holds {n : ℕ} :
    SplitChargedRadiusDominationStatementGen.{u} E n := by
  intro hdim _hn2 A G
  subst hdim
  have hn : 0 < Module.finrank ℝ E := by omega
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro σ hσ α hα
  have hc₀ : σ ∈ Ioc (0 : ℝ) 1 := ⟨hσ.1, by linarith only [hσ.2]⟩
  obtain ⟨hrate, C₁, hC₁, hloc⟩ :=
    crDom_uniform_window_gaussian_localization.{u, uE} (E := E) hn A G hc₀ hα
  obtain ⟨C₂, hC₂, htail⟩ := crDom_uniform_window_gaussian_tail.{u, uE} (E := E) hn A G hc₀ hα
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = stoppingWindowGaussianDecayRate α / 4 := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀def⟩ : ∃ L₀ : ℝ,
      L₀ = 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
      C = (C₁ + C₂) * (16 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2 * α) := ⟨_, rfl⟩
  have hL₀ : 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 ≤ L₀ := hL₀def.ge
  have hL0 : 0 ≤ L₀ := by
    linarith only [hL₀, Real.sqrt_nonneg (2 * Hn (Module.finrank ℝ E))]
  have hC : 0 < C := by
    rw [hCdef]
    exact mul_pos (by linarith only [hC₁, hC₂]) (Real.rpow_pos_of_pos (by positivity) _)
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos hrate (by norm_num)
  refine ⟨C, κ, L₀, 1 / 512, hC, hκ,
    by linarith only [hL₀, Real.sqrt_nonneg (2 * Hn (Module.finrank ℝ E))], by norm_num, ?_⟩
  intro X δ y hrow hδ t ht q hpot ρ hρ N hstart β hβ hfin
  have hρ0 : 0 < ρ := hρ.1
  obtain ⟨htime, hδ0, -, ha0, hJ0, hN, hy, -, hstatic⟩ := hrow
  have ha : X.kernelStart ≤ splittingStart X.time δ 1 := by rw [htime]; exact ha0
  have hJ : Icc X.kernelStart X.time ⊆ X.domain.regular := by rw [htime]; exact hJ0
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ0, by linarith only [hδ]⟩
  let _ : IsFiniteMeasure (X.splitStoppingChargeMeasureGen y α β) :=
    ⟨lt_top_iff_ne_top.mpr hfin⟩
  let P : ℕ → Set (X.data.M × ℝ) := fun j =>
    kernelParabolicBall X.isKernel (q, t) (2 ^ j * L₀ * ρ).toNNReal
  have hP (j : ℕ) : MeasurableSet (P j) := measurableSet_kernelParabolicBall X.isKernel _ _
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hb := dyadicGaussianWeight_nonneg κ L₀
  -- time bookkeeping
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ0]
    linarith only [hδ]
  have ha8 : X.kernelStart ≤ -8 := by
    have hh := ha0
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hρsq0 : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have hσρ : σ * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith only [hρsq0, hσ.2]
  have hσρ0 : 0 < σ * ρ ^ 2 := mul_pos hσ.1 hρsq0
  have hle : t - ρ ^ 2 ≤ t - σ * ρ ^ 2 := by linarith only [hσρ]
  have hWband (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) :
      s ∈ Icc (-3 : ℝ) (-1) :=
    ⟨by linarith only [hs.1, ht.1, hρsq], by linarith only [hs.2, ht.2, hσρ0]⟩
  have hWage (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) :
      t - s ∈ Icc (σ * ρ ^ 2) (2 * ρ ^ 2) :=
    ⟨by linarith only [hs.2], by linarith only [hs.1, hρsq0]⟩
  have htb : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  -- pointwise kernel domination on the window
  have hpt (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) (x : X.data.M) :
      ρ ^ Module.finrank ℝ E * X.kernel q t x s ≤
        C * (X.kernel X.data.basepoint 0 x s * Real.exp (α * kernelPotential
          X.data.S.base.metric X.kernel s 0 X.data.basepoint x)) *
        (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j * (P j).indicator 1 (x, s) +
          dyadicGaussianWeight κ L₀ N) := by
    have hage := hWage s hs
    have hs3 := hWband s hs
    have has : X.kernelStart ≤ s := by linarith only [ha8, hs3.1]
    have hst : s < t := by linarith only [hage.1, hσρ0]
    obtain ⟨w, hw⟩ := X.isKernel.exists_isHnCenter hg hSR has hst.le htb q
    have hK0 : 0 ≤ X.kernel X.data.basepoint 0 x s := by
      have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl
        X.data.basepoint x).le
      simpa only [htime] using hh
    have hk0 : 0 ≤ X.kernel X.data.basepoint 0 x s ^ (1 - α) := Real.rpow_nonneg hK0 _
    have hweight := X.crDom_kernel_rpow_one_sub_le_weighted htime
      ⟨hα.1.le, by linarith only [hα.2]⟩ has
      ⟨by linarith only [hs3.1], by linarith only [hs3.2]⟩ x
    have hS0 : 0 ≤ ∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j *
        (P j).indicator 1 (x, s) + dyadicGaussianWeight κ L₀ N :=
      add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hb j)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (hb N)
    calc ρ ^ Module.finrank ℝ E * X.kernel q t x s ≤
          ((C₁ + C₂) * X.kernel X.data.basepoint 0 x s ^ (1 - α)) *
          (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j * (P j).indicator 1 (x, s) +
            dyadicGaussianWeight κ L₀ N) := by
          apply le_mul_weighted_indicator_sum N _ hb P (x, s)
            (mul_nonneg (by linarith only [hC₁, hC₂]) hk0)
          · intro _
            have h1 := hloc X htime hδ8 ha hJ hN hstatic ht hρ hage q hpot w hw x
            have he : Real.exp (-stoppingWindowGaussianDecayRate α *
                (riemannianEDistOf (X.data.S.base.metric s) w x).toReal ^ 2 / ρ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sq_nonneg _))
                (sq_nonneg _))
            have hA := mul_le_mul_of_nonneg_left he (mul_nonneg hC₁.le hk0)
            have hB := mul_nonneg hC₂.le hk0
            rw [show dyadicGaussianWeight κ L₀ 0 = 1 from rfl]
            linarith only [h1, hA, hB]
          · intro j hj hz
            have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
            have hL : 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 ≤ 2 ^ j * L₀ :=
              hL₀.trans (le_mul_of_one_le_left hL0 hpow)
            have hpowN : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj.le
            have h0 : 0 ≤ 2 ^ j * L₀ * ρ :=
              mul_nonneg (mul_nonneg (by positivity) hL0) hρ.1.le
            have hrad : (2 ^ j * L₀ * ρ) ^ 2 ≤ (2 ^ N * L₀ * ρ) ^ 2 := by
              have h1 : 2 ^ j * L₀ * ρ ≤ 2 ^ N * L₀ * ρ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpowN hL0) hρ.1.le
              exact pow_le_pow_left₀ h0 h1 2
            have hst2 : X.kernelStart ≤ t - (2 ^ j * L₀ * ρ) ^ 2 := by
              linarith only [hstart, hrad]
            have h2 := htail X htime hδ8 ha hJ hN hstatic ht hρ hage q hpot (2 ^ j * L₀) hL
              hst2 w hw x (by
                intro hmem
                apply hz
                have hm := mem_kernelParabolicBall_of_mem_neighborhood X.isKernel _ _ _ hmem
                change (x, s) ∈ kernelParabolicBall X.isKernel (q, t)
                  (2 ^ j * L₀ * ρ).toNNReal
                rw [Real.toNNReal_of_nonneg h0]
                exact hm)
            have hB := mul_nonneg (mul_nonneg hC₁.le hk0) (Real.exp_pos
              (-(stoppingWindowGaussianDecayRate α / 4) * (2 ^ j * L₀) ^ 2)).le
            rw [show dyadicGaussianWeight κ L₀ (j + 1) =
              Real.exp (-(stoppingWindowGaussianDecayRate α / 4) * (2 ^ j * L₀) ^ 2) by
                rw [hκdef]; rfl]
            linarith only [h2, hB]
      _ = ((C₁ + C₂) * (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j *
            (P j).indicator 1 (x, s) + dyadicGaussianWeight κ L₀ N)) *
            X.kernel X.data.basepoint 0 x s ^ (1 - α) := by ring
      _ ≤ ((C₁ + C₂) * (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j *
            (P j).indicator 1 (x, s) + dyadicGaussianWeight κ L₀ N)) *
            ((16 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2 * α) *
              (X.kernel X.data.basepoint 0 x s *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x))) :=
          mul_le_mul_of_nonneg_left hweight (mul_nonneg (by linarith only [hC₁, hC₂]) hS0)
      _ = _ := by rw [hCdef]; ring
  -- the charge measure, its density and Tonelli
  have hK0 : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg0 := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ0
  have hDtime : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc X.kernelStart 0 := fun s hs =>
    ⟨by linarith only [ha8, hs.1], by linarith only [hs.2]⟩
  have hbefore : Icc (-4 : ℝ) (-1 / 2) ⊆ Ico X.kernelStart 0 := fun s hs =>
    ⟨(hDtime hs).1, by linarith only [hs.2]⟩
  obtain ⟨hQc, hQ0⟩ := X.crDom_density_continuousOn_nonneg hδ8 ha0 hJ0 y hy hβ
  have hfc := (kernelPotential_contMDiffOn_earlier hK0 le_rfl X.data.basepoint).continuousOn.mono
    (prod_mono hbefore Subset.rfl)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1)
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry fun s x => macroJacobianTimeCutoff s *
      splitStoppingChargeDensityGen X y β s x *
      Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0 X.data.basepoint x))
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) :=
    ((hχc.mul hQc).mul (Real.continuous_exp.comp_continuousOn (hfc.const_mul α))).congr
      (fun _ _ => rfl)
  let H : X.data.M × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (C *
    (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j * (P j).indicator 1 z +
      dyadicGaussianWeight κ L₀ N))
  have hHm : Measurable H :=
    (measurable_const.mul ((Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_one.indicator (hP j))).add
        measurable_const)).ennreal_ofReal
  have hrep := hK0.lintegral_conjugateSpacetimeChargeMeasure hg0
    (by linarith only [ha8] : X.kernelStart < -4) (by norm_num : (-1 / 2 : ℝ) < 0)
    X.data.basepoint _ hFc H hHm
  -- the weighted ball masses
  have hlin : ∫⁻ z, H z ∂X.splitStoppingChargeMeasureGen y α β ≤ ENNReal.ofReal C *
      (∑ j ∈ Finset.range N, ENNReal.ofReal (dyadicGaussianWeight κ L₀ j) *
        X.splitStoppingChargeMeasureGen y α β (P j) +
        ENNReal.ofReal (dyadicGaussianWeight κ L₀ N) *
          X.splitStoppingChargeMeasureGen y α β univ) := by
    refine le_of_le_of_eq (lintegral_le_weighted_ball_masses (N := N)
      (X.splitStoppingChargeMeasureGen y α β) H 1 measurable_one P hP
      (fun j => ENNReal.ofReal (dyadicGaussianWeight κ L₀ j))
      (ENNReal.ofReal (dyadicGaussianWeight κ L₀ N)) (ENNReal.ofReal C) fun z => ?hdom) ?heq
    case heq => simp only [withDensity_one]
    case hdom =>
      have hterm (j : ℕ) : ENNReal.ofReal (dyadicGaussianWeight κ L₀ j * (P j).indicator 1 z) =
          ENNReal.ofReal (dyadicGaussianWeight κ L₀ j) * (P j).indicator 1 z := by
        by_cases hz : z ∈ P j <;> simp [hz]
      apply le_of_eq
      simp only [H, Pi.one_apply, mul_one]
      have hj0 : ∀ j ∈ Finset.range N,
          0 ≤ dyadicGaussianWeight κ L₀ j * (P j).indicator 1 z := fun j _ =>
        mul_nonneg (hb j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (Finset.sum_nonneg hj0) (hb N),
        ENNReal.ofReal_sum_of_nonneg hj0]
      simp only [hterm]
  -- the pole-kernel window integral against the weighted macro charge
  have hmain : ENNReal.ofReal (ρ ^ Module.finrank ℝ E *
      ∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x, splitStoppingChargeDensityGen X y β s x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
      ∫⁻ z, H z ∂X.splitStoppingChargeMeasureGen y α β := by
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hle]
    calc _ ≤ ENNReal.ofReal (ρ ^ Module.finrank ℝ E) *
            ∫⁻ s in Ioc (t - ρ ^ 2) (t - σ * ρ ^ 2),
            ∫⁻ x, ENNReal.ofReal (splitStoppingChargeDensityGen X y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s := by
          gcongr
          exact (ofReal_integral_le_lintegral_ofReal _ _).trans
            (lintegral_mono fun s => ofReal_integral_le_lintegral_ofReal _ _)
      _ = ∫⁻ s in Ioc (t - ρ ^ 2) (t - σ * ρ ^ 2), ENNReal.ofReal (ρ ^ Module.finrank ℝ E) *
            ∫⁻ x, ENNReal.ofReal (splitStoppingChargeDensityGen X y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ s in Icc (t - ρ ^ 2) (t - σ * ρ ^ 2), ENNReal.ofReal (ρ ^ Module.finrank ℝ E) *
            ∫⁻ x, ENNReal.ofReal (splitStoppingChargeDensityGen X y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s :=
          lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ ∫⁻ s in Icc (t - ρ ^ 2) (t - σ * ρ ^ 2), ∫⁻ x, ENNReal.ofReal
            ((macroJacobianTimeCutoff s * splitStoppingChargeDensityGen X y β s x *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x)) * X.kernel X.data.basepoint 0 x s) * H (x, s)
              ∂sliceVolume X.data.S.base.metric s := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs => ?_)
          have hs3 := hWband s hs
          have has : X.kernelStart ≤ s := by linarith only [ha8, hs3.1]
          have hst : s < t := by linarith only [(hWage s hs).1, hσρ0]
          have hKc : Measurable (fun x => ENNReal.ofReal (X.kernel q t x s)) :=
            ((X.isKernel.smooth.contMDiff_spatial has hst htb).continuous.comp
              (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            conjugateKernelMeasure_of_lt _ _ hst]
          refine (lintegral_withDensity_le_lintegral_mul _ hKc _).trans
            (lintegral_mono fun x => ?_)
          have hQx := hQ0 s ⟨by linarith only [hs3.1], by linarith only [hs3.2]⟩ x
          have hKq : 0 ≤ X.kernel q t x s := (X.isKernel.positive s t has hst htb q x).le
          have hK0x : 0 ≤ X.kernel X.data.basepoint 0 x s := by
            have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl
              X.data.basepoint x).le
            simpa only [htime] using hh
          have hχ := macroJacobianTimeCutoff_eq_one hs3
          simp only [Pi.mul_apply, H]
          rw [← ENNReal.ofReal_mul (p := ρ ^ Module.finrank ℝ E) (by positivity),
            ← ENNReal.ofReal_mul hKq,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg
              (macroJacobianTimeCutoff_mem_Icc s).1 hQx) (Real.exp_pos _).le) hK0x)]
          apply ENNReal.ofReal_le_ofReal
          rw [hχ]
          calc X.kernel q t x s * (ρ ^ Module.finrank ℝ E *
                splitStoppingChargeDensityGen X y β s x)
              = (ρ ^ Module.finrank ℝ E * X.kernel q t x s) *
                  splitStoppingChargeDensityGen X y β s x := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hpt s hs x) hQx
            _ = _ := by ring
      _ ≤ ∫⁻ s in Icc (-4 : ℝ) (-1 / 2), ∫⁻ x, ENNReal.ofReal
            ((macroJacobianTimeCutoff s * splitStoppingChargeDensityGen X y β s x *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x)) * X.kernel X.data.basepoint 0 x s) * H (x, s)
              ∂sliceVolume X.data.S.base.metric s :=
          lintegral_mono_set fun s hs =>
            ⟨by linarith only [(hWband s hs).1], by linarith only [(hWband s hs).2]⟩
      _ = _ := hrep.symm
  -- back to real numbers
  have hterm_ne (j : ℕ) : ENNReal.ofReal (dyadicGaussianWeight κ L₀ j) *
      X.splitStoppingChargeMeasureGen y α β (P j) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hsum_ne := ENNReal.sum_ne_top.mpr fun j (_ : j ∈ Finset.range N) => hterm_ne j
  have htail_ne : ENNReal.ofReal (dyadicGaussianWeight κ L₀ N) *
      X.splitStoppingChargeMeasureGen y α β univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hR := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (ENNReal.add_ne_top.mpr ⟨hsum_ne, htail_ne⟩)
  refine ((ENNReal.ofReal_le_iff_le_toReal hR).mp (hmain.trans hlin)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_add hsum_ne htail_ne,
    ENNReal.toReal_sum fun j _ => hterm_ne j]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb _)]
  rfl

end RicciFlow.Bamler.Structure
