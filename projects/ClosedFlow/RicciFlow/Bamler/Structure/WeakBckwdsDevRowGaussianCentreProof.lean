/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarPotentialLowerProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreW1Proof
import RicciFlow.Bamler.Kernel.NashGaussian
import RicciFlow.Bamler.Variance.GaussianTail
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The Gaussian centre of the pole kernel on the rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7249–7251; Bamler I, arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian` (`eq_Gaussian_HK_bound_1`
with `ε = 1`) and `Prop_Var_location`.

Target: `WeakBckwdsDevRowGaussianCentreStatement` (child 2 of `FarPotentialLower`,
`WeakBckwdsDevNoExpansionFarPotentialLowerProof.lean`), proved here with no new hypothesis.

* `ClosedUnitRicciSource.rowGaussianCentre`: on one row with kernel slab starting at least `2`
  before the slice `s`, `τ = T - s ∈ [1, 2]`, an `H_n`-centre `c` of `ν_{x, T; s}` satisfies
  `h(c) ≤ ∫ h dν + √(2 H_n)` for `1`-Lipschitz `h`, and
  `(4/9) d_s(w, c)² - 8 B ≤ 4τ (f(w) - 𝒩(1))` with `B = rowGaussianCentreLoss n`.
  Route: the maximum principle gives `R ≥ -n/(2τ)` at `s` and `R ≥ -n/2` at `T - 2`; the
  Gaussian upper bound at the centre (coefficient `gaussianKernelBound n (-n/2) 1`) and the
  two-scale Nash comparison `𝒩(τ) ≥ 𝒩(2) ≥ 𝒩(1) - (n/2) log 4`.
* `weakBckwdsDevRowGaussianCentre`: the statement, with
  `C₂ = max (9/4) (max (8 B) √(2 H_n))`, once `Dᵢ ≥ 4`.
* `weakBckwdsDevNoExpansionFarPotentialLower_of_concentration`: `FarPotentialLower` now rests on
  child 1 `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The additive loss of the row Gaussian potential bound:
`log G + (n/2) log 4π + (n/2) log 4`, `G = gaussianKernelBound n (-n/2) 1`. -/
def rowGaussianCentreLoss (n : ℕ) : ℝ :=
  Real.log (gaussianKernelBound n (-(n : ℝ) / 2) 1) + (n : ℝ) / 2 * Real.log (4 * Real.pi) +
    (n : ℝ) / 2 * Real.log 4

theorem rowGaussianCentreLoss_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ rowGaussianCentreLoss n := by
  have h1 := Real.log_pos (one_lt_gaussianKernelBound hn (-(n : ℝ) / 2) 1)
  have h2 : 0 ≤ Real.log (4 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have h3 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold rowGaussianCentreLoss
  have := mul_nonneg (div_nonneg hn' zero_le_two) h2
  have := mul_nonneg (div_nonneg hn' zero_le_two) h3
  linarith

private theorem log_gaussian_eq {G τ r a₁ a₂ : ℝ} (hG : 0 < G) (hτ : 0 < τ) :
    Real.log (G * τ ^ r * Real.exp a₁ * Real.exp a₂) =
      Real.log G + r * Real.log τ + a₁ + a₂ := by
  have h1 : 0 < G * τ ^ r := mul_pos hG (Real.rpow_pos_of_pos hτ _)
  rw [Real.log_mul (mul_pos h1 (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_mul hG.ne' (Real.rpow_pos_of_pos hτ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hτ]

/-- **One row: an `H_n`-centre with the centre clause and the Gaussian potential bound.** -/
theorem ClosedUnitRicciSource.rowGaussianCentre (X : ClosedUnitRicciSource.{u} E)
    (hn : 0 < Module.finrank ℝ E) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {s : ℝ} (has : X.kernelStart ≤ s - 2) (hτ : X.time - s ∈ Icc (1 : ℝ) 2) :
    ∃ c : X.data.M,
      (∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
        h c ≤ ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel
          X.time X.data.basepoint s) + Real.sqrt (Hn (Module.finrank ℝ E) * 2)) ∧
      ∀ w : X.data.M,
        4 / 9 * weakBckwdsDevDist X s w c ^ 2 -
            8 * rowGaussianCentreLoss (Module.finrank ℝ E) ≤
          4 * (X.time - s) *
            (kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint w -
              X.entropy) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hNpos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hτ0 : 0 < X.time - s := by linarith [hτ.1]
  have hst : s < X.time := by linarith [hτ.1]
  have has' : X.kernelStart ≤ s := by linarith
  have hS := X.data.isSolution
  have hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have : Nonempty X.data.M := ⟨X.data.basepoint⟩
  obtain ⟨c, hc⟩ := X.exists_isHnCenter_of_regular hn hJ has' hst.le X.data.basepoint
  refine ⟨c, ?_, ?_⟩
  · -- the centre clause: `h(c) - ∫ h dν ≤ ∫ d_s(c, ·) dν ≤ √(H_n τ)`
    intro h hh
    let _ : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
    have := X.isKernel.isProbabilityMeasure_conjugate has' hst.le le_rfl X.data.basepoint
    set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
    have hLip : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact hh a b
    have hint : Integrable h ν :=
      hLip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcd : Continuous (fun w => dist c w) := continuous_const.dist continuous_id
    have hid : Integrable (fun w => dist c w) ν :=
      hcd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmean : ∫ w, dist c w ∂ν ≤ Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) :=
      IsHnCenter.mean_distance_le X.isKernel has' le_rfl hc
    have hmean' : Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) ≤
        Real.sqrt (Hn (Module.finrank ℝ E) * 2) := by
      apply Real.sqrt_le_sqrt
      have := (Hn_pos (Module.finrank ℝ E)).le
      nlinarith [hτ.2]
    have hlow : ∫ w, (h c - dist c w) ∂ν ≤ ∫ w, h w ∂ν :=
      integral_mono ((integrable_const _).sub hid) hint fun w => by
        have h1 : |h c - h w| ≤ dist c w := hh c w
        have h2 := le_abs_self (h c - h w)
        change h c - dist c w ≤ h w
        linarith
    rw [integral_sub (integrable_const _) hid, integral_const] at hlow
    simp only [probReal_univ, smul_eq_mul, one_mul] at hlow
    linarith
  · intro w
    -- the scalar lower bounds from the maximum principle
    have hRs : ∀ y, -(Module.finrank ℝ E : ℝ) / (2 * (X.time - s)) ≤
        metricScalarAt (X.data.S.family.metric s) y := by
      intro y
      have h := scalar_lower_bound_from_earlier_slice X.data.S hS (a := X.kernelStart) (t := s)
        (by linarith) (fun q hq => hcarrier ⟨hq.1, by linarith [hq.2]⟩)
        (fun q hq => hflow ⟨hq.1, by linarith [hq.2]⟩) y
      refine le_trans ?_ h.le
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hNpos.le (by linarith) (by linarith [hτ.2])
    have hR2 : ∀ y, -(Module.finrank ℝ E : ℝ) / 2 ≤ X.data.S.scalar (X.time - 2) y := by
      intro y
      have h := scalar_lower_bound_from_earlier_slice X.data.S hS (a := X.kernelStart)
        (t := X.time - 2) (by linarith [hτ.2])
        (fun q hq => hcarrier ⟨hq.1, by linarith [hq.2]⟩)
        (fun q hq => hflow ⟨hq.1, by linarith [hq.2]⟩) y
      refine le_trans ?_ h.le
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith [hτ.1])
    -- the Gaussian upper bound at the centre
    have hG := (kernel_gaussian_bounds X.data.S hS X.isKernel hg hflow hcarrier has' hst le_rfl hn
      (-(Module.finrank ℝ E : ℝ) / (2 * (X.time - s))) hRs one_pos X.data.basepoint).1 c hc w
    have hRτ : -(Module.finrank ℝ E : ℝ) / (2 * (X.time - s)) * (X.time - s) =
        -(Module.finrank ℝ E : ℝ) / 2 := by
      field_simp
    rw [hRτ] at hG
    have hGpos := gaussianKernelBound_pos hn (-(Module.finrank ℝ E : ℝ) / 2) 1
    have hK0 := X.isKernel.positive s X.time has' hst le_rfl X.data.basepoint w
    have hlog := Real.log_le_log hK0 hG
    rw [log_gaussian_eq hGpos hτ0] at hlog
    -- the two-scale Nash comparison: `𝒩(τ) ≥ 𝒩(2) ≥ 𝒩(1) - (n/2) log 4`
    have h12 := pointedNashEntropy_two_scale X.data.S hS X.isKernel hg le_rfl hflow hcarrier hn
      one_pos (by norm_num : (1 : ℝ) ≤ 2) (by linarith [hτ.1]) X.data.basepoint hR2
    have hτ2 := pointedNashEntropy_two_scale X.data.S hS X.isKernel hg le_rfl hflow hcarrier hn
      hτ0 hτ.2 (by linarith [hτ.1]) X.data.basepoint hR2
    have hQ : (2 : ℝ) / 1 * (1 - 2 * (-(Module.finrank ℝ E : ℝ) / 2) /
        (Module.finrank ℝ E : ℝ) * (2 - 1)) = 4 := by
      field_simp
      ring
    rw [hQ] at h12
    simp only [sub_sub_cancel] at hτ2
    have hW1 := h12.2.1
    have hW2 := hτ2.2.2
    -- the distance, symmetric
    have hsym : weakBckwdsDevDist X s w c =
        (riemannianEDistOf (X.data.S.family.metric s) c w).toReal := by
      let _ : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
      exact dist_comm w c
    have hpot : kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint w =
        -Real.log (X.kernel X.data.basepoint X.time w s) -
          (Module.finrank ℝ E : ℝ) / 2 * (Real.log (4 * Real.pi) + Real.log (X.time - s)) := by
      rw [kernelPotential, Real.log_mul (by positivity) hτ0.ne']
    have hent : X.entropy = pointedNashEntropy X.data.S.family.metric X.kernel (X.time - 1)
        X.time X.data.basepoint := rfl
    rw [hpot, hent, hsym]
    set d := (riemannianEDistOf (X.data.S.family.metric s) c w).toReal
    set B := rowGaussianCentreLoss (Module.finrank ℝ E) with hBdef
    have hB : 0 ≤ B := rowGaussianCentreLoss_nonneg hn
    have hBeq : B = Real.log (gaussianKernelBound (Module.finrank ℝ E)
        (-(Module.finrank ℝ E : ℝ) / 2) 1) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log 4 := rfl
    have hfW : d ^ 2 / ((8 + 1) * (X.time - s)) - B ≤
        -Real.log (X.kernel X.data.basepoint X.time w s) -
          (Module.finrank ℝ E : ℝ) / 2 * (Real.log (4 * Real.pi) + Real.log (X.time - s)) -
          pointedNashEntropy X.data.S.family.metric X.kernel (X.time - 1) X.time
            X.data.basepoint := by
      have hneg : -d ^ 2 / ((8 + 1) * (X.time - s)) = -(d ^ 2 / ((8 + 1) * (X.time - s))) :=
        neg_div _ _
      rw [hneg] at hlog
      have hm : -((Module.finrank ℝ E : ℝ) / 2) * Real.log (X.time - s) =
          -((Module.finrank ℝ E : ℝ) / 2 * Real.log (X.time - s)) := by ring
      rw [hm] at hlog
      have hd : (Module.finrank ℝ E : ℝ) / 2 * (Real.log (4 * Real.pi) + Real.log (X.time - s)) =
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi) +
            (Module.finrank ℝ E : ℝ) / 2 * Real.log (X.time - s) := by ring
      rw [hd]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfW (by linarith : (0 : ℝ) ≤ 4 * (X.time - s))
    have hcancel : 4 * (X.time - s) * (d ^ 2 / ((8 + 1) * (X.time - s)) - B) =
        4 / 9 * d ^ 2 - 4 * (X.time - s) * B := by
      field_simp
      ring
    have hτB : 4 * (X.time - s) * B ≤ 8 * B := by nlinarith [hτ.2]
    linarith

/-- **`WeakBckwdsDevRowGaussianCentreStatement`, proved.** `C₂ = max (9/4) (max (8 B) √(2 H_n))`
with `B = rowGaussianCentreLoss n`; the rows qualify once `Dᵢ ≥ 4`. -/
theorem weakBckwdsDevRowGaussianCentre : WeakBckwdsDevRowGaussianCentreStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set B := rowGaussianCentreLoss (Module.finrank ℝ E)
  set C₂ := max (9 / 4 : ℝ) (max (8 * B) (Real.sqrt (Hn (Module.finrank ℝ E) * 2))) with hC₂
  have h94 : (9 / 4 : ℝ) ≤ C₂ := le_max_left _ _
  have h8B : 8 * B ≤ C₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hsq : Real.sqrt (Hn (Module.finrank ℝ E) * 2) ≤ C₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₂, by linarith, ?_⟩
  filter_upwards [hrows.window_tendsto.eventually_ge_atTop 4] with i hi
  have has : (X i).kernelStart ≤ t i - 2 := by
    have h1 := hrows.kernel_start i
    have h2 := (ht i).2
    linarith
  obtain ⟨c, hc, hpot⟩ := (X i).rowGaussianCentre hn (hrows.regular i) has (ht i)
  refine ⟨c, fun h hh => (hc h hh).trans (by linarith), fun w => ?_⟩
  have hw := hpot w
  have hC₂pos : 0 < C₂ := by linarith
  have hd : weakBckwdsDevDist (X i) (t i) w c ^ 2 / C₂ ≤
      4 / 9 * weakBckwdsDevDist (X i) (t i) w c ^ 2 := by
    rw [div_le_iff₀ hC₂pos]
    nlinarith [mul_nonneg (sq_nonneg (weakBckwdsDevDist (X i) (t i) w c)) (sub_nonneg.2 h94)]
  linarith

/-- **`WeakBckwdsDevNoExpansionFarPotentialLowerStatement` over the concentration child only.** -/
theorem weakBckwdsDevNoExpansionFarPotentialLower_of_concentration
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarPotentialLowerStatement.{u} E :=
  weakBckwdsDevNoExpansionFarPotentialLower_of_children hconc weakBckwdsDevRowGaussianCentre

end RicciFlow.Bamler.Structure
