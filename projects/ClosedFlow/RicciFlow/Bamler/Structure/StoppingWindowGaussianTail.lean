/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StoppingWindowGaussian
import RicciFlow.Bamler.Transport.ExteriorCenterDistance

/-! # Gaussian tails outside the actual original transport neighborhood

The geometric lower distance bound uses
only original-kernel contraction and the actual old-time Hn-center. It does
not assume transport containment or any ordinary curvature comparison.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
universe u uE
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The original stopping-window kernel has an exponentially small tail at
every exterior point of the actual admitted P-star neighborhood. The same
constant precedes the row, microscopic radius and outer factor L. -/
theorem exists_actual_stopping_window_gaussian_tail
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {c₀ α : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 4) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ} (_ht : t ∈ Icc (-2 : ℝ) (-1))
        (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10)),
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ (L : ℝ) (hL : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ L),
      X.kernelStart ≤ t - (L * ρ) ^ 2 →
      ∀ w : X.data.M, IsHnCenter X.data.S.base.metric X.kernel q t s w →
      ∀ z : X.data.M, (z, s) ∉ kernelParabolicNeighborhood X.isKernel (q, t)
        ⟨L * ρ, mul_nonneg (by linarith only [hL, Real.sqrt_nonneg (2 * Hn 4)]) hρ.1.le⟩
        ⟨(L * ρ) ^ 2, sq_nonneg _⟩ ⟨(L * ρ) ^ 2, sq_nonneg _⟩ →
      ρ ^ 4 * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ (1 - α) *
          Real.exp (-α * L ^ 2 / (144 * (1 - α / 2))) := by
  obtain ⟨hrate, C, hC, hgaussian⟩ :=
    exists_actual_stopping_window_gaussian_localization hdim A F hc₀ hα
  refine ⟨C, hC, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential L hL href w hw z hout
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have has : X.kernelStart ≤ s := by linarith only [ha4, ht.1, hage.2, hρsq]
  have hst : s < t := by nlinarith only [hage.1, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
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
  have hdimL : 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 ≤ L := by
    simpa only [hdim] using hL
  have hdist := distance_center_ge_half_radius_of_not_mem_kernelParabolicNeighborhood
    X.isKernel hg hSR hρ.1 hdimL has hst htb hage.2 href q w z hw hout
  let d := (riemannianEDistOf (X.data.S.base.metric s) w z).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := by linarith only [hL, Real.sqrt_nonneg (2 * Hn 4)]
  have hsq := (sq_le_sq₀ (div_nonneg (mul_nonneg hL0 hρ.1.le) (by norm_num)) hd0).mpr hdist
  have hratio : L ^ 2 / 4 ≤ d ^ 2 / ρ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ.1)).mpr
    nlinarith only [hsq]
  have hexp : Real.exp (-stoppingWindowGaussianDecayRate α * d ^ 2 / ρ ^ 2) ≤
      Real.exp (-α * L ^ 2 / (144 * (1 - α / 2))) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hratio (neg_nonpos.mpr hrate.le)
    calc
      _ = -stoppingWindowGaussianDecayRate α * (d ^ 2 / ρ ^ 2) := by ring
      _ ≤ -stoppingWindowGaussianDecayRate α * (L ^ 2 / 4) := hh
      _ = _ := by
        have hn : (1 - α / 2) ≠ 0 := ne_of_gt (by linarith only [hα.2])
        dsimp only [stoppingWindowGaussianDecayRate]
        field_simp [hn]
        ring
  have hk0 : 0 ≤ X.kernel X.data.basepoint 0 z s := by
    have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl X.data.basepoint z).le
    simpa only [htime] using hh
  exact (hgaussian X htime hδ ha hJ hN hstatic ht hρ hage q hpotential w hw z).trans
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (Real.rpow_nonneg hk0 _)))

end RicciFlow.Bamler.Structure
