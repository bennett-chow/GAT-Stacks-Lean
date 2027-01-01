/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy
import RicciFlow.Bamler.Structure.OriginalMacroAdjointEnergy

/-! # An actual macro center close to every retained potential point

This exposes the geometric distance production used internally by the
checked entropy-cutoff estimate, retaining the same source and kernel.
It supplies the actual reference-transport input for inheriting strong
coordinates at the retained pole (Bamler III arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, `Cl_splitting_macr_scale`).
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The source-independent actual center distance at a fixed potential cutoff. -/
def potentialSublevelCenterDistance (A F : ℝ) : ℝ :=
  Real.sqrt (18 * max 1 (F + 4 * Real.log 2 + A + 10 +
    Real.log (gaussianKernelBound 4 (-2) 1) + 2 * Real.log (4 * Real.pi)))

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The original unit entropy/staticity and the actual potential cutoff
produce a genuine H4-center near the retained spatial point. -/
theorem ClosedUnitRicciSource.exists_isHnCenter_near_potential_sublevel
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M)
    (hy : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4)) :
    ∃ z : X.data.M, IsHnCenter X.data.S.base.metric X.kernel X.data.basepoint 0 t z ∧
      (riemannianEDistOf (X.data.S.base.metric t) z y).toReal ≤
        potentialSublevelCenterDistance A F := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let C := gaussianKernelBound 4 (-2) 1
  let Y := A + 10
  let L := F + 4 * Real.log 2
  let Z := F + 4 * Real.log 2 + A + 10 + Real.log C + 2 * Real.log (4 * Real.pi)
  let D := Real.sqrt (18 * max 1 Z)
  have hn : 0 < Module.finrank ℝ E := by omega
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at ha
    dsimp only [a]
    linarith only [ha, hinv]
  have hR (s : ℝ) (hs : s ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      -1 ≤ metricScalarAt (S.base.metric s) x := by
    have hband : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hNu (v : ℝ) (hv : v ∈ Icc (1 : ℝ) 3) :
      -Y ≤ pointedNashEntropy S.base.metric K (-v) 0 p := by
    have hh := X.entropy_lower_at_unit_past_age hdim A htime hδ ha hJ hN hstatic
      (show v ∈ Icc (1 : ℝ) δ⁻¹ from ⟨hv.1, hv.2.trans ((by norm_num : (3 : ℝ) ≤ 4).trans hinv)⟩)
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have hprod : 0 < v * (v + 1) / 2 := by positivity
    have hupper : v * (v + 1) / 2 ≤ 6 := by
      nlinarith only [hv.1, hv.2, mul_nonneg
        (sub_nonneg.mpr hv.2) (show 0 ≤ v + 4 by linarith only [hv.1])]
    have hlog := (Real.log_le_log hprod hupper).trans
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6))
    dsimp only [Y, S, K, p]
    linarith only [hh, hlog]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hτ : 0 < 0 - t := sub_pos.mpr ht0
  have hat : a ≤ t := by linarith only [ha4, ht.1]
  have hRmin : ∀ x, -2 / (0 - t) ≤ metricScalarAt (S.base.metric t) x := by
    intro x
    apply le_trans _ (hR t ⟨by linarith only [ht.1], ht.2⟩ x)
    apply (div_le_iff₀ hτ).mpr
    linarith only [ht.1]
  have hgau := (kernel_gaussian_bounds S X.data.isSolution hK hg hflow hcarrier hat ht0
    le_rfl hn (-2 / (0 - t)) hRmin (by norm_num : (0 : ℝ) < 1) p).1
  have hSR : ∀ r ∈ Ioo a 0, ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric r) x v v ≤
        deriv (fun q => (S.base.metric q).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hat ht0.le le_rfl p
  have hgaussian := hgau z hz y
  have hRparam : (-2 / (0 - t)) * (0 - t) = -2 := div_mul_cancel₀ _ hτ.ne'
  simp only [SolutionOn.family, hdim, Nat.cast_ofNat, hRparam,
    show (8 + 1 : ℝ) = 9 by norm_num] at hgaussian
  have hC : 0 < C := gaussianKernelBound_pos (by norm_num : 0 < 4) (-2) 1
  have hkpos := hK.positive t 0 hat ht0 le_rfl p y
  have hlog := Real.log_le_log hkpos hgaussian
  rw [Real.log_mul (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hτ _))
      (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hτ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hτ _).ne', Real.log_rpow hτ,
    Real.log_exp, Real.log_exp] at hlog
  have hcut := Real.log_le_log (div_pos (Real.exp_pos (-F / 4)) (by norm_num)) hy
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp, Real.log_exp] at hcut
  have hf : kernelPotential S.base.metric K t 0 p y ≤ L := by
    dsimp only [L]
    linarith only [hcut]
  unfold kernelPotential at hf
  rw [hdim] at hf
  rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne' hτ.ne'] at hf
  have hNt := hNu (-t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  simp only [neg_neg] at hNt
  have hdistquot : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 /
      (9 * (0 - t)) ≤ Z := by
    dsimp only [Z, C, L, Y] at hf hNt hlog ⊢
    norm_num only [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] at hf hlog
    simp only [neg_div] at hlog
    linarith only [hf, hlog, hNt]
  have hdistSq : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 ≤ 18 * max 1 Z := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 9) hτ)).mp hdistquot
    have hscale : 9 * (0 - t) ≤ 18 := by linarith only [ht.1]
    have hm : 0 ≤ max 1 Z := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
    have hh' := hh.trans ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Z)
      (mul_pos (by norm_num : (0 : ℝ) < 9) hτ).le).trans
      (mul_le_mul_of_nonneg_left hscale hm))
    simpa only [mul_comm] using hh'
  have hdist : (riemannianEDistOf (S.base.metric t) z y).toReal ≤ D :=
    Real.le_sqrt_of_sq_le hdistSq
  refine ⟨z, hz, ?_⟩
  simpa only [potentialSublevelCenterDistance, D, Z, C, L, Y] using hdist
end RicciFlow.Bamler.Structure
