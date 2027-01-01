/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy

/-! # The deep entropy input on cutoff-wise small slicing scales

Bamler III, arXiv:2009.03243v2, `Lem_almost_eucl_slice_loc` requires entropy
at age `ε⁻¹h²`. On the actual cutoff profile, `Cl_Y_prime_F` supplies age 1/10.
For `h ≤ sqrt(ε/10)` the required deeper entropy follows by the ORIGINAL
kernel's proved scale monotonicity. No deep-entropy supplier is assumed.

This is a cutoff-wise small-scale statement, not the stronger printed
all-tolerance oscillation constant `C₀(Y)`.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The fixed cutoff scale cap has exactly the age budget needed by local
slice geometry. It is chosen before the source row or the tested point. -/
theorem small_slicing_entropy_age_le {ε h : ℝ} (hε : 0 < ε) (hh : 0 ≤ h)
    (hcap : h ≤ Real.sqrt (ε / 10)) : ε⁻¹ * h ^ 2 ≤ 1 / 10 := by
  have hsq := (sq_le_sq₀ hh (Real.sqrt_nonneg (ε / 10))).mpr hcap
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hm := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hε.le)
  calc
    ε⁻¹ * h ^ 2 ≤ ε⁻¹ * (ε / 10) := hm
    _ = 1 / 10 := by field_simp [hε.ne']

/-- The actual potential cutoff gives the required deep entropy on every
small slicing scale. Both entropy rows use the original supplied kernel and
the SAME tested spatial point. -/
theorem ClosedUnitRicciSource.entropy_lower_at_small_slicing_scale
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M)
    (hy : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4))
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hage : ε⁻¹ * h ^ 2 ≤ 1 / 10) :
    -potentialSublevelEntropyBudget A F ≤ pointedNashEntropy X.data.S.base.metric X.kernel
      (t - ε⁻¹ * h ^ 2) t y := by
  have hNu := ClosedUnitRicciSource.entropy_lower_on_potential_sublevel
    hdim A F X htime hδ ha hJ hN hstatic ht y hy
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have htT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hage0 : 0 < ε⁻¹ * h ^ 2 := mul_pos (inv_pos.mpr hε) (sq_pos_of_pos hh)
  have hmaxage : (1 / 10 : ℝ) ≤ t - X.kernelStart := by
    linarith only [ht.1, ha4]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart t ⊆ X.domain.regular :=
    fun _ hs => hJ ⟨hs.1.le, hs.2.le.trans htT⟩
  have hcarrier : Icc X.kernelStart t ⊆ X.domain.carrier :=
    fun _ hs => X.domain.regular_subset (hJ ⟨hs.1, hs.2.trans htT⟩)
  have hanti := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution X.isKernel hg
    htT hflow hcarrier (by omega : 0 < Module.finrank ℝ E) y
  exact hNu.trans (hanti ⟨hage0, hage.trans hmaxage⟩ ⟨by norm_num, hmaxage⟩ hage)

end RicciFlow.Bamler.Structure
