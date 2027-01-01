/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeBranch
import RicciFlow.Bamler.Structure.OriginalPstarProjectedBox

/-! # The projected fivefold box from the branch normalizer

At a retained pole, the strong normalized branch of the pole-shifted pair at
radius `5R` bounds the projected parameter volume of the fivefold P-star
ball by `C R^4 / det B_{5R}` in dimension four.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The branch normalizer at radius `5R` controls the projected box. -/
theorem ClosedUnitRicciSource.volume_projected_pstar_ball_le_of_branch
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ η : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512)) (hδη : δ ≤ η / 32)
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    {R : ℝ≥0} (hR : 0 < R) (hage : pstarBoxLag * (R : ℝ) ^ 2 ≤ 1 / 10)
    (hη : 0 < η) (hηsmall : η ≤ 25 / (2 * pstarBoxLag))
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel
      t η (5 * (R : ℝ)) q (poleShiftedCoordinates y t q)) B)
    (hv : IsStrongSplittingMap X.data.S.base.metric X.kernel t η (5 * (R : ℝ)) q
      (splittingLinearAction B (poleShiftedCoordinates y t q))) :
    (volume.prod (volume.prod volume))
      ((fun z : X.data.M × ℝ => (z.2, y 0 z.2 z.1, y 1 z.2 z.1)) ''
        kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
      ENNReal.ofReal (200 * (pstarCoordinateBoxConstant A F) ^ 2 * (R : ℝ) ^ 4 / B.det) := by
  have hlag := pstarBoxLag_ge
  have hR2 : (R : ℝ) ^ 2 ≤ 1 / 1000 := by
    have : 100 * (R : ℝ) ^ 2 ≤ pstarBoxLag * (R : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hlag (sq_nonneg _)
    linarith only [this, hage]
  have hinv : 32 * η⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδ.1 hδη
    rwa [inv_div, div_eq_mul_inv] at h
  have ha' : X.kernelStart ≤ -δ⁻¹ := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    exact hh
  have hη0 : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
  have hadmit : X.kernelStart ≤ splittingStart t η (5 * (R : ℝ)) := by
    simp only [splittingStart]
    have h25 : η⁻¹ * (5 * (R : ℝ)) ^ 2 ≤ η⁻¹ * (1 / 40) := by
      apply mul_le_mul_of_nonneg_left _ hη0
      nlinarith only [hR2]
    have hlarge : 2 ≤ 31 * η⁻¹ := by
      have h1 : η ≤ 1 / 8 := hηsmall.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hlag])
      have h2 := inv_anti₀ hη h1
      norm_num at h2
      linarith only [h2]
    linarith only [ha', hinv, h25, hlarge, ht.1]
  have hBl : B.IsLowerTriangular := hB.1
  exact X.volume_projected_pstar_ball_le_of_centered_strong_coordinates hdim A F htime hδ ha hJ
    hN hstatic y hy ht q hq hR hage hη hηsmall B hBl (hB.2.1 0) (hB.2.1 1) hadmit hv

end RicciFlow.Bamler.Structure
