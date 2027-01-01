/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSublevelCenterDistance
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Geometry.Metric.DiracMoment

/-! # Actual first-distance moment at each retained potential point

The original unit tests produce the reference transport needed for
inheriting shifted strong coordinates, with no supplied center or W1 bound.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Original entropy, staticity and the actual potential cutoff bound the
first distance moment of the original conjugate measure from the retained
point. All constants precede the row and both universes are independent. -/
theorem ClosedUnitRicciSource.integral_distance_le_at_potential_sublevel
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)) :
    (∫ x, (riemannianEDistOf (X.data.S.base.metric t) q x).toReal
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      potentialSublevelCenterDistance A F + Real.sqrt (2 * Hn 4) := by
  let g := X.data.S.base.metric
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hat : X.kernelStart ≤ t := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv, ht.1]
  obtain ⟨z, hz, hdist⟩ := X.exists_isHnCenter_near_potential_sublevel hdim A F
    htime hδ ha hJ hN hstatic ht q hq
  let μ := conjugateKernelProbability g X.kernel hK hat hz.1 le_rfl X.data.basepoint
  have htri := riemannianWassersteinOne_toReal_triangle (g t)
    (Measure.dirac q).toProbabilityMeasure (Measure.dirac z).toProbabilityMeasure μ
  rw [riemannianWassersteinOne_dirac_dirac,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  have hcenter := hz.wassersteinOne_dirac_le hK hat le_rfl
  have hroot : Real.sqrt (Hn (Module.finrank ℝ E) * (0 - t)) ≤
      Real.sqrt (2 * Hn 4) := by
    apply Real.sqrt_le_sqrt
    rw [hdim]
    have hh := mul_le_mul_of_nonneg_left
      (show 0 - t ≤ 2 by linarith only [ht.1]) (Hn_pos 4).le
    simpa only [mul_comm] using hh
  have hdist' : (riemannianEDistOf (g t) q z).toReal ≤
      potentialSublevelCenterDistance A F := by
    rw [riemannianEDistOf_comm]
    exact hdist
  exact htri.trans (add_le_add hdist' (hcenter.trans hroot))
end RicciFlow.Bamler.Structure
