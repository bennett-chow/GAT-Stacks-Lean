/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.MixedPowerTranspose

/-!
# Native ddC of the cutoff-energy test

The original gradient test has ddC equal to the negative curvature square.
This gives the exact potential-weighted formula used in the capacity limit.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.MixedPowerTranspose
open scoped Manifold ContDiff
namespace ComplexManifold.CutoffEnergyDdc
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold

/-- The original df wedge dC f test has ddC equal to minus the ddC f square. -/
theorem formDdc_cutoff_energy (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    formDdc jPullbackSmooth (differentialWedge f (manifoldDc J f f.contMDiff)) =
      -wedge (manifoldDdc J f f.contMDiff) (manifoldDdc J f f.contMDiff) := by
  let df := exteriorDerivative (ofFunction f f.contMDiff)
  let dc := manifoldDc J f f.contMDiff
  let D := manifoldDdc J f f.contMDiff
  have he : differentialWedge f dc = wedge df dc := by
    change castForm (by omega : 1 + 1 = 1 + 1) (wedge df dc) = wedge df dc
    exact castForm_rfl _
  have hdf : exteriorDerivative df = 0 := exteriorDerivative_sq _
  have hD : exteriorDerivative D = 0 := exteriorDerivative_sq _
  have hjdf : jPullback jPullbackSmooth df = (-2 : ℝ) • dc := by
    dsimp only [dc]
    rw [manifoldDc_eq_smul_jPullback jPullbackSmooth, smul_smul]
    norm_num [df]
  have hjdc : jPullback jPullbackSmooth dc = (1 / 2 : ℝ) • df := by
    dsimp only [dc]
    rw [manifoldDc_eq_smul_jPullback jPullbackSmooth,
      jPullback_smul, jPullback_jPullback, smul_smul]
    norm_num [df]
  have hswap : wedge dc df = -wedge df dc := by
    have h := wedge_comm dc df
    change wedge dc df = castForm (by omega : 1 + 1 = 1 + 1)
      ((-1 : ℝ) ^ (1 * 1) • wedge df dc) at h
    simpa only [castForm_rfl, mul_one, pow_one, neg_one_smul] using h
  have hj : jPullback jPullbackSmooth (wedge df dc) = wedge df dc := by
    rw [jPullback_wedge, hjdf, hjdc, smul_wedge, wedge_smul, smul_smul, hswap]
    norm_num
  have hd : exteriorDerivative (wedge df dc) = -wedge df D := by
    have h := exteriorDerivative_wedge df dc
    change castForm (by omega : (1 + 1) + 1 = 1 + (1 + 1))
      (exteriorDerivative (wedge df dc)) =
      castForm (by omega : (1 + 1) + 1 = 1 + (1 + 1))
        (wedge (exteriorDerivative df) dc) + (-1 : ℝ) ^ 1 • wedge df D at h
    simpa only [castForm_rfl, hdf, form_zero_wedge, zero_add, pow_one,
      neg_one_smul] using h
  have hdc : formDc jPullbackSmooth (wedge df dc) = -wedge dc D := by
    unfold formDc
    rw [hj, hd, jPullback_neg, jPullback_wedge, hjdf,
      jPullback_manifoldDdc jPullbackSmooth, smul_wedge]
    norm_num [smul_smul, D]
  have hdd : exteriorDerivative (wedge dc D) = wedge D D := by
    have h := exteriorDerivative_wedge dc D
    change castForm (by omega : (1 + 2) + 1 = 1 + (2 + 1))
      (exteriorDerivative (wedge dc D)) =
      castForm (by omega : (1 + 1) + 2 = 1 + (2 + 1))
        (wedge D D) + (-1 : ℝ) ^ 1 • wedge dc (exteriorDerivative D) at h
    simpa only [castForm_rfl, hD, form_wedge_zero, smul_zero, add_zero] using h
  rw [he]
  unfold formDdc
  rw [hdc]
  change exteriorDerivative ((-1 : ℝ) • wedge dc D) = _
  rw [exteriorDerivative_smul, hdd, neg_one_smul]

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M]

/-- The exact original energy-test power difference, including the negative
curvature-square term after transferring ddC to the cutoff test. -/
theorem topIntegral_energy_pow_sub {n k : ℕ} (hdeg : 2 * (k + 1) + 2 = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (S W B : Form E M 2) (hS : IsClosedReal11 S) (hW : IsClosedReal11 W)
    (ε : ℝ) (u f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hSW : S - W = ε • B + manifoldDdc J u u.contMDiff)
    (hf : IsTestForm (differentialWedge f (manifoldDc J f f.contMDiff))) :
    topIntegral b (castForm hdeg
      (wedge (formWedgePow S (k + 1) - formWedgePow W (k + 1))
        (differentialWedge f (manifoldDc J f f.contMDiff)))) =
    ε * topIntegral b (castForm (by omega)
      (wedge B (wedge (differentialWedge f (manifoldDc J f f.contMDiff))
        (mixedPowerSum S W k)))) -
    topIntegral b (u • castForm (by omega)
      (wedge (wedge (manifoldDdc J f f.contMDiff) (manifoldDdc J f f.contMDiff))
        (mixedPowerSum S W k))) := by
  rw [topIntegral_pow_sub hdeg b S W B hS hW ε u hSW _ hf, formDdc_cutoff_energy]
  change _ + topIntegral b (u • castForm _ (wedge ((-1 : ℝ) •
    wedge (manifoldDdc J f f.contMDiff) (manifoldDdc J f f.contMDiff)) _)) = _
  have hn {q : ℕ} (A : Form E M q) : u • ((-1 : ℝ) • A) = (-1 : ℝ) • (u • A) := by
    apply ContMDiffSection.ext
    intro x
    change (u x) • ((-1 : ℝ) • A x) = (-1 : ℝ) • ((u x) • A x)
    exact smul_comm _ _ _
  rw [smul_wedge, castForm_smul, hn, topIntegral_smul]
  ring

end ComplexManifold.CutoffEnergyDdc
