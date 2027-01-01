/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.DuhamelInclusion
import RicciFlow.Analysis.Sobolev.HodgeInclusion

/-!
# The same Hodge evolution at lower Sobolev orders

Canonical inclusion of an actual strong Hodge evolution solves the actual
Hodge equation at every lower integer order. The time derivative and both
spatial representatives are identified with those of the included Duhamel
data. No independent solution is chosen in this descent.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A Hodge evolution at order `m` satisfies the Hodge equation at every
lower order `n` under the canonical inclusions of the initial datum and
forcing. This is an identity for the actual geometric Sobolev operators. -/
theorem hodge_sobolev_equation_of_inclusion
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {n m : ℕ} (hnm : n ≤ m) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : TensorHs g0 0 1 ((m : ℝ) + 2))
    (force : timeL2 (TensorHs g0 0 1 (m : ℝ)) T)
    (heq : (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (m : ℝ) hT u0 force) :
        ℝ → TensorHs g0 0 1 (m : ℝ)) =ᵐ[timeMeasure T]
      fun q => covariantPrincipalPartHs g0 (g q) 1 m
          (maximalRegularityDuhamelSolutionField (m : ℝ) hT u0 force q) +
        hodgeOneFormLowerOrderHs g0 (g q) m
          (maximalRegularityDuhamelSolutionFieldHa1 (m : ℝ) hT u0 force q)) :
    let u0L := tensorHsInclusion
      (by exact_mod_cast Nat.add_le_add_right hnm 2 : (n : ℝ) + 2 ≤ (m : ℝ) + 2) u0
    let forceL := (tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))).compLpL
      2 (timeMeasure T) force
    (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (n : ℝ) hT u0L forceL) :
        ℝ → TensorHs g0 0 1 (n : ℝ)) =ᵐ[timeMeasure T]
      fun q => covariantPrincipalPartHs g0 (g q) 1 n
          (maximalRegularityDuhamelSolutionField (n : ℝ) hT u0L forceL q) +
        hodgeOneFormLowerOrderHs g0 (g q) n
          (maximalRegularityDuhamelSolutionFieldHa1 (n : ℝ) hT u0L forceL q) := by
  intro u0L forceL
  have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  let J0 := tensorHsInclusion (g := g0) (r := 0) (s := 1) hnmR
  let J1 := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by linarith)
  let J2 := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by linarith)
  have hc := tensorResolventL2_isCompactOperator g0 0 1
  have hd := maximalRegularityDuhamelMap_deriv_compLpL_tensorHsInclusion hnmR hT hc u0 force
  have h2 := maximalRegularityDuhamelSolutionField_compLpL_tensorHsInclusion hnmR hT hc u0 force
  have h1 := duhamel_intermediate_field_compLpL_tensorHsInclusion hnmR hT hT1 u0 force
  have hdAE := J0.coeFn_compLpL (p := 2) (μ := timeMeasure T)
    (maximalRegularityDuhamelMap (m : ℝ) hT u0 force).deriv
  have h2AE := J2.coeFn_compLpL (p := 2) (μ := timeMeasure T)
    (maximalRegularityDuhamelSolutionField (m : ℝ) hT u0 force)
  have h1AE := J1.coeFn_compLpL (p := 2) (μ := timeMeasure T)
    (maximalRegularityDuhamelSolutionFieldHa1 (m : ℝ) hT u0 force)
  change J0.compLpL 2 (timeMeasure T) _ = _ at hd
  change J2.compLpL 2 (timeMeasure T) _ = _ at h2
  change J1.compLpL 2 (timeMeasure T) _ = _ at h1
  rw [hd] at hdAE
  rw [h2] at h2AE
  rw [h1] at h1AE
  filter_upwards [heq, hdAE, h2AE, h1AE] with q hq hdq h2q h1q
  change (maximalRegularityDuhamelMap (n : ℝ) hT u0L forceL).deriv q = _
  rw [hdq]
  change J0 (timeH1.timeDeriv _ T
    (maximalRegularityDuhamelMap (m : ℝ) hT u0 force) q) = _
  rw [hq, map_add]
  change tensorHsInclusion hnmR _ + tensorHsInclusion hnmR _ = _
  rw [tensorHsInclusion_covariantPrincipalPartHs g0 (g q) 1 hnm,
    tensorHsInclusion_hodgeOneFormLowerOrderHs g0 (g q) hnm, ← h2q, ← h1q]

end RicciFlow.Analysis.Heat
