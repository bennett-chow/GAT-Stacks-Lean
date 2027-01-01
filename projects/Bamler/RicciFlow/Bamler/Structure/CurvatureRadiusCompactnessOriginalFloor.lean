/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalSupport
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLowerVolume
import RicciFlow.Bamler.MetricFlow.TerminalSupportPoint
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport

/-! # A uniform actual supported-ball floor from original Nash data

The explicit original noncollapsing constant gives the same floor for genuine
regular-slice balls of the full terminal support flow. The terminal point is
constructed from its supported probability and maps to the original pole.
Membership is in that actual flow's P-star region, including its terminal pole.
The constant precedes all strict-past centers, times, and spacetime witnesses.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩


private theorem exists_terminalSupportPoint {J : Set ℝ} (G : _root_.Bamler.MetricFlow J)
    {T : ℝ} (hT : IsGreatest J T) (x : G.Slice ⟨T, hT.1⟩) :
    ∃ qt : (_root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport
      (G.conjugateHeatKernelOfGreatest hT x)).flow.Slice ⟨T, hT.1⟩, qt.val = x := by
  let P := _root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport
    (G.conjugateHeatKernelOfGreatest hT x)
  obtain ⟨qt⟩ := P.nonempty_slice ⟨T, hT.1⟩
  exact ⟨qt, _root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport_terminal_val hT x qt⟩

/-- One explicit positive mass, derived from the original Nash anchor, bounds
all strict-past supported regular radius-R balls in the actual P-star region
whose original curvature radius exceeds R. The genuine terminal point is
constructed, its inclusion equals the original pole, and the radius is unchanged. -/
theorem exists_terminalPoint_sliceVolume_ball_ge_uniform_of_originalSupport
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    (T : D.carrier) (hT : IsGreatest D.carrier (T : ℝ))
    (A Tm δ : ℝ≥0) (hδ : 0 < δ)
    {a τ₀ R Y : ℝ} (hR : 0 < R) (hslab : Icc a (T : ℝ) ⊆ D.carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (pole : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T pole) :
    let ρ := min (R / (2 * n)) (Real.sqrt δ)
    let B := waitingTransportNashBudget n Y (A / NNReal.sqrt δ) (Tm / δ)
    let α := noncollapseVolumeConstant n * Real.exp (-B) * ρ ^ n
    let G := metricFlowOfRicciFlowOn hD hf hK
    let F := (_root_.Bamler.MetricFlowPair.ofConjugateHeatFlowSupport
      (G.conjugateHeatKernelOfGreatest hT pole)).flow
    0 < α ∧ ∃ qt : F.Slice T, qt.val = pole ∧
      ∀ (hIn : D.carrier.Nontrivial)
        (hc : ∀ φ ψ : F.RegularChart,
          φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
        (q : F.regularPart), (q.val.time : ℝ) < T →
        q.val ∈ F.parabolicNeighborhood ⟨T, qt⟩ A Tm 0
          (hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩) →
        ENNReal.ofReal R < curvatureRadius S q.val.point.val q.val.time →
        ENNReal.ofReal α ≤ (F.regularPartSpacetime hD hIn hc).sliceVolume q.val.time
          ((F.regularPartSpacetime hD hIn hc).sliceBall q R) := by
  intro ρ B α G F
  obtain ⟨hα, hfloor⟩ := volume_ball_ge_uniform_of_original_parabolicNeighborhood
    S hD hreg hf hK T A Tm δ hδ hR hslab hwait hτ hpast pole hN
  obtain ⟨qt, hqt⟩ := exists_terminalSupportPoint G hT pole
  refine ⟨hα, qt, hqt, ?_⟩
  intro hIn hc q htime hmem hradius
  have hmem' :=
    (_root_.Bamler.MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
    (G.conjugateHeatKernelOfGreatest hT pole) ⟨T, qt⟩ q.val A Tm 0
    (hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩)).mp hmem
  rw [hqt] at hmem'
  rw [sliceVolume_ball_ricciFlowHeatKernelSupport hD hleft hf hK hT pole hIn hc q htime]
  simpa only [sliceVolume] using hfloor q.val.time q.val.point.val hmem' hradius

end RicciFlow.Bamler.Structure
