/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartCoordinateRadiusPhase
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCoordinatePhaseApproximation
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedProductChart
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricChart
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRadiusPhaseBudget

/-! # The original native radius phase on an actual normalized coordinate patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The two actual coordinate distortion estimates of size two give the
28/r² local phase budget for the original radius. No local phase bound or
smooth cutoff is assumed. The patch geometry precedes smoothing accuracy. -/
theorem original_chart_normalized_phase_approximation_on_patch
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (p : K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier)
    (W : TopologicalSpace.Opens K.lim.Carrier) (U : TopologicalSpace.Opens W)
    (compact : IsCompact (closure (U : Set W)))
    {a b : ℝ} (ab : a ≤ b) (band : Icc a b ⊆ interior K.lim.times)
    {r : ℝ} (positive : 0 < r) (small : r ≤ 1) :
    let V := EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
    let Φ := normalizedProductPartialChart K.lim.toRegularPartChart.interiorTimeDomain
      (K.lim.metric p.1) p.1 p.2
    let R (q : K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier) :=
      P.originalAncientChartRadius σ K q.1 q.2
    let G := K.lim.toRegularPartChart.characteristicProductMetric 1 (by norm_num)
    ∀ (S : Set V) (ψ : V → U),
      (∀ t : Icc a b, ∀ x ∈ S, ∀ y ∈ S,
        riemannianEDistOf (((K.lim.metric t).restrictOpen W).restrictOpen U) (ψ x) (ψ y) ≤
          (2 : ℝ≥0∞)*edist x y) →
      ∀ (B : Set (K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier)),
      IsOpen B → B ⊆ Φ.source →
      MapsTo Φ B (Icc a b ×ˢ S) →
      (∀ q ∈ B, (ψ (Φ q).2).val.val = q.2) →
      (∀ q ∈ B, ∀ v : TangentSpace ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) q,
        ‖(mfderiv ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) 𝓘(ℝ, ℝ × V) Φ q v : ℝ × V)‖ ≤
          2*Real.sqrt (G.inner q v v)) →
      ∀ δ : ℝ, 0 < δ → ∃ u : (K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier) → ℝ,
        ContMDiffOn ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ u B ∧
        (∀ q ∈ B, |u q - characteristicRadiusPhase r (R q)| ≤ δ) ∧
        ∀ q ∈ B, ∀ v : TangentSpace ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) q,
          |mvfderiv ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) u q v| ≤
            (28/r^2)*Real.sqrt (G.inner q v v) := by
  intro V Φ R G S ψ distance B openB sourceB imageB sameSpace forward δ hδ
  let α : ℝ≥0 := ⟨4/(3*r),by positivity⟩
  let β : ℝ≥0 := ⟨2*((Module.finrank ℝ E : ℝ)^2+1)/(3*r^2),by positivity⟩
  let radius (z : ℝ × V) := P.originalAncientChartRadius σ K z.1 (ψ z.2).val.val
  have phase : LipschitzOnWith (α*2+β)
      (fun z => characteristicRadiusPhase r (radius z)) (Icc a b ×ˢ S) :=
    P.original_chart_coordinate_radius_phase_lipschitz full conc σ mono K W U compact
      ab band positive S ψ 2 distance
  have same : ∀ q ∈ B, radius (Φ q) = R q := by
    intro q hq
    have clock := congrArg Prod.fst (normalizedProductPartialChart_apply
      K.lim.toRegularPartChart.interiorTimeDomain (K.lim.metric p.1) p.1 p.2 q)
    change (Φ q).1 = (q.1 : ℝ) at clock
    change P.originalAncientChartRadius σ K (Φ q).1 (ψ (Φ q).2).val.val = _
    rw [clock, sameSpace q hq]
  obtain ⟨u,smooth,error,derivative⟩ := exists_radius_phase_approximation_in_coordinates
    G R r B openB (Icc a b ×ˢ S) Φ (Φ.contMDiffOn_toFun.mono sourceB)
      imageB radius same (α*2+β) 2 phase forward hδ
  refine ⟨u,smooth,error,?_⟩
  have budget : ((α*2+β : ℝ≥0) : ℝ)*2 ≤ 28/r^2 := by
    change (4/(3*r)*2 + 2*((Module.finrank ℝ E : ℝ)^2+1)/(3*r^2))*2 ≤ 28/r^2
    rw [hdim]
    calc
      _ = 2*(2*(4/(3*r)) + 2*((4 : ℝ)^2+1)/(3*r^2)) := by ring
      _ ≤ 28/r^2 := normalized_joint_radius_phase_budget_four small
  intro q hq v
  exact (derivative q hq v).trans
    (mul_le_mul_of_nonneg_right budget (Real.sqrt_nonneg _))
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
