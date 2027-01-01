/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasRadiusDistance
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalRadiusTime

/-! # Joint space and physical-time control of the selected original radius phase -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A prescribed precompact patch works at every time in the given band.
The spatial distance uses its actual time-dependent metric. The constants are uniform
over the patch, chart, time and comparison subsequence. -/
theorem original_chart_joint_radius_phase_bound
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) (U : Opens W) (compact : IsCompact (closure (U : Set W)))
    {a b : ℝ} (ab : a ≤ b) (band : Icc a b ⊆ interior K.lim.times)
    {r : ℝ} (rp : 0 < r) (s t : Icc a b) (x y : U) :
    let phase (q : ℝ) (z : U) := characteristicRadiusPhase r
      (P.originalAncientChartRadius σ K q z.val.val)
    edist (phase s x) (phase t y) ≤
      ENNReal.ofReal (4/(3*r)) *
        riemannianEDistOf (((K.lim.metric s).restrictOpen W).restrictOpen U) x y +
      ENNReal.ofReal ((2*((Module.finrank ℝ E : ℝ)^2+1))/(3*r^2) * |(t : ℝ)-s|) := by
  intro phase
  obtain ⟨R, identify, dist⟩ :=
    P.exists_original_atlas_radius_with_patch_distance_bound full conc σ mono (fun _ : Unit => K)
  have hs := band s.property
  obtain ⟨_, c, dom, _, _, localBound⟩ := dist () s hs W x.val
  let spatialBound (D : Opens K.lim.Carrier) : Prop := ∀ V : Opens D,
    IsCompact (closure (V : Set D)) → ∀ p q : V,
      P.originalAncientChartRadius σ K s p.val.val ≤ P.originalAncientChartRadius σ K s q.val.val +
        riemannianEDistOf (((K.lim.metric s).restrictOpen D).restrictOpen V) p q
  have physical : spatialBound c.domain := by
    intro V cp p q
    have bound := localBound V cp p q
    rw [identify () p.val.val _, identify () q.val.val _] at bound
    exact bound
  have fixed : spatialBound W := dom ▸ physical
  have space := characteristicRadiusPhase_spatial_modulus
    (fun z : U => P.originalAncientChartRadius σ K s z.val.val)
    (riemannianEDistOf (((K.lim.metric s).restrictOpen W).restrictOpen U))
    (riemannianEDistOf_comm _) (fixed U compact) rp x y
  have time := P.original_ancient_chart_radius_phase_time_modulus full conc σ K ab band
    y.val.val rp s t
  have temporal : edist (phase s y) (phase t y) ≤
      ENNReal.ofReal ((2*((Module.finrank ℝ E : ℝ)^2+1))/(3*r^2) * |(t : ℝ)-s|) := by
    rw [edist_comm, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal time
  exact (edist_triangle _ (phase s y) _).trans (add_le_add space temporal)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
