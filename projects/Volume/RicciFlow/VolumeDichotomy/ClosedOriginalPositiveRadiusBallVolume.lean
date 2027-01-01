/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.VolumeDichotomy.ClosedOriginalStandardModelChart
import RicciFlow.VolumeDichotomy.ClosedRadiusPoleCovers

/-! # Uniform ordinary volume at positive-radius points on the prescribed rows

Bamler I, Theorem 6.1 gives the volume in the physical metric at the pole
time. The terminal window fixes the entropy constant before choosing the row,
center, or test radius. This lower bound is used in the relative compactness
argument of Bamler III (arXiv source RF-30-arxiv-2.tex, Lem_tdrrm_h).
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Volume Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every late row has the same noncollapsing constant on the fixed terminal
window, down to every ball scale for which the stated curvature radius permits it. -/
theorem eventually_original_ball_volume_at_positive_radius (A : ℝ≥0) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∃ hb : h - (A ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
        ∀ x ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) A hb,
          ∀ r ∈ Ioc (0 : ℝ) ((A : ℝ) / 2),
            ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) < P.rowCurvatureRadius k x →
            c * r ^ Module.finrank ℝ E ≤ (sliceVolume (P.metric k) x.time).real
              (riemannianBallOf (P.metric k x.time) x.point.val r) := by
  obtain ⟨Y, _, lower⟩ := P.eventually_original_terminal_ball_nash_floor hA
  let c := noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-Y)
  refine ⟨c,mul_pos (noncollapseVolumeConstant_pos _) (Real.exp_pos _),?_⟩
  have depth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [lower, depth.eventually (eventually_ge_atTop (2 * (A : ℝ) ^ 2 - h))]
    with k hn deep
  obtain ⟨hb, floor⟩ := hn
  refine ⟨hb,?_⟩
  intro x hx r hr curvature
  let D := closedPoleSlab (P.depth k) h hh
  let sol := toSolutionOn (P.metric k) D
  have before : h - (A : ℝ) ^ 2 ≤ (x.time : ℝ) := by exact_mod_cast hx.1
  have upper : r ≤ (A : ℝ) := hr.2.trans (half_le_self A.coe_nonneg)
  have slab : Icc ((x.time : ℝ) - r ^ 2) x.time ⊆ D.carrier := by
    intro s hs
    refine ⟨?_,hs.2.trans x.time.property.2⟩
    change -((P.depth k : ℝ) + 1) ≤ s
    linarith [pow_le_pow_left₀ hr.1.le upper 2,hs.1]
  have regular : interior D.carrier ⊆ D.regular := by
    change interior (Icc _ _) ⊆ Ioo _ _
    rw [interior_Icc]
  exact volume_ball_ge_of_curvatureRadius_and_entropy_on_interval sol ordConnected_Icc regular
    (closed_original_native_ricciFlow hh _ _ (P.ricciFlow k))
    (closed_original_kernel_on_subset hh _ _ (P.ricciFlow k) (Subset.rfl : D.carrier ⊆ D.carrier))
    hr.1 le_rfl slab (Nat.pos_of_ne_zero (NeZero.ne _)) x.point.val curvature (floor x hx r hr)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
