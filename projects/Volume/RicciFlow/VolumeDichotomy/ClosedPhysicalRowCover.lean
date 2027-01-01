/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.VolumeDichotomy.ClosedRadiusPoleCovers

/-! # Original physical covers imply covers of the same closed rows -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The physical point of the singleton terminal row is the original pole. -/
theorem terminalRow_original_point (n : ℕ) : (P.terminalRow n).point.val = P.pole n := by
  let F := P.originalFlow n
  let t : Icc (-((P.depth n : ℝ) + 1)) h := ⟨h, (P.rowGreatest n).1⟩
  let : MetricSpace (F.Slice t) := F.metric t
  let : MeasurableSpace (F.Slice t) := F.measurableSpace t
  let μ := F.conjugateHeatKernelOfGreatest (P.rowGreatest n) (P.pole n)
  have hx : (P.terminalRow n).point.val ∈ (μ.probability t : Measure (F.Slice t)).support :=
    (P.terminalRow n).point.property
  let p : F.Slice t := P.pole n
  have mass : (μ.probability t : Measure (F.Slice t)) = Measure.dirac p :=
    F.conjugateHeatKernelOfGreatest_probability_self (P.rowGreatest n) (P.pole n)
  rw [mass, F.support_dirac_slice t p] at hx
  exact hx

/-- Source time intervals eventually provide any fixed real backward buffer,
uniformly over points whose times lie above the given lower time. -/
theorem eventually_row_buffer (b : ℝ) (R : ℝ≥0) :
    ∀ᶠ n in atTop, ∀ w : (P.poleRows (some n)).flow.SpaceTime, b ≤ w.time →
      (w.time : ℝ)-(R^2 : ℝ≥0) ∈ (P.poleRows (some n)).times := by
  have hh' := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto).eventually
    (eventually_ge_atTop ((R^2 : ℝ≥0)-b : ℝ))
  filter_upwards [hh'] with n hn w hw
  change ((R^2 : ℝ≥0) : ℝ)-b ≤ (P.depth n : ℝ) at hn
  exact ⟨by change -((P.depth n : ℝ)+1) ≤ (w.time : ℝ)-(R^2 : ℝ≥0); linarith,
    (sub_le_self _ (NNReal.coe_nonneg _)).trans w.time.2.2⟩

/-- Converting a physical finite cover costs no centers. A ball centered
off kernel support, including at a different terminal point, contributes at
most one supported center. The radius is doubled once. -/
theorem exists_row_cover_of_physical_balls (n : ℕ)
    (D : Set (P.poleRows (some n)).flow.SpaceTime) (r : ℝ≥0)
    (hb : ∀ w ∈ D, (w.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ (P.poleRows (some n)).times)
    (C : Finset (N × ℝ))
    (hc : ∀ w ∈ D, ∃ c ∈ C, (w.point.val, (w.time : ℝ)) ∈
      kernelParabolicBall (P.originalKernel_on_slab n) c r) :
    ∃ B : Finset (P.poleRows (some n)).flow.SpaceTime, B.card ≤ C.card ∧
      D ⊆ ⋃ b ∈ B, (P.poleRows (some n)).flow.starBall b (2*r) := by
  classical
  let F := P.originalFlow n
  let μ := F.conjugateHeatKernelOfGreatest (P.rowGreatest n) (P.pole n)
  let C' := C.filter (fun c => c.2 ∈ (P.poleRows (some n)).times)
  let lift : C' → F.SpaceTime := fun c =>
    ⟨⟨c.val.2, (Finset.mem_filter.mp c.property).2⟩, c.val.1⟩
  obtain ⟨B, hB, _, hcov⟩ := exists_supported_cover_of_full_cover μ D r hb
    (C'.attach.image lift) (by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨c, hc', hh'⟩ := hc w hw
      have ht : c.2 ∈ (P.poleRows (some n)).times := ⟨hh'.choose.trans
        (sub_le_self _ (NNReal.coe_nonneg _)), hh'.choose_spec.choose⟩
      let c' : C' := ⟨c, Finset.mem_filter.mpr ⟨hc', ht⟩⟩
      exact mem_iUnion₂.mpr ⟨lift c', Finset.mem_image_of_mem lift (Finset.mem_attach C' c'),
        (P.original_mem_starBall_iff n (lift c') (supportCoverPoint μ w) r).mpr hh'⟩)
  refine ⟨B, hB.trans (Finset.card_image_le.trans ?_), hcov⟩
  simpa only [Finset.card_attach] using Finset.card_filter_le C
    (fun c : N × ℝ => c.2 ∈ (P.poleRows (some n)).times)

/-- The physical curvature radius before restriction to the pole support. -/
def physicalRadius (n : ℕ) (z : N × ℝ) : ℝ≥0∞ :=
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth n) h hh) :=
    {base := {metric := P.metric n}}
  curvatureRadius S z.1 z.2

/-- A physical cover of the bad-radius points inside the enlarged terminal
neighborhood gives exactly the original-row cover needed by the limit lemma.
The source radius r/16 accounts for recentering before the r/8 limit step. -/
theorem rowWindowCover_of_physical_low_radius (s : Iio h) (A r τ : ℝ≥0) (k : ℕ)
    (hc : let T : ℝ≥0 := ⟨h-s, sub_nonneg.mpr s.2.le⟩
      ∀ᶠ n in atTop, ∃ C : Finset (N × ℝ), C.card ≤ k ∧
        ∀ z ∈ kernelParabolicNeighborhood (P.originalKernel_on_slab n) (P.pole n, h)
            (A+1) (T+1) 0, P.physicalRadius n z ≤ τ →
          ∃ c ∈ C, z ∈ kernelParabolicBall (P.originalKernel_on_slab n) c (r/16)) :
    P.RowWindowCover s A r k (fun n => {z | P.rowCurvatureRadius n z ≤ τ}) := by
  let T : ℝ≥0 := ⟨h-s, sub_nonneg.mpr s.2.le⟩
  have hr : 2*(r/16) = r/8 := by ring
  filter_upwards [hc, P.eventually_row_buffer (h-(T+1 : ℝ≥0)) (2*(r/16))] with n hn hbuf
  let W := fun z : (P.poleRows (some n)).flow.SpaceTime =>
    ∃ hb : h-((T+1 : ℝ≥0) : ℝ) ∈ (P.poleRows (some n)).times, z ∈
      (P.poleRows (some n)).flow.parabolicNeighborhood (P.terminalRow n) (A+1) (T+1) 0 hb
  let D := {z | P.rowCurvatureRadius n z ≤ τ ∧ W z}
  obtain ⟨C, hcard, hcover⟩ := hn
  obtain ⟨B, hB, hcov⟩ := P.exists_row_cover_of_physical_balls n D (r/16) (by
    intro z hz
    obtain ⟨_, hz'⟩ := hz.2
    exact hbuf z hz'.choose) C (by
      intro z hz
      obtain ⟨hb, hm⟩ := hz.2
      have hphys := (P.supported_mem_kernelNeighborhood_iff n (P.terminalRow n) z (A+1)
        (T+1) 0 hb).mp hm
      rw [P.terminalRow_original_point n] at hphys
      exact hcover (z.point.val, (z.time : ℝ)) hphys hz.1)
  refine ⟨B, hB.trans hcard, ?_⟩
  intro z hz hb' hm
  obtain ⟨c, hc, ball⟩ := mem_iUnion₂.mp (hcov (show z ∈ D from ⟨hz, hb', hm⟩))
  exact ⟨c, hc, hr ▸ ball⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
