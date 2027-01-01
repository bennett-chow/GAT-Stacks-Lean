/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalStableSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedVaryingPoleRepresentative
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothRadiusExtraction
import RicciFlow.VolumeDichotomy.ClosedOriginalZeroRadiusSliceMass

/-! # A common original smooth locus of full mass for every earlier slice

Choose the stable subsequence before choosing a slice, a later pole, or a
representative. Outside the null zero-radius locus any original representative
has positive radius limsup. The resulting smoothness on a further extraction
then holds on the already selected sequence.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Reindex a fixed representative before testing its radius. All three
witness fields refer to the same selected physical points. -/
private theorem extracted_zero_radius_of_representative
    (full : Q.times = Iic h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (w : (closedLimitStrictPast Q full).SpaceTime) (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (eq : X none = closedPastOriginalPoint Q full w)
    (conv : P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    (zero : limsup (fun k => P.rowCurvatureRadius (σ k) (X (some (σ k)))) atTop = 0) :
    w ∈ (P.subsequence σ hσ.tendsto_atTop).originalZeroRadiusLocus full := by
  let rows k := closedPoleHeatPair hh (P.depth k) (P.metric k) (P.ricciFlow k) (P.pole k)
  obtain ⟨Y,terminal,hy,physical⟩ := original_selected_representative_on_varying_rows
    rows Q P.comparison σ hσ X conv
  refine ⟨Y,terminal.trans eq,hy,?_⟩
  let D := P.subsequence σ hσ.tendsto_atTop
  have same (i : ℕ) : D.rowCurvatureRadius i (Y (some i)) =
      P.rowCurvatureRadius (σ i) (X (some (σ i))) := by
    exact congrArg (P.rowCurvatureRadius (σ i)) (physical i)
  exact (congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext same)).trans zero

private theorem eventually_positive_row_subsequence (r : ℕ → ℝ≥0∞)
    (pos : 0 < limsup r atTop) :
    ∃ (κ : ℕ → ℕ), StrictMono κ ∧ ∃ l : ℝ, 0 < l ∧
      ∀ᶠ k in atTop, ENNReal.ofReal l ≤ r (κ k) := by
  obtain ⟨κ, hκ, hlim⟩ := (MapClusterPt.limsup (u := r) (f := atTop)).tendsto_subseq
  obtain ⟨l, _, hl, hlf⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  exact ⟨κ, hκ, l, ENNReal.ofReal_pos.mp hl,
    (hlim.eventually (Ioi_mem_nhds hlf)).mono fun _ hk => le_of_lt hk⟩

private theorem selected_smooth_on_extraction_off_zero_radius
    (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (s : Iio h) (y : (closedLimitStrictPast Q full).Slice s)
    (hy : (⟨s, y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∉
      (P.subsequence σ hσ.tendsto_atTop).originalZeroRadiusLocus full) :
    let z : (P.originalOpenPairs none).flow.SpaceTime :=
      ⟨⟨s, s.2, full.ge (mem_Iic.mpr (mem_Iio.mp s.property).le)⟩, y⟩
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ z ∈ P.originalSelectedSmoothLocus full conc (σ ∘ κ) := by
  intro z
  obtain ⟨X,eq,conv,_⟩ := P.exists_row_point_at_same_time conc (P.originalOpenPoint none z)
  let r k := P.rowCurvatureRadius (σ k) (X (some (σ k)))
  have positive : 0 < limsup r atTop := pos_iff_ne_zero.mpr fun zero =>
    hy (extracted_zero_radius_of_representative P full σ hσ ⟨s, y⟩ X eq conv zero)
  obtain ⟨κ,hκ,l,hl,bound⟩ := eventually_positive_row_subsequence r positive
  exact ⟨κ,hκ,P.original_selected_smooth_of_positive_original_subsequence full conc hpole z X
    eq conv (σ ∘ κ) (hσ.comp hκ) hl bound⟩

/-- On one selection of original closed rows, the distinguished measure and
every later transition kernel give full mass to the prescribed smooth locus at
every strictly earlier time. The later pole may lie at the terminal time. -/
theorem exists_original_stable_smooth_locus_full_mass_at_every_slice
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ),
      (∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
          P.originalSelectedSmoothLocus full conc σ) ∧
      ∀ s : Iio h,
        let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.property).le)⟩
        let smooth (y : Q.flow.Slice τ) :=
          (⟨⟨s, s.2, τ.2⟩, y⟩ : (P.originalOpenPairs none).flow.SpaceTime) ∈
            P.originalSelectedSmoothLocus full conc σ
        (∀ᵐ y ∂(Q.conjugate.probability τ : Measure (Q.flow.Slice τ)), smooth y) ∧
          ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t),
            ∀ᵐ y ∂Q.flow.kernel τ t hst.le x, smooth y := by
  intro conc
  obtain ⟨σ, hσ, stable⟩ := P.exists_original_subsequence_with_stable_smooth_locus full conc
  refine ⟨σ, hσ, stable, ?_⟩
  intro s τ smooth
  let D := P.subsequence σ hσ.tendsto_atTop
  let bad := {y : Q.flow.Slice τ |
    (⟨s, y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈ D.originalZeroRadiusLocus full}
  obtain ⟨null, kernels⟩ := D.original_zero_radius_slice_measure hdim full hpole hH h17 hthree s
  have good (y : Q.flow.Slice τ) (hy : y ∉ bad) : smooth y := by
    obtain ⟨κ,hκ,hit⟩ :=
      selected_smooth_on_extraction_off_zero_radius P full hpole conc σ hσ s y hy
    rw [stable κ hκ] at hit
    exact hit
  have hμ : ∀ᵐ y ∂(Q.conjugate.probability τ : Measure _), y ∉ bad :=
    measure_eq_zero_iff_ae_notMem.mp null
  refine ⟨hμ.mono good, ?_⟩
  intro t hst x
  have hν : ∀ᵐ y ∂Q.flow.kernel τ t hst.le x, y ∉ bad :=
    measure_eq_zero_iff_ae_notMem.mp (kernels t hst x)
  exact hν.mono good

/-- On one selection of original closed rows, the distinguished measure and
every later transition kernel give full mass to the prescribed smooth locus at
every strictly earlier time. The later pole may lie at the terminal time. -/
theorem exists_original_smooth_locus_full_mass_at_every_slice
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ),
      ∀ s : Iio h,
        let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.property).le)⟩
        let smooth (y : Q.flow.Slice τ) :=
          (⟨⟨s, s.2, τ.2⟩, y⟩ : (P.originalOpenPairs none).flow.SpaceTime) ∈
            P.originalSelectedSmoothLocus full conc σ
        (∀ᵐ y ∂(Q.conjugate.probability τ : Measure (Q.flow.Slice τ)), smooth y) ∧
          ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t),
            ∀ᵐ y ∂Q.flow.kernel τ t hst.le x, smooth y := by
  intro conc
  obtain ⟨σ, hσ, _, mass⟩ :=
    P.exists_original_stable_smooth_locus_full_mass_at_every_slice hdim full hpole hH h17 hthree
  exact ⟨σ, hσ, mass⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
