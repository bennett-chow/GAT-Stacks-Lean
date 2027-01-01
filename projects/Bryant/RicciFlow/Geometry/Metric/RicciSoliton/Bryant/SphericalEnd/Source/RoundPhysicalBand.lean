/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMarkedBand
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalSheetMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalSheetCoverage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRegularSlice

/-! # Whole spherical bands in the physical closed blowup sequence -/
noncomputable section
open Set Filter Topology TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint.SphericalEnd
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v w
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- From coverage of a round slice by actual convergence charts, one obtains
one embedding of the whole spherical band and smooth convergence of its actual
physical metrics in logarithmic polar coordinates. A fixed finite family of
compact sets in the original regular charts contains every embedded point. -/
theorem exists_round_physical_band_with_inner_cores
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (ht : t ∈ (ofConjugateHeatFlowSupport μ).times) (ht₀ : t < 0)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, t ∈ interior (K i).lim.times)
    (e : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht₀⟩ (e x) (e y))
    (hcov : ∀ y, ∃ i p, e ((K i).lim.slice ⟨t, interior_subset (hK i)⟩ p) = y)
    {a b : ℝ} (hab : a < b) :
    ∃ (s : ℕ → Euc 4 → S.Space) (m : ℕ) (i : Fin m → ι)
      (L : ∀ j, Set (K (i j)).lim.Carrier), (∀ j, IsCompact (L j)) ∧
      (∀ᶠ n in atTop, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (s n) (roundBandOpen a b) ∧
        InjOn (s n) (roundBandOpen a b) ∧
        s n '' roundBandOpen a b ⊆ ⋃ j, B.chartPointAt (K (i j)) n (r n) '' L j) ∧
      MapCInfConvergenceOnCompacts (roundBandOpen a b)
        (fun n => pullbackMetricCoefficients (R.physicalMetricFamily (B.index (ρ n)) (r n)) (s n))
        (pullbackMetricCoefficients (cylinderSliceMetric ⟨t, ht₀⟩) roundPolarDiffeomorph.symm) ∧
      ∀ (E : ConvergenceChart (B.subsequencePairs ρ) C J) (hE : t ∈ interior E.lim.times)
        (Z : Set E.lim.Carrier), IsCompact Z → ∀ V : Opens (Euc 4),
        (V : Set (Euc 4)) ⊆ roundBandOpen a b →
        MapsTo (fun p => roundPolarMap (e (E.lim.slice ⟨t, interior_subset hE⟩ p))) Z V →
        ∀ᶠ n in atTop, B.chartPointAt E n (r n) '' Z ⊆ s n '' V := by
  classical
  let θ := roundPolarMap ∘ e
  let χ (i : ι) := e ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩
  let g := cylinderSliceMetric ⟨t, ht₀⟩
  have hacc : IsLeftAccumulationTime (Iic (0 : ℝ)) t :=
    isLeftAccumulationTime_Iic ht₀.le
  have hreg (i : ι) := regularChart_round_slice_of_leftAccumulation (K i).lim
    ⟨t, interior_subset (hK i)⟩ ht₀ hacc e he (Classical.arbitrary _)
  have hloc (i : ι) : IsLocalDiffeomorph (𝓡 (K i).lim.dim) (𝓡 4) ∞
      (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩) :=
    show IsLocalDiffeomorph (𝓡 (K i).lim.dim) (𝓡 4) ∞ (roundPolarMap ∘ χ i) from
      isLocalDiffeomorph_comp roundPolarMap_localDiffeomorph (hreg i).2.1
  have hc : closure (roundBandOpen a b : Set (Euc 4)) ⊆
      ⋃ i, range (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩) := by
    intro z hz
    have hz' := roundBandOpen_closure_subset_target a b hz
    obtain ⟨i, p, hp⟩ := hcov (roundPolarDiffeomorph.symm z)
    exact mem_iUnion.mpr ⟨i, p, (congrArg roundPolarMap hp).trans
      (roundPolarDiffeomorph.right_inv hz')⟩
  let : SimplyConnectedSpace (roundBandOpen a b) := roundBandOpen_simplyConnected hab
  let : LocallyPathConnectedSpace (roundBandOpen a b) :=
    (roundBandOpen a b).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨y⟩ : Nonempty RoundLink := ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩⟩
  let x₀ : roundBandOpen a b := ⟨roundPolarMap (y, c), ⟨(y, c), ⟨mem_univ _, hac, hcb⟩, rfl⟩⟩
  obtain ⟨G, m, i, T, U, d, hT, hcovT, _, s, hs, hcoord⟩ :=
    B.exists_smooth_physical_band_embeddings hS hr ht K hK θ (roundPolarMap_injective.comp
      e.injective) hloc (roundBandOpen a b) (roundBandOpen_isCompact_closure a b) x₀ hc
  refine ⟨s, m, i, fun j => d j '' T j, fun j => (hT j).1.image_of_continuousOn
    ((d j).contMDiffOn_toFun.continuousOn.mono ((hT j).2.1.trans (hT j).2.2.1)), ?_, ?_, ?_⟩
  · filter_upwards [hs] with n hn
    refine ⟨hn.1, hn.2.1, (hn.2.2.2).trans ?_⟩
    exact iUnion_mono fun j => (image_comp _ _ _).subset
  · apply MapCInfConvergenceOnCompacts.of_nhds
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcovT (subset_closure hz))
    obtain ⟨V, b, hV, hzV, _, hVU, hb, hbc, hh⟩ :=
      hcoord j z ⟨hz, (hT j).2.1 (interior_subset hj)⟩
    have hVD := hVU.trans (hT j).2.2.1
    have hconv := B.mapCInf_sheet_metric_in_coordinates (K (i j)) hr (hK _) (d j) hV hVD hb hbc
      (hh.mono fun n hn => ⟨hn.1.mono_right (hT j).2.2.1, hn.2⟩)
    refine ⟨V, hV.mem_nhds hzV, hconv.congr_eventually hV
      (Eventually.of_forall fun _ _ _ => rfl) ?_⟩
    intro x hx
    have heq : roundPolarDiffeomorph.symm =ᶠ[𝓝 x] χ (i j) ∘ d j := by
      filter_upwards [(d j).open_source.mem_nhds (hVD hx)] with z hz
      have hval := (hT j).2.2.2 z hz
      change roundPolarDiffeomorph (χ (i j) (d j z)) = z at hval
      exact (congrArg roundPolarDiffeomorph.symm hval.symm).trans
        (roundPolarDiffeomorph.left_inv (mem_univ _))
    change pullbackMetricCoefficients g roundPolarDiffeomorph.symm x = _
    rw [pullbackMetricCoefficients_eq_of_eventuallyEq g heq]
    have hd := ((d j).contMDiffOn_toFun.contMDiffAt
      ((d j).open_source.mem_nhds (hVD hx))).mdifferentiableAt (by simp)
    have hχ : MDifferentiableAt (𝓡 (K (i j)).lim.dim) Ic (χ (i j)) (d j x) :=
      (hreg (i j)).2.1.contMDiff.mdifferentiableAt (by simp)
    have hchain := mfderiv_comp x hχ hd
    ext v w
    simp only [pullbackMetricCoefficients_apply, hchain]
    exact (hreg (i j)).2.2 _ _ _
  · intro E hE Z hZ O hOW hZO
    apply B.eventually_chart_core_in_sheet hr E hE hZ
    intro p hp
    let z := θ (E.lim.slice ⟨t, interior_subset hE⟩ p)
    have hz : z ∈ roundBandOpen a b := hOW (hZO hp)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcovT (subset_closure hz))
    have hzU := (hT j).2.1 (interior_subset hj)
    obtain ⟨V, b, hV, hzV, _, _, hb, hbc, hh⟩ := hcoord j z ⟨hz, hzU⟩
    have hzd := (hT j).2.2.1 hzU
    have hx := (roundPolarMap_injective.comp e.injective) ((hT j).2.2.2 z hzd)
    exact ⟨K (i j), hK _, d j, z, V ∩ O, b, hzd, congrArg (SpaceTime.mk _) hx.symm,
      hV.inter O.isOpen, ⟨hzV, hZO hp⟩, inter_subset_right,
      fun T hT hTV => hb T hT (hTV.trans inter_subset_left),
      fun n => (hbc n).mono inter_subset_left, hh.mono fun _ hn x hx => hn.2 x hx.1⟩

/-- From coverage of a round slice by actual convergence charts, one obtains
one embedding of the whole spherical band and smooth convergence of its actual
physical metrics in logarithmic polar coordinates. A fixed finite family of
compact sets in the original regular charts contains every embedded point. -/
theorem exists_round_physical_band_with_cores
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (ht : t ∈ (ofConjugateHeatFlowSupport μ).times) (ht₀ : t < 0)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, t ∈ interior (K i).lim.times)
    (e : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht₀⟩ (e x) (e y))
    (hcov : ∀ y, ∃ i p, e ((K i).lim.slice ⟨t, interior_subset (hK i)⟩ p) = y)
    {a b : ℝ} (hab : a < b) :
    ∃ (s : ℕ → Euc 4 → S.Space) (m : ℕ) (i : Fin m → ι)
      (L : ∀ j, Set (K (i j)).lim.Carrier), (∀ j, IsCompact (L j)) ∧
      (∀ᶠ n in atTop, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (s n) (roundBandOpen a b) ∧
        InjOn (s n) (roundBandOpen a b) ∧
        s n '' roundBandOpen a b ⊆ ⋃ j, B.chartPointAt (K (i j)) n (r n) '' L j) ∧
      MapCInfConvergenceOnCompacts (roundBandOpen a b)
        (fun n => pullbackMetricCoefficients (R.physicalMetricFamily (B.index (ρ n)) (r n)) (s n))
        (pullbackMetricCoefficients (cylinderSliceMetric ⟨t, ht₀⟩) roundPolarDiffeomorph.symm) ∧
      ∀ (E : ConvergenceChart (B.subsequencePairs ρ) C J) (hE : t ∈ interior E.lim.times)
        (Z : Set E.lim.Carrier), IsCompact Z →
        MapsTo (fun p => roundPolarMap (e (E.lim.slice ⟨t, interior_subset hE⟩ p))) Z
          (roundBandOpen a b) →
        ∀ᶠ n in atTop, B.chartPointAt E n (r n) '' Z ⊆ s n '' roundBandOpen a b := by
  obtain ⟨s, m, i, L, hL, hs, hg, hcores⟩ := B.exists_round_physical_band_with_inner_cores
    hS hr ht ht₀ K hK e he hcov hab
  exact ⟨s, m, i, L, hL, hs, hg, fun E hE Z hZ hZW => hcores E hE Z hZ (roundBandOpen a b)
    Subset.rfl hZW⟩

/-- From coverage of a round slice by actual convergence charts, one obtains
one embedding of the whole spherical band and smooth convergence of its actual
physical metrics in logarithmic polar coordinates. A fixed finite family of
compact sets in the original regular charts contains every embedded point. -/
theorem exists_round_physical_band
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (ht : t ∈ (ofConjugateHeatFlowSupport μ).times) (ht₀ : t < 0)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, t ∈ interior (K i).lim.times)
    (e : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht₀⟩ (e x) (e y))
    (hcov : ∀ y, ∃ i p, e ((K i).lim.slice ⟨t, interior_subset (hK i)⟩ p) = y)
    {a b : ℝ} (hab : a < b) :
    ∃ (s : ℕ → Euc 4 → S.Space) (m : ℕ) (i : Fin m → ι)
      (L : ∀ j, Set (K (i j)).lim.Carrier), (∀ j, IsCompact (L j)) ∧
      (∀ᶠ n in atTop, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (s n) (roundBandOpen a b) ∧
        InjOn (s n) (roundBandOpen a b) ∧
        s n '' roundBandOpen a b ⊆ ⋃ j, B.chartPointAt (K (i j)) n (r n) '' L j) ∧
      MapCInfConvergenceOnCompacts (roundBandOpen a b)
        (fun n => pullbackMetricCoefficients (R.physicalMetricFamily (B.index (ρ n)) (r n)) (s n))
        (pullbackMetricCoefficients (cylinderSliceMetric ⟨t, ht₀⟩) roundPolarDiffeomorph.symm) := by
  obtain ⟨s, m, i, L, hL, hs, hg, _⟩ := B.exists_round_physical_band_with_cores hS hr ht ht₀
    K hK e he hcov hab
  exact ⟨s, m, i, L, hL, hs, hg⟩

end BryantBlueprint.PhysicalSourceSlabs
