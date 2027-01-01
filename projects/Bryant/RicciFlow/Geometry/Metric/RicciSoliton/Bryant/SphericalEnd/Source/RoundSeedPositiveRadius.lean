/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorTangentRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalEntropyThreshold
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredRoundSliceLaw

/-! # Eliminating all strict-past curvature-radius zeros and normalizing the round seed -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- An entropy inequality on the actual Euclidean-embedded second-zoom slices
eliminates every zero of the original-source curvature radius on the round seed.
The same diagonal, heat kernel, atlas and entropy are used on both sides. -/
theorem RadiusAtlas.radius_pos_of_euclidean_inner_entropy
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q₀)
    (e : Q₀.AEIsometry (P)) (D : B.RadiusAtlas p)
    (hnonneg : ∀ {b : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
      (E : InteriorTangentSequence B b (ofConjugateHeatFlowSupport ν))
      {v : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
      (_A : E.ZoomAtlas v), E.entropy < 0 →
      (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4) →
      ∀ᵐ s : ℝ, ∀ hs : s < 0, (∃ j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩ →
        Euc 4, Isometry j) → 0 ≤ E.entropy)
    (z : (P).flow.SpaceTime) (hz : (z.time : ℝ) < 0) : 0 < D.radius z := by
  by_contra! hfail
  have hzero : D.radius z = 0 := le_antisymm hfail bot_le
  obtain ⟨G, ν, _, _, hconc, _, E, hneg, hcharts⟩ :=
    D.exists_covered_convex_tangent hround e z.time z.point hz hzero
  let V := ofConjugateHeatFlowSupport ν
  let v := Classical.choice (V.nonempty_slice ⟨0, mem_Iic.mpr le_rfl⟩)
  obtain ⟨A, hgood⟩ := hcharts v
  have h := hnonneg E A hneg hconc
  have hpos : volume (Ioo (-(2:ℝ)) (-1)) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨s, hs, hs₁, hs₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (hgood.and h))
  have ht : s < 0 := hs.2.trans (by norm_num)
  obtain ⟨j, hj, _, _⟩ := (hs₁ ht.le ht).1
  exact hneg.not_ge (hs₂ ht ⟨j, hj⟩)

/-- Pointwise positivity of the original radius covers the whole round metric slice
in any bijective marking. This is valid even when the slice time is a chart endpoint. -/
theorem RadiusAtlas.roundChartImage_iUnion_eq_univ (D : B.RadiusAtlas p)
    {t : ℝ} (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder)
    (hr : ∀ x : (P).flow.Slice ⟨t, ht.le⟩, 0 < D.radius ⟨⟨t, ht.le⟩, x⟩) :
    (⋃ i, D.roundChartImage ht θ i) = univ := by
  apply eq_univ_of_forall
  intro y
  let x := θ.symm y
  obtain ⟨i, ⟨a, w⟩, he⟩ := D.mem_chart_of_positive_radius ⟨⟨t, ht.le⟩, x⟩ ht (hr x)
  have hw : (w:ℝ) = t := congrArg (fun z : (P).flow.SpaceTime => (z.time : ℝ)) he
  have hm : t ∈ (D.chart i).lim.times := hw ▸ w.2
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [show D.roundChartImage ht θ i = range (θ ∘ (D.chart i).lim.slice ⟨t, hm⟩) from
    dite_eq_left hm]
  refine ⟨a, ?_⟩
  have hx : (D.chart i).lim.slice ⟨t, hm⟩ a = x := by
    cases w with
    | mk w hwmem =>
      change w = t at hw
      subst w
      exact eq_of_heq (MetricFlow.SpaceTime.mk.inj he).2
  exact (congrArg θ hx).trans (θ.apply_symm_apply y)

end BryantBlueprint.PhysicalSourceSlabs
namespace BryantBlueprint
open PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- Once the original physical radius is positive on the strictly earlier round seed,
its initial metric-only marking upgrades to the native centered Gaussian slice law. -/
theorem EntropyFlatTangent.ae_round_slice_native_law_of_positive_radius
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q₀)
    (e : Q₀.AEIsometry (P))
    (hr : ∀ z : (P).flow.SpaceTime, (z.time : ℝ) < 0 → 0 < D.radius z) :
    ∀ᵐ t : ℝ, ∀ ht : t < 0,
      ∃ χ : (P).flow.Slice ⟨t, ht.le⟩ ≃ᵐ RoundCylinder,
        (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (χ x) (χ y)) ∧
        Measure.map χ ((P).conjugate.probability ⟨t, ht.le⟩).toMeasure = cylinderConjugate t := by
  have hfull : D.HasFullKernelMeasure := by
    apply Eventually.of_forall
    intro t ht hneg s x hts
    have hbad : {y | (⟨⟨t, ht⟩, y⟩ : (P).flow.SpaceTime) ∉ ⋃ j, range (D.chart j).lim.toSpaceTime}
        = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hy (mem_iUnion.mpr (D.mem_chart_of_positive_radius _ hneg (hr _ hneg)))
    rw [hbad, measure_empty]
  filter_upwards [ae_round_coordinates_of_seed hround e,
    E.ae_round_slice_native_law_of_countable_defects B D hfull] with t hcoord hl
  intro ht
  obtain ⟨θ, hθ⟩ := hcoord ht
  apply hl ht θ hθ
  rw [D.roundChartImage_iUnion_eq_univ ht θ (fun x => hr _ ht), compl_univ]
  exact countable_empty

end BryantBlueprint
