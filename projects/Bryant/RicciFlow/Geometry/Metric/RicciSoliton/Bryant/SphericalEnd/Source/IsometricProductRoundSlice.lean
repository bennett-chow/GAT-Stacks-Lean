/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedProductRoundSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeProductBound
import RicciFlow.Geometry.Manifold.InvarianceOfDomainAtImage
import RicciFlow.Geometry.Metric.EuclideanDistance

/-! # Recognizing an entire tangent slice from one distance-preserving axial product -/
noncomputable section
open Set Function Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "D₃" => DifferentialGeometry.Topology.Morse.MorseModel 3
local notation "J₃" => 𝓘(ℝ,D₃)
variable {N : Type v} [TopologicalSpace N] [ChartedSpace D₃ N] [IsManifold J₃ ∞ N]
  [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- An isometric copy of a compact simply connected three-manifold times the line,
whose image consists of regular physical points, fills the original slice and
has precisely the round shrinking metric. The copy itself supplies its height. -/
theorem RadiusAtlas.round_slice_of_isometric_product (h : SmoothRiemannianMetric J₃ N)
    (t : Iio (0 : ℝ)) (hf : (V).flow.IsFutureContinuous)
    (j : N × ℝ → (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩)
    (hd : ∀ x y, edist (j x) (j y) = riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) x y)
    (hr : ∀ x, 0 < D.radius ⟨⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩, j x⟩) :
    ∃ θ : (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist t (θ x) (θ y) := by
  let G := h.prod (euclideanMetric (E := ℝ))
  let Y := (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩
  let J := RiemannianSlice.homeomorph G
  have hi : Isometry (j ∘ J.symm) := fun x y => (hd _ _).trans (RiemannianSlice.edist_eq G x y).symm
  have hcont : Continuous j := hi.continuous.comp J.continuous
  have hinj : Injective j := hi.injective.comp J.injective
  have hopen : IsOpenMap j := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hti,z,hz⟩ := D.exists_interior_chart_of_radius_pos t.2 (j x) (hr x)
    let φ := (D.chart i).lim
    let r : φ.times := ⟨t,interior_subset hti⟩
    let : Nonempty φ.Carrier := ⟨z⟩
    let ho := φ.isOpenEmbedding_slice_of_leftAccumulation r (isLeftAccumulationTime_Iic t.2.le)
    let e := ho.toOpenPartialHomeomorph (φ.slice r)
    let a := (chartAt D₃ x.1).prod (chartAt ℝ x.2)
    let b := e.symm.trans (chartAt (Euc φ.dim) z)
    have he : j x ∈ e.target := by
      rw [show e.target = range (φ.slice r) from ho.toOpenPartialHomeomorph_target _]
      exact ⟨z,hz⟩
    have hz' : e.symm (j x) = z := by rw [← hz]; exact ho.toOpenPartialHomeomorph_left_inv ..
    have hb : j x ∈ b.source := ⟨he,hz' ▸ mem_chart_source (Euc φ.dim) z⟩
    have hdim : Module.finrank ℝ (D₃ × ℝ) = Module.finrank ℝ (Euc φ.dim) := by
      rw [finrank_euclideanSpace_fin,D.chart_dim_four i r t.2 z]
      simp [DifferentialGeometry.Topology.Morse.MorseModel]
    exact RicciFlow.Geometry.Manifold.image_mem_nhds_of_local_charts a b hdim j hcont hinj
      ⟨mem_chart_source _ x.1,mem_chart_source _ x.2⟩ hb hU hx
  let b : Y → ℝ := fun y => (invFun j y).2
  have hax (z : N × ℝ) : b (j z) = z.2 := congrArg Prod.snd (leftInverse_invFun hinj z)
  have hl : LipschitzOnWith 1 b (range j) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [hax,hax,ENNReal.coe_one,one_mul,hd]
    have hlower := riemannianEDistOf_snd_le_prod h (euclideanMetric (E := ℝ)) x y
    exact (RicciFlow.Geometry.riemannianEDistOf_euclideanMetric x.2 y.2).symm.le.trans hlower
  obtain ⟨b',hb',hb⟩ := hl.extend_real
  exact D.round_slice_of_compact_axial_marking h t hf j
    ((isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hcont,hinj,hopen⟩).isLocalHomeomorph)
    b' hb'.continuous (fun z => (hb (mem_range_self z)).symm.trans (hax z))
    (fun x y he => congrArg Prod.fst (hinj he)) hr (fun x => Eventually.of_forall (hd x))

end BryantBlueprint.PhysicalSourceSlabs
