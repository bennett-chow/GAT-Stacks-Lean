/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartNormalizedInverseSpeed
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCoordinateOpenLift
import RicciFlow.VolumeDichotomy.ClosedRadiusRestrictedCoordinateSpeed
import DifferentialGeometry.Geometry.Metric.ConvexSourceLipschitz

/-! # A center-containing physical patch with universal normalized coordinate bounds -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry RicciFlow.VolumeDichotomy
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}

/-- A genuine native chart supplies a precompact physical patch, an admitted
closed time band, and one neighborhood of the prescribed center. Both actual
coordinate distortion constants are two; the choices precede every radius
and smoothing accuracy. The inverse and physical metric are unchanged. -/
theorem exists_normalized_characteristic_physical_patch
    (φ : SpacetimeChart I X time) (p : φ.interiorTimeDomain × φ.Carrier) :
    let V := EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))))
    let Φ := normalizedProductPartialChart φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
    let G := φ.characteristicProductMetric 1 (by norm_num)
    ∃ (W : TopologicalSpace.Opens φ.Carrier) (U : TopologicalSpace.Opens W),
      IsCompact (closure (U : Set W)) ∧
      ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ interior φ.times ∧
      ∃ (S : Set V) (ψ : V → U) (B : Set (φ.interiorTimeDomain × φ.Carrier)),
        IsOpen B ∧ p ∈ B ∧ B ⊆ Φ.source ∧ MapsTo Φ B (Icc a b ×ˢ S) ∧
        (∀ q ∈ B, (ψ (Φ q).2).val.val = q.2) ∧
        (∀ q ∈ B, ∀ v : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) q,
          ‖(mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ × V) Φ q v : ℝ × V)‖ ≤
            2*Real.sqrt (G.inner q v v)) ∧
        ∀ t : Icc a b, ∀ x ∈ S, ∀ y ∈ S,
          riemannianEDistOf (((φ.metric t).restrictOpen W).restrictOpen U) (ψ x) (ψ y) ≤
            (2 : ℝ≥0∞)*edist x y := by
  intro V Φ G
  let W : TopologicalSpace.Opens φ.Carrier := ⟨univ,isOpen_univ⟩
  let : LocallyCompactSpace W :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) W
  let pW : W := ⟨p.2,mem_univ _⟩
  obtain ⟨U₀,openU,memberU,compactU⟩ := exists_isOpen_mem_isCompact_closure pW
  let U : TopologicalSpace.Opens W := ⟨U₀,openU⟩
  let base : U := ⟨pW,memberU⟩
  have hp : p ∈ Φ.source :=
    normalizedProductPartialChart_mem_source φ.interiorTimeDomain (φ.metric p.1) p.1 p.2
  let z₀ : characteristicMetricImageDomain Φ := ⟨Φ p,Φ.map_source' hp⟩
  let c : ℝ × V := Φ p
  let ξ : V → φ.Carrier := fun y =>
    (extChartAt (𝓡 φ.dim) p.2).symm ((metricChartEuclideanEquiv (φ.metric p.1) p.2).symm y)
  let H : characteristicMetricImageDomain Φ → W := fun z =>
    ⟨(Φ.symm z.val).2,mem_univ _⟩
  have inverseContinuous : Continuous
      (fun z : characteristicMetricImageDomain Φ => Φ.symm z.val) :=
    Φ.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
      (fun z => z.property)
  have continuousH : Continuous H := inverseContinuous.snd.subtype_mk _
  have centerH : H z₀ = pW := by
    apply Subtype.ext
    exact congrArg Prod.snd (Φ.left_inv' hp)
  have inU : ∀ᶠ z in 𝓝 z₀, H z ∈ U := by
    apply (U.isOpen.preimage continuousH).mem_nhds
    change H z₀ ∈ U
    rw [centerH]
    exact memberU
  have near := (φ.eventually_normalized_characteristic_product_metric p).and
    ((φ.eventually_normalized_spatial_inverse_speed p ξ rfl).and inU)
  obtain ⟨ε,positive,box⟩ := exists_product_box_in_open_subtype_neighborhood
    (characteristicMetricImageDomain Φ) z₀ _ near
  let a := c.1-ε/2
  let b := c.1+ε/2
  let O : Set V := Metric.ball c.2 ε
  let S : Set V := Metric.closedBall c.2 (ε/2)
  have ab : a ≤ b := by dsimp only [a,b]; linarith
  have subset : S ⊆ O := Metric.closedBall_subset_ball (by linarith)
  have centerSpace : c.2 ∈ S := by
    change dist c.2 c.2 ≤ ε/2
    rw [dist_self]
    positivity
  have full (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∈ S) :
      (t,y) ∈ Icc (z₀.val.1-ε) (z₀.val.1+ε) ×ˢ Metric.closedBall z₀.val.2 ε := by
    dsimp only [a,b] at ht
    change (c.1-ε ≤ t ∧ t ≤ c.1+ε) ∧ dist y c.2 ≤ ε
    change dist y c.2 ≤ ε/2 at hy
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by linarith⟩
  have fullOpen (y : V) (hy : y ∈ O) :
      (c.1,y) ∈ Icc (z₀.val.1-ε) (z₀.val.1+ε) ×ˢ Metric.closedBall z₀.val.2 ε := by
    change dist y c.2 < ε at hy
    change (c.1-ε ≤ c.1 ∧ c.1 ≤ c.1+ε) ∧ dist y c.2 ≤ ε
    exact ⟨⟨by linarith,by linarith⟩,hy.le⟩
  have band : Icc a b ⊆ interior φ.times := by
    intro t ht
    obtain ⟨hq,_,_,_⟩ := box (t,c.2) (full t ht c.2 centerSpace)
    have clock := normalizedProductPartialChart_inverse_clock
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 (t,c.2) hq
    have member := (Φ.symm (t,c.2)).1.property
    change ((Φ.symm (t,c.2)).1 : ℝ) ∈ interior φ.times at member
    rwa [clock] at member
  have maps : MapsTo (fun y : V => (c.1,y)) O Φ.target := by
    intro y hy
    exact (box (c.1,y) (fullOpen y hy)).choose
  have insertSmooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ × V) ∞ (fun y : V => (c.1,y)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have inverseSmooth : ContMDiffOn 𝓘(ℝ, V)
      ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ (fun y => Φ.symm (c.1,y)) O :=
    Φ.contMDiffOn_invFun.comp insertSmooth.contMDiffOn maps
  have rawSmooth : ContMDiffOn 𝓘(ℝ, V) (𝓡 φ.dim) ∞ ξ O := by
    apply (contMDiff_snd.comp_contMDiffOn inverseSmooth).congr
    intro y _
    exact (normalizedProductPartialChart_symm_snd
      φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 (c.1,y)).symm
  obtain ⟨fW,smoothW,sameW⟩ := exists_smooth_coordinate_lift_to_open
    (I := 𝓡 φ.dim) (show IsOpen O from Metric.isOpen_ball) rawSmooth W pW
    (fun y _ => mem_univ _)
  have mapsU : MapsTo fW O U := by
    intro y hy
    obtain ⟨hq,_,_,inside⟩ := box (c.1,y) (fullOpen y hy)
    have equal : H ⟨(c.1,y),hq⟩ = fW y := by
      apply Subtype.ext
      change (Φ.symm (c.1,y)).2 = (fW y).val
      rw [normalizedProductPartialChart_symm_snd]
      exact (sameW y hy).symm
    exact equal ▸ inside
  obtain ⟨ψ,smoothψ,sameψ⟩ := exists_smooth_coordinate_lift_to_open
    (I := 𝓡 φ.dim) (show IsOpen O from Metric.isOpen_ball) smoothW U base mapsU
  have same (y : V) (hy : y ∈ O) : (ψ y).val.val = ξ y := by
    rw [sameψ y hy,sameW y hy]
  have smoothOne : ContMDiffOn 𝓘(ℝ, V) (𝓡 φ.dim) 1 ψ O := smoothψ.of_le (by simp)
  have physical (t : Icc a b) (x : V) (hx : x ∈ S) (w : V) :=
    (box (t.val,x) (full t.val t.property x hx)).choose_spec.2.1 w
  have distance (t : Icc a b) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      riemannianEDistOf (((φ.metric t).restrictOpen W).restrictOpen U) (ψ x) (ψ y) ≤
        (2 : ℝ≥0∞)*edist x y := by
    have bound := coordinate_speed_bound_on_nested_open_patch
      (φ.metric t) W U (show IsOpen O from Metric.isOpen_ball)
      subset ψ smoothOne ξ same 2 (physical t)
    exact riemannian_edist_le_on_convex_source
      (((φ.metric t).restrictOpen W).restrictOpen U) (C := 2)
      (show IsOpen O from Metric.isOpen_ball) smoothOne subset (convex_closedBall c.2 (ε/2))
      bound hx hy
  let B := Φ.source ∩ Φ ⁻¹' (Ioo a b ×ˢ Metric.ball c.2 (ε/2))
  have openB : IsOpen B := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_Ioo.prod Metric.isOpen_ball)
  have memberB : p ∈ B := by
    refine ⟨hp,?_,?_⟩
    · change c.1 ∈ Ioo a b
      dsimp only [a,b]
      constructor <;> linarith
    · change dist c.2 c.2 < ε/2
      rw [dist_self]
      positivity
  have sourceB : B ⊆ Φ.source := inter_subset_left
  have imageB : MapsTo Φ B (Icc a b ×ˢ S) := by
    intro q hq
    exact ⟨⟨hq.2.1.1.le,hq.2.1.2.le⟩,
      Metric.mem_closedBall.mpr (Metric.mem_ball.mp hq.2.2).le⟩
  have sameSpace (q) (hq : q ∈ B) : (ψ (Φ q).2).val.val = q.2 := by
    rw [same _ (subset (imageB hq).2)]
    have inverse : (Φ.symm (Φ q)).2 = ξ (Φ q).2 :=
      normalizedProductPartialChart_symm_snd
        φ.interiorTimeDomain (φ.metric p.1) p.1 p.2 (Φ q)
    have left : Φ.symm (Φ q) = q := Φ.left_inv' hq.1
    exact inverse.symm.trans (congrArg Prod.snd left)
  have forward (q) (hq : q ∈ B) (v : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) q) :
      ‖(mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ × V) Φ q v : ℝ × V)‖ ≤
        2*Real.sqrt (G.inner q v v) := by
    obtain ⟨_,metric,_,_⟩ := box (Φ q)
      (full (Φ q).1 (imageB hq).1 (Φ q).2 (imageB hq).2)
    exact characteristicPartialImageMetric_forward_norm_bound Φ G q hq.1
      (fun w => (metric w).1) v
  exact ⟨W,U,compactU,a,b,ab,band,S,ψ,B,openB,memberB,sourceB,imageB,sameSpace,forward,distance⟩
end RicciFlow.Geometry.SpacetimeChart
