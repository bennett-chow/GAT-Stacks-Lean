import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.HalfBall

/-! Marked distance equality from the punctured four-ball to the closed two-ball. -/
noncomputable section
open Set Filter Metric Function TopologicalSpace
open scoped Topology
namespace DifferentialGeometry.FourManifold
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X} {p : Y}

/-- Extend a positive radial chart to the center, with an arbitrary marked value outside B₄. -/
private def fillChart (E : puncturedFourBall o ≃ₜ puncturedFourBall p) (x : X) : Y := by
  classical
  exact if hx : x ∈ puncturedFourBall o then (E ⟨x,hx⟩).val else p

private theorem fillChart_in (E : puncturedFourBall o ≃ₜ puncturedFourBall p)
    (x : puncturedFourBall o) : fillChart E x.val = (E x).val := by
  simp [fillChart,x.property]

private theorem fillChart_center (E : puncturedFourBall o ≃ₜ puncturedFourBall p) :
    fillChart E o = p := by simp [fillChart,puncturedFourBall]

private theorem fillChart_radial (E : puncturedFourBall o ≃ₜ puncturedFourBall p)
    (hR : ∀ x : puncturedFourBall o, dist (E x).val p = dist x.val o)
    (x : X) (hx : dist x o < 4) : dist (fillChart E x) p = dist x o := by
  by_cases h : x = o
  · simp [h,fillChart_center]
  · let y : puncturedFourBall o := ⟨x,dist_pos.mpr h,hx⟩
    exact (congrArg (dist · p) (fillChart_in E y)).trans (hR y)

private theorem fillChart_local (E : puncturedFourBall o ≃ₜ puncturedFourBall p)
    (hL : ∀ x : puncturedFourBall o, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      dist (E a).val (E b).val = dist a.val b.val)
    (x : X) (hpos : 0 < dist x o) (h4 : dist x o < 2 * (2 : ℝ)) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, dist (fillChart E a) (fillChart E b) ≤ dist a b := by
  let y : puncturedFourBall o := ⟨x,hpos,by linarith⟩
  obtain ⟨U,hU,he⟩ := hL y
  have h := (puncturedFourBall o).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hU
  refine ⟨Subtype.val '' U,h,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [fillChart_in,fillChart_in,he _ ha _ hb]

private theorem fillChart_nonexpanding (E : puncturedFourBall o ≃ₜ puncturedFourBall p)
    (hR : ∀ x : puncturedFourBall o, dist (E x).val p = dist x.val o)
    (hL : ∀ x : puncturedFourBall o, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      dist (E a).val (E b).val = dist a.val b.val)
    (hgeo : ∀ x y : X, ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y)
    (x y : X) (hx : dist x o ≤ 2) (hy : dist y o ≤ 2) :
    dist (fillChart E x) (fillChart E y) ≤ dist x y := by
  obtain ⟨γ,hγ⟩ := hgeo x y
  exact dist_map_le_on_half_ball (fillChart E) o p (R := 2)
    (fun z hz => (fillChart_radial E hR z (by linarith)).le) (fillChart_local E hL) hx hy γ hγ

private theorem fillChart_leftInverse (E : puncturedFourBall o ≃ₜ puncturedFourBall p)
    (x : X) (hx : dist x o < 4) : fillChart E.symm (fillChart E x) = x := by
  by_cases h : x = o
  · simp [h,fillChart_center]
  · let y : puncturedFourBall o := ⟨x,dist_pos.mpr h,hx⟩
    change fillChart E.symm (fillChart E y.val) = y.val
    rw [fillChart_in,fillChart_in,E.symm_apply_apply]

/-- The same punctured local isometry of geodesic ambient spaces induces an exact based
ambient-distance isometry of their closed two-balls, including their outer spheres. -/
theorem exists_closedTwoBall_isometry_of_punctured_chart
    (E : puncturedFourBall o ≃ₜ puncturedFourBall p)
    (hR : ∀ x : puncturedFourBall o, dist (E x).val p = dist x.val o)
    (hL : ∀ x : puncturedFourBall o, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      dist (E a).val (E b).val = dist a.val b.val)
    (hX : ∀ x y : X, ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y)
    (hY : ∀ x y : Y, ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y) :
    ∃ F : closedBall o 2 ≃ᵢ closedBall p 2,
      F ⟨o,mem_closedBall_self (by norm_num)⟩ = ⟨p,mem_closedBall_self (by norm_num)⟩ ∧
      ∀ x : closedBall o 2, ∀ y : puncturedFourBall o, x.val = y.val → (F x).val = (E y).val := by
  have hR' (y : puncturedFourBall p) : dist (E.symm y).val o = dist y.val p := by
    simpa only [E.apply_symm_apply] using (hR (E.symm y)).symm
  have hL' (y : puncturedFourBall p) : ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      dist (E.symm a).val (E.symm b).val = dist a.val b.val := by
    obtain ⟨U,hU,he⟩ := hL (E.symm y)
    refine ⟨E.symm ⁻¹' U,E.symm.continuous.continuousAt.preimage_mem_nhds hU,?_⟩
    intro a ha b hb
    simpa only [E.apply_symm_apply] using (he (E.symm a) ha (E.symm b) hb).symm
  let f (x : closedBall o 2) : closedBall p 2 := ⟨fillChart E x.val,by
    change dist (fillChart E x.val) p ≤ 2
    rw [fillChart_radial E hR _ ((mem_closedBall.mp x.property).trans_lt (by norm_num))]
    exact x.property⟩
  let g (x : closedBall p 2) : closedBall o 2 := ⟨fillChart E.symm x.val,by
    change dist (fillChart E.symm x.val) o ≤ 2
    rw [fillChart_radial E.symm hR' _ ((mem_closedBall.mp x.property).trans_lt (by norm_num))]
    exact x.property⟩
  have hf : LeftInverse g f := fun x => Subtype.ext
    (fillChart_leftInverse E x.val ((mem_closedBall.mp x.property).trans_lt (by norm_num)))
  have hg : RightInverse g f := fun x => Subtype.ext
    (fillChart_leftInverse E.symm x.val ((mem_closedBall.mp x.property).trans_lt (by norm_num)))
  refine ⟨⟨⟨f,g,hf,hg⟩,isometry_iff_dist_eq.mpr fun x y => ?_⟩,Subtype.ext (fillChart_center E),?_⟩
  · apply le_antisymm (fillChart_nonexpanding E hR hL hX _ _ x.property y.property)
    have H := fillChart_nonexpanding E.symm hR' hL' hY _ _ (f x).property (f y).property
    change dist (g (f x)) (g (f y)) ≤ dist (f x) (f y) at H
    rwa [hf,hf] at H
  · intro x y h
    exact (congrArg (fillChart E) h).trans (fillChart_in E y)

end DifferentialGeometry.FourManifold
