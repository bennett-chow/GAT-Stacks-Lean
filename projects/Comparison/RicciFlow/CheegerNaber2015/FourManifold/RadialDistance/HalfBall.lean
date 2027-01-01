import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.PuncturedExtension
import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.Glue

/-! Globalization of a punctured local isometry on a concentric half-sized closed ball. -/
noncomputable section
open Set Filter Metric Function TopologicalSpace
open scoped Topology
namespace DifferentialGeometry.FourManifold

private theorem geodesic_segment_add {X : Type*} [MetricSpace X] {a b : X} (γ : Path a b)
    (hd : ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    {s t u : unitInterval} (hst : s ≤ t) (htu : t ≤ u) :
    dist (γ s) (γ t) + dist (γ t) (γ u) = dist (γ s) (γ u) := by
  simp only [hd]
  change |s.val - t.val| * _ + |t.val - u.val| * _ = |s.val - u.val| * _
  rw [abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from hst)),
    abs_of_nonpos (sub_nonpos.mpr (show t.val ≤ u.val from htu)),
    abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ u.val from hst.trans htu))]
  ring

/-- Local contraction on the punctured doubled ball implies full contraction on the *closed*
half ball. A minimizing segment touching the tip or the outer sphere is handled by the radial
triangle inequality, so distances involving outer boundary points of the half ball are included. -/
theorem dist_map_le_on_half_ball {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (o : X) (p : Y) {R : ℝ}
    (hR : ∀ x, dist x o ≤ R → dist (f x) p ≤ dist x o)
    (hloc : ∀ x, 0 < dist x o → dist x o < 2 * R → ∃ U ∈ 𝓝 x,
      ∀ a ∈ U, ∀ b ∈ U, dist (f a) (f b) ≤ dist a b)
    {a b : X} (ha : dist a o ≤ R) (hb : dist b o ≤ R)
    (γ : Path a b) (hd : ∀ s t, dist (γ s) (γ t) = dist s t * dist a b) :
    dist (f a) (f b) ≤ dist a b := by
  have hrad : dist (f a) (f b) ≤ dist a o + dist b o := calc
    _ ≤ dist (f a) p + dist p (f b) := dist_triangle ..
    _ = dist (f a) p + dist (f b) p := by rw [dist_comm p (f b)]
    _ ≤ _ := add_le_add (hR a ha) (hR b hb)
  have hsum (t : unitInterval) : dist a (γ t) + dist (γ t) b = dist a b := by
    simpa only [γ.source,γ.target] using geodesic_segment_add γ hd (s := 0) (t := t) (u := 1)
      (show 0 ≤ t from t.2.1) (show t ≤ 1 from t.2.2)
  by_cases hlong : dist a o + dist b o ≤ dist a b
  · exact hrad.trans hlong
  have hg (t : unitInterval) : 0 < dist (γ t) o ∧ dist (γ t) o < 2 * R := by
    constructor
    · apply dist_pos.mpr
      intro h
      have hs := hsum t
      rw [h,dist_comm o b] at hs
      exact hlong hs.le
    · have h₁ := dist_triangle (γ t) a o
      have h₂ := dist_triangle (γ t) b o
      rw [dist_comm (γ t) a] at h₁
      linarith [hsum t,lt_of_not_ge hlong]
  choose U hU hD using fun t => hloc (γ t) (hg t).1 (hg t).2
  obtain ⟨t,hstart,hm,⟨N,hN⟩,hw⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s => γ ⁻¹' interior (U s)) (fun s => isOpen_interior.preimage γ.continuous)
    (fun s _ => mem_iUnion.mpr ⟨s,mem_interior_iff_mem_nhds.mpr (hU s)⟩)
  have inc (j : ℕ) : dist (f (γ (t j))) (f (γ (t (j + 1)))) ≤
      dist (γ (t j)) (γ (t (j + 1))) := by
    obtain ⟨s,hs⟩ := hw j
    have hi := hm (Nat.le_succ j)
    exact hD s _ (interior_subset (hs (left_mem_Icc.mpr hi))) _
      (interior_subset (hs (right_mem_Icc.mpr hi)))
  have part (j : ℕ) : dist (f (γ (t 0))) (f (γ (t j))) ≤ dist (γ (t 0)) (γ (t j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      exact (dist_triangle _ (f (γ (t j))) _).trans
        ((add_le_add ih (inc j)).trans_eq
          (geodesic_segment_add γ hd (hm (Nat.zero_le _)) (hm (Nat.le_succ _))))
  simpa only [hstart,hN N le_rfl,γ.source,γ.target] using part N

end DifferentialGeometry.FourManifold
