import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Convex.PathConnected

/-! Recovering global distances from the punctured geodesic space and distances to its vertex. -/
noncomputable section
open Set Filter WithLp
open scoped Topology
namespace Metric

private theorem geodesic_dist_add {X : Type*} [MetricSpace X] {a b : X} (γ : Path a b)
    (hd : ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    {s t u : unitInterval} (hst : s ≤ t) (htu : t ≤ u) :
    dist (γ s) (γ t) + dist (γ t) (γ u) = dist (γ s) (γ u) := by
  simp only [hd]
  change |s.val - t.val| * _ + |t.val - u.val| * _ = |s.val - u.val| * _
  rw [abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from hst)),
    abs_of_nonpos (sub_nonpos.mpr (show t.val ≤ u.val from htu)),
    abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ u.val from hst.trans htu))]
  ring

/-- A map preserves the global Lipschitz bound one if it is locally nonexpanding
off a marked point and preserves or decreases distances to that point. -/
theorem dist_map_le_of_geodesics_of_local_off_point {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (o : X) (h0 : ∀ z, dist (f z) (f o) ≤ dist z o)
    (hlocal : ∀ z ≠ o, ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, dist (f a) (f b) ≤ dist a b)
    (hgeo : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (a b : X) : dist (f a) (f b) ≤ dist a b := by
  obtain ⟨γ, hd⟩ := hgeo a b
  by_cases hit : ∃ t, γ t = o
  · obtain ⟨t, ht⟩ := hit
    have hsum := geodesic_dist_add γ hd (s := 0) (t := t) (u := 1) (by exact t.2.1) (by exact t.2.2)
    rw [γ.source, γ.target, ht] at hsum
    have h := dist_triangle (f a) (f o) (f b)
    rw [dist_comm (f o) (f b)] at h
    rw [dist_comm o b] at hsum
    linarith [h0 a, h0 b]
  push Not at hit
  choose U hU hD using fun t => hlocal (γ t) (hit t)
  obtain ⟨t, hstart, hm, ⟨N, hN⟩, hw⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s => γ ⁻¹' interior (U s)) (fun s => isOpen_interior.preimage γ.continuous)
    (fun s _ => mem_iUnion.mpr ⟨s, mem_interior_iff_mem_nhds.mpr (hU s)⟩)
  have inc (j : ℕ) : dist (f (γ (t j))) (f (γ (t (j + 1)))) ≤
      dist (γ (t j)) (γ (t (j + 1))) := by
    obtain ⟨s, hs⟩ := hw j
    have hi := hm (Nat.le_succ j)
    exact hD s _ (interior_subset (hs (left_mem_Icc.mpr hi))) _
      (interior_subset (hs (right_mem_Icc.mpr hi)))
  have part (j : ℕ) : dist (f (γ (t 0))) (f (γ (t j))) ≤ dist (γ (t 0)) (γ (t j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      exact (dist_triangle _ (f (γ (t j))) _).trans
        ((add_le_add ih (inc j)).trans_eq (geodesic_dist_add γ hd (hm (Nat.zero_le _))
          (hm (Nat.le_succ _))))
  simpa only [hstart, hN N le_rfl, γ.source, γ.target] using part N

/-- A product with the ℓ² metric is geodesic only if its factor is geodesic.
Projection of the segment between points over one horizontal origin has the exact speed. -/
theorem exists_factor_geodesics_of_L2_product {H X : Type*} [MetricSpace H] [MetricSpace X]
    (o : H) (hgeo : ∀ a b : WithLp 2 (H × X), ∃ γ : Path a b,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist a b) (a b : X) :
    ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b := by
  let A := toLp 2 (o, a)
  let B := toLp 2 (o, b)
  have hab : dist A B = dist a b := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [prod_dist_sq_eq_of_L2]
    simp [A, B]
  obtain ⟨γ, hγ⟩ := hgeo A B
  let p : Path a b := γ.map (WithLp.continuous_snd ..)
  have bound (s t : unitInterval) : dist (p s) (p t) ≤ dist s t * dist a b := by
    exact (WithLp.dist_snd_le (γ s) (γ t)).trans_eq ((hγ s t).trans (by rw [hab]))
  refine ⟨p, fun s t => le_antisymm (bound s t) ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm s t, dist_comm (p s) (p t)]
    exact this t s (le_of_not_ge hst)
  have h₁ := bound 0 s
  have h₂ := bound t 1
  rw [p.source] at h₁
  rw [p.target] at h₂
  have htri := dist_triangle4 a (p s) (p t) b
  change dist a (p s) ≤ |0 - s.val| * dist a b at h₁
  change dist (p t) b ≤ |t.val - 1| * dist a b at h₂
  change |s.val - t.val| * dist a b ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from hst))]
  rw [abs_of_nonpos (sub_nonpos.mpr s.2.1)] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)] at h₂
  nlinarith

end Metric
