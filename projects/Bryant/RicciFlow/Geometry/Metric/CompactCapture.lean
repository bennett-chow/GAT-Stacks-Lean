/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Capturing connected bounded approximations from local Hausdorff estimates

In one ambient metric space, a compact portion of the limit admits a finite cover
by neighborhoods in which stage points lie close to the limit. The continuous
distance to the limit prevents a connected stage set from leaving this cover.
-/
open Set Filter Metric
open scoped Topology ENNReal
namespace Metric
variable {Z ι : Type*} [MetricSpace Z] {l : Filter ι} {L : Set Z} {p : Z} {R : ℝ}
  {A C : ι → Set Z} {x : ι → Z}

/-- A connected bounded piece of the stage containing a marked convergent point
is uniformly close to the limit if the buffered part of the limit is compact and
each of its points has a fixed neighborhood with one-sided local Hausdorff convergence. -/
theorem eventually_subset_thickening_of_preconnected
    (hp : p ∈ L) (hK : IsCompact (L ∩ closedBall p (R + 1))) (hx : Tendsto x l (𝓝 p))
    (hC : ∀ᶠ i in l, IsPreconnected (C i) ∧ x i ∈ C i ∧ C i ⊆ A i ∩ closedBall p R)
    (hloc : ∀ z ∈ L ∩ closedBall p (R + 1), ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∀ ε > 0, ∀ᶠ i in l, A i ∩ U ⊆ thickening ε L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, C i ⊆ thickening ε (L ∩ closedBall p (R + 1)) := by
  classical
  let K := L ∩ closedBall p (R + 1)
  have hp₀ : L.Nonempty := ⟨p,hp⟩
  choose U ho hmem hcap using fun z : K => hloc z z.2
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U ho (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hmem _⟩)
  obtain ⟨η,hη,hbuf⟩ := hK.exists_thickening_subset_open
    (isOpen_biUnion fun z _ => ho z) hT
  let d := min (min η ε) 1 / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hDη : 2*d ≤ η := by dsimp [d]; linarith [min_le_left η ε,min_le_left (min η ε) 1]
  have hDε : 2*d ≤ ε := by dsimp [d]; linarith [min_le_right η ε,min_le_left (min η ε) 1]
  have hD₁ : 2*d ≤ 1 := by dsimp [d]; linarith [min_le_right (min η ε) 1]
  have hnear (z : Z) (hz : z ∈ closedBall p R) (h : infDist z L ≤ d) :
      z ∈ thickening (2*d) K := by
    obtain ⟨y,hy,hzy⟩ := (infDist_lt_iff hp₀).mp (h.trans_lt (by linarith : d < 2*d))
    refine mem_thickening_iff.mpr ⟨y,⟨hy,?_⟩,hzy⟩
    exact (dist_triangle y z p).trans (by linarith [mem_closedBall.mp hz,dist_comm y z])
  have hall := (T.eventually_all).mpr fun z _ => hcap z d hd
  filter_upwards [hall,hC,hx.eventually (ball_mem_nhds p hd)] with i hi hci hxi
  intro z hz
  have hstart : infDist (x i) L < d := (infDist_le_dist_of_mem hp).trans_lt (mem_ball.mp hxi)
  have hend : infDist z L < d := by
    by_contra! hn
    obtain ⟨w,hw,hwd⟩ := hci.1.intermediate_value hci.2.1 hz
      (continuous_infDist_pt L).continuousOn ⟨hstart.le, hn⟩
    obtain ⟨j,hj,hU⟩ := mem_iUnion₂.mp (hbuf
      ((thickening_mono hDη K) (hnear w (hci.2.2 hw).2 hwd.le)))
    exact hwd.not_lt ((mem_thickening_iff_infDist_lt hp₀).mp (hi j hj ⟨(hci.2.2 hw).1,hU⟩))
  exact (thickening_mono hDε K) (hnear _ (hci.2.2 hz).2 hend.le)

/-- For approximations lying locally in specified chart pieces, finitely many
pieces cover the entire connected stage set in a prescribed bounded window.
The same statement gives approximation in the common ambient metric. -/
theorem eventually_finite_capture_of_preconnected {κ : Type*} {F : ι → κ → Set Z}
    (hp : p ∈ L) (hK : IsCompact (L ∩ closedBall p (R + 1))) (hx : Tendsto x l (𝓝 p))
    (hC : ∀ᶠ i in l, IsPreconnected (C i) ∧ x i ∈ C i ∧ C i ⊆ A i ∩ closedBall p R)
    (hloc : ∀ z ∈ L ∩ closedBall p (R + 1), ∃ j : κ, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∀ ε > 0, ∀ᶠ i in l, A i ∩ U ⊆ F i j ∩ thickening ε L) :
    ∃ T : Finset κ, ∀ ε > 0, ∀ᶠ i in l,
      C i ⊆ (⋃ j ∈ T, F i j) ∩ thickening ε (L ∩ closedBall p (R + 1)) := by
  classical
  let K := L ∩ closedBall p (R + 1)
  choose j U ho hmem hlocal using fun z : K => hloc z z.2
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U ho (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hmem _⟩)
  obtain ⟨η,hη,hbuf⟩ := hK.exists_thickening_subset_open
    (isOpen_biUnion fun z _ => ho z) hT
  have hh (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l, C i ⊆ thickening δ K :=
    eventually_subset_thickening_of_preconnected hp hK hx hC (fun z hz =>
      ⟨U ⟨z,hz⟩,ho _,hmem _,fun e he => (hlocal ⟨z,hz⟩ e he).mono fun _ h =>
        h.trans inter_subset_right⟩) hδ
  refine ⟨T.image j,?_⟩
  intro ε hε
  filter_upwards [hh η hη,hh ε hε,hC,T.eventually_all.mpr (fun z _ => hlocal z 1 zero_lt_one)]
    with i hηi hεi hci hfi
  intro w hw
  obtain ⟨z,hz,hU⟩ := mem_iUnion₂.mp (hbuf (hηi hw))
  exact ⟨mem_iUnion₂.mpr ⟨j z,Finset.mem_image_of_mem j hz,(hfi z hz ⟨(hci.2.2 hw).1,hU⟩).1⟩,
    hεi hw⟩

/-- If the local original estimates use the same fixed threshold throughout a
compact limit set, passing to the full captured stage set preserves that threshold. -/
theorem eventually_uniform_bound_of_compact_capture
    {Y : ι → Type*} {j : ∀ i, Y i → Z} {K : Set Z} (hK : IsCompact K)
    {D : ∀ i, Set (Y i)} {P : ∀ i, Y i → Prop}
    (hnear : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ D i, j i x ∈ thickening ε K)
    (hloc : ∀ z ∈ K, ∃ r > 0, ∀ᶠ i in l, ∀ x, dist (j i x) z < r → P i x) :
    ∀ᶠ i in l, ∀ x ∈ D i, P i x := by
  classical
  choose r hr hl using fun z : K => hloc z z.2
  let V (z : K) := ball (z : Z) (r z)
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩)
  obtain ⟨η,hη,hbuf⟩ := hK.exists_thickening_subset_open
    (isOpen_biUnion (fun _ _ => isOpen_ball)) hT
  filter_upwards [hnear η hη,T.eventually_all.mpr (fun z _ => hl z)] with i hi hi'
  intro x hx
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (hbuf (hi x hx))
  exact hi' z hz x (mem_ball.mp hzx)

/-- Positive local lower bounds on a compact limit give one uniform original
lower bound on any collection of stage points converging to that compact set in
one-sided Hausdorff distance. Each neighborhood has a fixed positive radius. -/
theorem exists_eventually_uniform_radius_of_compact_capture
    {Y : ι → Type*} {j : ∀ i, Y i → Z} {K : Set Z} (hK : IsCompact K)
    {D : ∀ i, Set (Y i)} {q : ∀ i, Y i → ℝ≥0∞}
    (hnear : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ D i, j i x ∈ thickening ε K)
    (hloc : ∀ z ∈ K, ∃ r > 0, ∀ᶠ i in l, ∀ x, dist (j i x) z < r → ENNReal.ofReal r < q i x) :
    ∃ r > 0, ∀ᶠ i in l, ∀ x ∈ D i, ENNReal.ofReal r < q i x := by
  classical
  choose r hr hl using fun z : K => hloc z z.2
  let V (z : K) := ball (z : Z) (r z)
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩)
  obtain ⟨η,hη,hbuf⟩ := hK.exists_thickening_subset_open
    (isOpen_biUnion (fun _ _ => isOpen_ball)) hT
  let W := insert 1 (T.image r)
  have hW : W.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let c := W.min' hW
  have hc : 0 < c := by
    have hmem := W.min'_mem hW
    rcases Finset.mem_insert.mp hmem with h | h
    · change 0 < W.min' hW
      rw [h]
      exact zero_lt_one
    · obtain ⟨z,_,h⟩ := Finset.mem_image.mp h
      change 0 < W.min' hW
      exact h ▸ hr z
  refine ⟨c,hc,?_⟩
  filter_upwards [hnear η hη,T.eventually_all.mpr (fun z _ => hl z)] with i hi hi'
  intro x hx
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (hbuf (hi x hx))
  exact (ENNReal.ofReal_le_ofReal (W.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem r hz)))).trans_lt (hi' z hz x (mem_ball.mp hzx))

end Metric
