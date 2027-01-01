/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap

/-!
# Exact stopped regions in the actual limit image

A finite trajectory entering the larger stopped ball is stationary thereafter.
The limit range on the smaller stopped ball agrees exactly with the actual
finite image. The reverse inclusion uses freezing of the same seed point;
the forward inclusion uses convergence and closedness of the finite image.
-/
open Set Metric Filter
open scoped NNReal Topology
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A seed trajectory already inside the larger stopped ball has reached its
actual limit. The same finite source point is retained. Eventual constancy
suffices, so no global smallness assumption is needed. -/
theorem limitMap_eq_finiteMap_of_mem_stopped_ball (n : ℕ)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4)
    (a : L 0 ((c 0 + 2) / 2)) (ha : d.finiteMap hF n a ∈ ball x (c x / 20)) :
    d.limitMap hF a = d.finiteMap hF n a := by
  have hfix (m : ℕ) (hnm : n ≤ m) : d.finiteMap hF m a = d.finiteMap hF n a := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      change d.squash hF m (d.finiteMap hF m a) = d.finiteMap hF n a
      rw [ih]
      exact d.squash_eqOn_id_of_le_stage hF hnm hx hscale ha
  have hevent : (fun m => d.finiteMap hF m a) =ᶠ[atTop]
      (fun _ : ℕ => d.finiteMap hF n a) :=
    (eventually_ge_atTop n).mono fun m hm => hfix m hm
  have hlim : Tendsto (fun m => d.finiteMap hF m a) atTop
      (𝓝 (d.finiteMap hF n a)) := tendsto_const_nhds.congr' hevent.symm
  exact hlim.limUnder_eq

/-- On the smaller stopped ball, the actual limit range is exactly the actual
finite image. The graph theorem supplies the finite no-inflow estimate, so no
additional displacement or injectivity assumption is needed here. -/
theorem range_limitMap_inter_ball_eq_finiteImage
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4) :
    range (d.limitMap hF) ∩ ball x (c x / 40) =
      d.finiteImage hF n ∩ ball x (c x / 40) := by
  have ht : 0 < 2 * (1 / 1000 : ℝ) ^ n := by positivity
  have hball : ball x (c x / 40) ⊆ ball x (c x / 20) :=
    ball_subset_ball (by linarith)
  apply Subset.antisymm
  · rintro z ⟨⟨a, rfl⟩, hz⟩
    refine ⟨?_, hz⟩
    have hlim := d.finiteMap_tendsto_limitMap hF hsmall a
    apply (d.finiteImage_isClosed hF n).mem_of_tendsto hlim
    filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz), eventually_ge_atTop n]
      with m hm hnm
    have hmem : d.finiteMap hF m a ∈ d.finiteImage hF m ∩ ball x (c x / 40) :=
      ⟨mem_image_of_mem (d.finiteMap hF m) a.property, hm⟩
    rw [d.finiteImage_inter_ball_eq_of_scale_le hF hsmall hnm hx hscale] at hmem
    exact hmem.1
  · rintro z ⟨⟨a, ha, rfl⟩, hz⟩
    refine ⟨⟨⟨a, ha⟩, ?_⟩, hz⟩
    exact d.limitMap_eq_finiteMap_of_mem_stopped_ball hF n hx hscale
      ⟨a, ha⟩ (hball hz)

end Reifenberg.CutoffData
