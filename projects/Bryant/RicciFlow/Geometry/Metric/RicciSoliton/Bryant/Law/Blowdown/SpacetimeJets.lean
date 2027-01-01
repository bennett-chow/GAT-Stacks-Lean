/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothLimits
import DifferentialGeometry.Analysis.Calculus.Compactness.EventuallyBounded

/-! # Spatial jets at moving times

A jointly converging sequence of values with uniform bounds for all spatial
derivatives converges jointly in every spatial derivative. For a moving time
sequence, we freeze time separately in each member and apply Ziyang Qin's spatial
compactness and uniqueness theorems. No time derivative of a spatial jet is
needed.
-/

noncomputable section
open Set Filter Topology Metric
open scoped Topology ContDiff
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Local bounds for every order of spatial derivative on compact subsets of
an open spacetime domain. The threshold index can depend on the compact set
and on the derivative order. -/
def SpacetimeSpatialBounds (D : Set (ℝ × E)) (f : ℕ → ℝ → E → F) : Prop :=
  ∀ k : ℕ, ∀ K : Set (ℝ × E), IsCompact K → K ⊆ D → ∃ C : ℝ, ∀ᶠ n in atTop,
    ∀ p ∈ K, ‖iteratedFDeriv ℝ k (f n p.1) p.2‖ ≤ C

private theorem smooth_limit_of_slice {W : Set E} (hW : IsOpen W) (f : ℕ → E → F) (u : E → F)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) W)
    (hb : ∀ k : ℕ, ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C)
    (hv : ∀ x ∈ W, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ContDiffOn ℝ ∞ u W := by
  obtain ⟨σ, v, hσ, hs, hc⟩ := exists_cInf_subseq_on_of_eventually_bdd hW f hf hb
  apply hs.congr
  intro y hy
  have ht := (tendstoUniformlyOn_of_cPConvergence (hc {y} isCompact_singleton
    (Set.singleton_subset_iff.mpr hy) 0)).tendsto_at (Set.mem_singleton y)
  exact tendsto_nhds_unique ((hv y hy).comp hσ.tendsto_atTop) ht

/-- A space slice of the joint value limit is smooth on its open domain. -/
theorem spatially_smooth_joint_limit {D : Set (ℝ × E)} (hD : IsOpen D)
    (f : ℕ → ℝ → E → F) (u : ℝ → E → F)
    (hf : ∀ n t, ContDiffOn ℝ ∞ (f n t) {x | (t,x) ∈ D}) (hb : SpacetimeSpatialBounds D f)
    (hv : ∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => f q.1 q.2.1 q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (u p.1 p.2))) (t : ℝ) :
    ContDiffOn ℝ ∞ (u t) {x | (t,x) ∈ D} := by
  apply smooth_limit_of_slice (hD.preimage (continuous_const.prodMk continuous_id)) (fun n => f n t)
    _ (fun n => hf n t)
  · intro k K hK hKW
    obtain ⟨C,hC⟩ := hb k ({t} ×ˢ K) (isCompact_singleton.prod hK) (fun p hp => by
      rcases p with ⟨s,y⟩
      obtain ⟨rfl,hy⟩ := hp
      exact hKW hy)
    exact ⟨C, hC.mono fun _ h y hy => h (t,y) ⟨rfl,hy⟩⟩
  · intro y hy
    exact (hv (t,y) hy).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- Joint convergence of spatial jets at every interior spacetime point.
Both space and time are allowed to move with the sequence index. -/
theorem spatial_jet_joint_limit {D : Set (ℝ × E)} (hD : IsOpen D)
    (f : ℕ → ℝ → E → F) (u : ℝ → E → F)
    (hf : ∀ n t, ContDiffOn ℝ ∞ (f n t) {x | (t,x) ∈ D}) (hb : SpacetimeSpatialBounds D f)
    (hv : ∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => f q.1 q.2.1 q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (u p.1 p.2))) (k : ℕ) (p : ℝ × E) (hp : p ∈ D) :
    Tendsto (fun q : ℕ × (ℝ × E) => iteratedFDeriv ℝ k (f q.1 q.2.1) q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ k (u p.1) p.2)) := by
  classical
  obtain ⟨R,hR,hRD⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hp)
  let W := ball p.2 R
  have hW : IsOpen W := isOpen_ball
  let T := closedBall p.1 R
  have hbox {t : ℝ} (ht : t ∈ T) {x : E} (hx : x ∈ W) : (t,x) ∈ D := by
    apply hRD
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le ht (le_of_lt hx)
  have hpt : p.1 ∈ T := mem_closedBall_self hR.le
  have hu : ContDiffOn ℝ ∞ (u p.1) W :=
    (spatially_smooth_joint_limit hD f u hf hb hv p.1).mono (fun _ hx => hbox hpt hx)
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro a ha
  have hidx : Tendsto (fun n => (a n).1) atTop atTop := tendsto_fst.comp ha
  have hz : Tendsto (fun n => (a n).2) atTop (𝓝 p) := tendsto_snd.comp ha
  have ht : Tendsto (fun n => (a n).2.1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hz
  have hx : Tendsto (fun n => (a n).2.2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hz
  let t (n : ℕ) := if (a n).2.1 ∈ T then (a n).2.1 else p.1
  have htT (n) : t n ∈ T := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact hpt
  have heq : t =ᶠ[atTop] fun n => (a n).2.1 := by
    filter_upwards [ht (closedBall_mem_nhds _ hR)] with n hn
    have hh : (a n).2.1 ∈ T := hn
    simp [t, hh]
  have htc := ht.congr' heq.symm
  let g n := f (a n).1 (t n)
  have hg n : ContDiffOn ℝ ∞ (g n) W := (hf _ _).mono (fun _ h => hbox (htT n) h)
  have hgB : ∀ j : ℕ, ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (g n) y‖ ≤ C := by
    intro j K hK hKW
    obtain ⟨C,hC⟩ := hb j (T ×ˢ K) ((isCompact_closedBall _ _).prod hK)
      (fun q hq => hbox hq.1 (hKW hq.2))
    refine ⟨C, ?_⟩
    filter_upwards [hidx hC] with n hn
    exact fun y hy => hn (t n,y) ⟨htT n,hy⟩
  have hpoint (y : E) (hy : y ∈ W) : Tendsto (fun n => g n y) atTop (𝓝 (u p.1 y)) :=
    (hv (p.1,y) (hbox hpt hy)).comp (hidx.prodMk (htc.prodMk_nhds tendsto_const_nhds))
  have hc := mapCInfConvergenceOnCompacts_of_pointwise_of_local_jet_bounds hW g (u p.1) hg
    (exists_iteratedFDeriv_bound_of_eventually_bounded hW hg hgB) hpoint
  let K := closedBall p.2 (R / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKW : K ⊆ W := fun _ hy => lt_of_le_of_lt hy (half_lt_self hR)
  have hmem : p.2 ∈ K := mem_closedBall_self (half_pos hR).le
  have hKu := (hc.tendstoUniformlyOn_iteratedFDeriv hW hK hKW hg hu k).tendsto_comp
    ((ContinuousOn.continuousOn_iteratedFDeriv hu hW (by exact_mod_cast le_top)).mono hKW p.2 hmem)
    (tendsto_nhdsWithin_iff.mpr ⟨hx,hx (closedBall_mem_nhds _ (half_pos hR))⟩)
  apply hKu.congr'
  filter_upwards [heq] with n hn
  change iteratedFDeriv ℝ k (f (a n).1 (t n)) (a n).2.2 = _
  rw [hn]
  rfl

end BryantLaw
