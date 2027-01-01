import TwoRadius.MetricRay
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set Filter Topology
noncomputable section
namespace TwoRadius.Orbit

private theorem inward_bound {y J : ℝ → ℝ} {k L : ℝ}
    (reg : ∀ t, k≤t → DifferentiableAt ℝ y t)
    (weight : ∀ t, k<t → J t<0 → deriv y t≤0)
    (force : ∀ t, k<t → 0<deriv J t)
    (flux : Tendsto J atTop (𝓝 0)) (lim : Tendsto y atTop (𝓝 L)) : L≤y k := by
  have inc : StrictMonoOn J (Ioi k) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun t ht => (differentiableAt_of_deriv_ne_zero (force t ht).ne').continuousAt.continuousWithinAt
    · rwa [isOpen_Ioi.interior_eq]
  have neg {t : ℝ} (ht : k<t) : J t<0 := by
    have h1 : t<t+1 := by linarith
    apply (inc ht (ht.trans h1) h1).trans_le
    apply ge_of_tendsto flux
    filter_upwards [eventually_ge_atTop (t+1)] with j hj using inc.monotoneOn (ht.trans h1) ((ht.trans h1).trans_le hj) hj
  have anti : AntitoneOn y (Ici k) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht => (reg t ht).continuousAt.continuousWithinAt)
    · rw [interior_Ici]; exact fun t ht => (reg t ht.le).differentiableWithinAt
    · rw [interior_Ici]; exact fun t ht => weight t ht (neg ht)
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop k] with t ht using anti (show k∈Ici k by simp) ht ht

/-- On any ray starting at s, two positive limiting gaps propagate inward
if both weighted derivatives have positive derivative whenever both gaps
are positive. No ordering is prescribed at s or at the singular orbit. -/
theorem inward_two_gaps {y z J K : ℝ → ℝ} {s Y Z : ℝ}
    (yr : ∀ t, s≤t → DifferentiableAt ℝ y t) (zr : ∀ t, s≤t → DifferentiableAt ℝ z t)
    (yw : ∀ t, s<t → J t<0 → deriv y t≤0) (zw : ∀ t, s<t → K t<0 → deriv z t≤0)
    (force : ∀ t, s<t → 0<y t → 0<z t → 0<deriv J t ∧ 0<deriv K t)
    (Jend : Tendsto J atTop (𝓝 0)) (Kend : Tendsto K atTop (𝓝 0))
    (ylim : Tendsto y atTop (𝓝 Y)) (zlim : Tendsto z atTop (𝓝 Z)) (pY : 0<Y) (pZ : 0<Z) :
    Y≤y s ∧ Z≤z s := by
  have bounds {k : ℝ} (hk : s≤k) (good : ∀ t, k<t → 0<y t ∧ 0<z t) : Y≤y k ∧ Z≤z k := by
    have pos (t : ℝ) (ht : k<t) := force t (hk.trans_lt ht) (good t ht).1 (good t ht).2
    exact ⟨inward_bound (fun t ht => yr t (hk.trans ht)) (fun t ht => yw t (hk.trans_lt ht))
      (fun t ht => (pos t ht).1) Jend ylim,
      inward_bound (fun t ht => zr t (hk.trans ht)) (fun t ht => zw t (hk.trans_lt ht))
      (fun t ht => (pos t ht).2) Kend zlim⟩
  apply bounds le_rfl
  intro t ht; by_contra bad
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((ylim.eventually (lt_mem_nhds pY)).and (zlim.eventually (lt_mem_nhds pZ)))
  have htT : t<T := lt_of_not_ge fun h => bad (hT t h)
  let S := {x : ℝ | min (y (max s x)) (z (max s x))≤0}
  have cont (u : ℝ → ℝ) (reg : ∀ t, s≤t → DifferentiableAt ℝ u t) :
      Continuous (fun x => u (max s x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (reg _ (le_max_left s x)).continuousAt.comp (continuous_const.max continuous_id).continuousAt
  have closed : IsClosed S := isClosed_le ((cont y yr).min (cont z zr)) continuous_const
  have mem : t∈Icc t T ∩ S := by
    refine ⟨⟨le_rfl,htT.le⟩,?_⟩
    change min (y (max s t)) (z (max s t))≤0
    rwa [max_eq_right ht.le,← not_lt,lt_min_iff]
  obtain ⟨k,hk,last⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest ⟨t,mem⟩
  have sk := ht.le.trans hk.1.1
  have good (v : ℝ) (hv : k<v) : 0<y v ∧ 0<z v := by
    by_cases h : T≤v
    · exact hT v h
    · by_contra hh
      apply hv.not_ge (last (show v∈Icc t T ∩ S from ⟨⟨hk.1.1.trans hv.le,le_of_not_ge h⟩,?_⟩))
      change min (y (max s v)) (z (max s v))≤0
      rwa [max_eq_right (sk.trans hv.le),← not_lt,lt_min_iff]
  have bk := bounds sk good
  have hkbad := hk.2
  change min (y (max s k)) (z (max s k))≤0 at hkbad
  rw [max_eq_right sk] at hkbad
  exact hkbad.not_gt (lt_min (pY.trans_le bk.1) (pZ.trans_le bk.2))

end TwoRadius.Orbit
