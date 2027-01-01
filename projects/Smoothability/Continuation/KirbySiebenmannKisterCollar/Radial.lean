import Continuation.KirbySiebenmannKisterDeformation.Radial

/-! A whole-model compression with a fixed positive ball throughout its straightening. -/
noncomputable section
open Set Metric Topology
open scoped unitInterval
namespace Smoothability

/-- At time zero the actual map compresses the entire model into the open ball of radius 2a.
Every member fixes the closed a-ball and is an open embedding; at every positive time it is
onto, and at time one it equals the identity. -/
theorem exists_radial_ball_shrink_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) :
    ∃ F : C(I, C(E, E)), (∀ t, IsOpenEmbedding (F t) ∧ F t 0 = 0) ∧
      (∀ v, ‖F 0 v‖ < 2 * a) ∧ (∀ t v, ‖v‖ ≤ a → F t v = v) ∧
      F 1 = ContinuousMap.id E ∧ ∀ t : I, 0 < (t : ℝ) → Function.Surjective (F t) := by
  let ρ : ℝ → ℝ := fun s => min s a + (a - a ^ 2 / max s a)
  have hdiv : a ^ 2 / a = a := by simp [pow_two, ha.ne']
  have hsmall (s : ℝ) (hs : s ≤ a) : ρ s = s := by
    simp [ρ, min_eq_left hs, max_eq_right hs, hdiv]
  have hlarge (s : ℝ) (hs : a ≤ s) : ρ s = 2 * a - a ^ 2 / s := by
    dsimp [ρ]
    rw [min_eq_right hs, max_eq_left hs]
    ring
  have hzero := hsmall 0 ha.le
  have hmono : StrictMonoOn ρ (Ici 0) := by
    intro s _ t _ hst
    by_cases ht : t ≤ a
    · simpa only [hsmall s (hst.le.trans ht), hsmall t ht] using hst
    have hat : a < t := lt_of_not_ge ht
    rw [hlarge t hat.le]
    by_cases hs : s ≤ a
    · rw [hsmall s hs]
      have hd := div_lt_div_of_pos_left (sq_pos_of_pos ha) ha hat
      rw [hdiv] at hd
      linarith
    · have has : a < s := lt_of_not_ge hs
      rw [hlarge s has.le]
      exact sub_lt_sub_left
        (div_lt_div_of_pos_left (sq_pos_of_pos ha) (ha.trans has) hst) _
  have hmax (s : ℝ) : max s a ≠ 0 := (ha.trans_le (le_max_right s a)).ne'
  have hcont : Continuous ρ :=
    (continuous_id.min continuous_const).add (continuous_const.sub
      (continuous_const.div (continuous_id.max continuous_const) hmax))
  let f : C(Unit, C(ℝ, ℝ)) := ContinuousMap.const _ ⟨ρ, hcont⟩
  have hz (p : Unit) : f p 0 = 0 := hzero
  have hm (p : Unit) : StrictMonoOn (f p) (Ici 0) := hmono
  let F : C(I, C(E, E)) := (RadialStraightening.family f hz hm).comp
    (⟨fun t => ((), t), continuous_const.prodMk continuous_id⟩ : C(I, Unit × I))
  refine ⟨F, fun t => ⟨RadialStraightening.isOpenEmbedding_family f hz hm ((), t),
    RadialStraightening.family_zero f hz hm ((), t)⟩, ?_, ?_,
    RadialStraightening.family_end f hz hm (),
    RadialStraightening.surjective_family_of_pos f hz hm ()⟩
  · intro v
    have he : F 0 = RadialReparametrization.family f hz hm () :=
      RadialStraightening.family_start f hz hm ()
    rw [he]
    change ‖RadialReparametrization.map ρ v‖ < 2 * a
    rw [RadialReparametrization.norm_map ρ hzero hmono]
    by_cases hv : ‖v‖ ≤ a
    · rw [hsmall _ hv]
      linarith
    · have hav : a < ‖v‖ := lt_of_not_ge hv
      rw [hlarge _ hav.le]
      linarith [div_pos (sq_pos_of_pos ha) (ha.trans hav)]
  · intro t v hv
    by_cases h0 : v = 0
    · subst v
      exact RadialStraightening.family_zero f hz hm ((), t)
    have he := RadialStraightening.family_apply (E := E) f hz hm () t v
    change F t v = _ at he
    change F t v = v
    rw [he]
    change (((1 - (t : ℝ)) * ρ ‖v‖ + (t : ℝ) * ‖v‖) / ‖v‖) • v = v
    rw [hsmall _ hv, show (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) * ‖v‖ = ‖v‖ by ring,
      div_self (norm_ne_zero_iff.mpr h0), one_smul]

end Smoothability
