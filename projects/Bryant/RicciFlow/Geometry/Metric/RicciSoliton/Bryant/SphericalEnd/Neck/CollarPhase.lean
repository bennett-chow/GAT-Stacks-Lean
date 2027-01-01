/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.SphereSeparation.BicollarHomotopy

/-!
# Circle-valued functions supported in collars

We use the clipped linear phase of the bicollar construction in Ziyang Qin's
`DifferentialGeometry.Topology.SphereSeparation.BicollarHomotopy`. In a simply
connected product collar, every supported circle-valued function has a real
lift on the chart. The lift is constant on each tail, and the integer difference
of the two constants is the multiple of the axial phase required for descent.
-/

open Set Filter Function Topology
open scoped Topology
noncomputable section

namespace BryantBlueprint.SphericalEnd
abbrev PhaseCircle := AddCircle (1 : ℝ)

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]

private theorem exists_extend_zero {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [Zero Y] (e : D → X) (he : IsOpenEmbedding e) (u : C(D, Y)) (hu : HasCompactSupport u) :
    ∃ v : C(X, Y), (∀ p, v (e p) = u p) ∧ ∀ x ∉ range e, v x = 0 := by
  classical
  let h := he.isEmbedding.toHomeomorph
  let f : C(range e, Y) := ⟨u ∘ h.symm, u.continuous.comp h.symm.continuous⟩
  have hs : HasCompactSupport f := hu.comp_homeomorph h.symm
  refine ⟨⟨Subtype.val.extend f 0,
    HasCompactSupport.continuous_extend_zero he.isOpen_range f.continuous hs⟩, ?_, ?_⟩
  · intro p
    change Subtype.val.extend f 0 (⟨e p, mem_range_self p⟩ : range e).val = _
    rw [Subtype.val_injective.extend_apply]
    simp [f, h]
  · intro x hx
    apply Function.extend_apply'
    rintro ⟨p, rfl⟩
    exact hx p.property

/-- The clipped axial coordinate with values in the unit interval. -/
def collarPhase (z : ℝ) := min 1 (max 0 ((z + 1) / 2))

theorem collarPhase_continuous : Continuous collarPhase :=
  continuous_const.min (continuous_const.max ((continuous_id.add continuous_const).div_const 2))

theorem collarPhase_of_le {z : ℝ} (hz : z ≤ -1) : collarPhase z = 0 := by
  simp [collarPhase, max_eq_left (show (z + 1) / 2 ≤ 0 by linarith)]

theorem collarPhase_of_ge {z : ℝ} (hz : 1 ≤ z) : collarPhase z = 1 :=
  min_eq_left ((show 1 ≤ (z + 1) / 2 by linarith).trans (le_max_right _ _))

/-- A circle map that records a single passage through the middle of a product collar. -/
theorem exists_collarPhaseMap [T2Space A] [CompactSpace A] (e : A × ℝ → X)
    (he : IsOpenEmbedding e) :
    ∃ q : C(X, PhaseCircle), (∀ p, q (e p) = (collarPhase p.2 : PhaseCircle)) ∧
      ∀ x ∉ range e, q x = 0 := by
  let u : C(A × ℝ, PhaseCircle) := ⟨fun p => (collarPhase p.2 : PhaseCircle),
    (AddCircle.continuous_mk' _).comp (collarPhase_continuous.comp continuous_snd)⟩
  refine exists_extend_zero e he u (HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_)
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  by_contra h
  rcases not_and_or.mp h with h | h
  · exact hp (by change (collarPhase p.2 : PhaseCircle) = 0
                 rw [collarPhase_of_le (le_of_not_ge h), AddCircle.coe_zero])
  · exact hp (by change (collarPhase p.2 : PhaseCircle) = 0
                 rw [collarPhase_of_ge (le_of_not_ge h), AddCircle.coe_period])

private theorem constant_lift_on {Y : Type*} [TopologicalSpace Y] {U : Set Y}
    (hU : IsPreconnected U) (θ : C(Y, ℝ)) {p : Y} (hp : p ∈ U)
    (hzero : ∀ y ∈ U, (θ y : PhaseCircle) = 0) :
    ∀ y ∈ U, θ y = θ p := by
  apply (AddCircle.isCoveringMap_coe (1 : ℝ)).eqOn_of_comp_eqOn hU
    θ.continuous.continuousOn continuousOn_const
  · exact fun y hy => (hzero y hy).trans (hzero p hp).symm
  · exact hp
  · rfl

/-- Every circle map supported in a bounded subcollar differs from an integer
multiple of the axial phase by the reduction of a global continuous real function.
No smoothness of the maps or transversality of the two central slices is required. -/
theorem exists_real_difference_collarPhase
    [T2Space A] [CompactSpace A] [ConnectedSpace A] [SimplyConnectedSpace (A × ℝ)]
    [LocallyPathConnectedSpace (A × ℝ)] (e : A × ℝ → X) (he : IsOpenEmbedding e)
    (q u : C(X, PhaseCircle)) (hq : ∀ p, q (e p) = (collarPhase p.2 : PhaseCircle))
    (hqout : ∀ x ∉ range e, q x = 0) {R : ℝ} (hR : 1 ≤ R)
    (hu : support u ⊆ e '' (univ ×ˢ Ioo (-R) R)) :
    ∃ (k : ℤ) (d : C(X, ℝ)), ∀ x, u x = (d x : PhaseCircle) + k • q x := by
  classical
  let a : A := Classical.arbitrary A
  let U := (univ : Set A) ×ˢ Iic (-R)
  let V := (univ : Set A) ×ˢ Ici R
  have outside (p : A × ℝ) (hp : p.2 ∉ Ioo (-R) R) : u (e p) = 0 := by
    apply notMem_support.mp
    intro h
    obtain ⟨p', hp', heq⟩ := hu h
    exact hp (he.injective heq ▸ hp'.2)
  let f : C(A × ℝ, PhaseCircle) := u.comp ⟨e, he.continuous⟩
  have hlo (p) (hp : p ∈ U) : f p = 0 := outside p (fun h => h.1.not_ge hp.2)
  have hhi (p) (hp : p ∈ V) : f p = 0 := outside p (fun h => h.2.not_ge hp.2)
  have ha : (a, -R) ∈ U := ⟨mem_univ _, show -R ≤ -R from le_rfl⟩
  have hb : (a, R) ∈ V := ⟨mem_univ _, show R ≤ R from le_rfl⟩
  obtain ⟨θ, ⟨hθa, hθ⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f (a, -R) 0 (by rw [hlo _ ha, AddCircle.coe_zero])
  have hθlo := constant_lift_on (isPreconnected_univ.prod isPreconnected_Iic) θ ha
    (fun p hp => (congrFun hθ p).trans (hlo _ hp))
  have hθhi := constant_lift_on (isPreconnected_univ.prod isPreconnected_Ici) θ hb
    (fun p hp => (congrFun hθ p).trans (hhi _ hp))
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    ((congrFun hθ (a, R)).trans (hhi _ hb))
  let d₀ : C(A × ℝ, ℝ) := ⟨fun p => θ p - k • collarPhase p.2,
    θ.continuous.sub ((collarPhase_continuous.comp continuous_snd).const_smul k)⟩
  have hd₀ : HasCompactSupport d₀ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod
      (isCompact_Icc (a := -R) (b := R)))
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    rcases not_and_or.mp h with h | h
    · have hle : p.2 ≤ -R := le_of_not_ge h
      apply hp
      change θ p - k • collarPhase p.2 = 0
      rw [hθlo _ ⟨mem_univ _, hle⟩, hθa, collarPhase_of_le (hle.trans (neg_le_neg hR))]
      simp
    · have hle : R ≤ p.2 := le_of_not_ge h
      apply hp
      change θ p - k • collarPhase p.2 = 0
      rw [hθhi _ ⟨mem_univ _, hle⟩, collarPhase_of_ge (hR.trans hle), hk, sub_self]
  obtain ⟨d, hd, hdout⟩ := exists_extend_zero e he d₀ hd₀
  refine ⟨k, d, fun x => ?_⟩
  by_cases hx : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx
    rw [hd, hq]
    change u (e p) = ((θ p - k • collarPhase p.2 : ℝ) : PhaseCircle) + _
    rw [AddCircle.coe_sub, AddCircle.coe_zsmul, sub_add_cancel]
    exact (congrFun hθ p).symm
  · have hux : u x = 0 := notMem_support.mp fun h => hx ((image_subset_range _ _) (hu h))
    rw [hux, hdout x hx, hqout x hx, AddCircle.coe_zero, smul_zero, add_zero]

end BryantBlueprint.SphericalEnd
