/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CollarTransfer
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Separation by the central slices of escaping nested collars

It suffices to lift the collar phase over the compact union of two paths. A
path avoiding the middle slice would return between the two ends of a short
transverse segment. Lifting on this compact union forces the return path to
cross a half-integer, and therefore to meet the middle slice.
-/

open Filter Set Function Topology
open scoped Topology
noncomputable section

namespace BryantBlueprint.SphericalEnd

variable {A X T : Type*} [TopologicalSpace A] [TopologicalSpace X]

private theorem half_ne_zero_mod_one : ((1 / 2 : ℝ) : PhaseCircle) ≠ 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  intro h
  have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (x := (1 / 2 : ℝ)) (y := (0 : ℝ)) (by norm_num) (by norm_num)).mp h
  norm_num at hh

private theorem zero_of_phase_eq_half {z : ℝ}
    (hz : (collarPhase z : PhaseCircle) = ((1 / 2 : ℝ) : PhaseCircle)) : z = 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hle : collarPhase z ≤ 1 := min_le_left _ _
  have hlt : collarPhase z < 1 := lt_of_le_of_ne hle fun h => by
    rw [h, AddCircle.coe_period] at hz
    exact half_ne_zero_mod_one hz.symm
  have hnn : 0 ≤ collarPhase z := le_min zero_le_one (le_max_left _ _)
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (x := collarPhase z) (y := 1 / 2) ⟨hnn, by simpa using hlt⟩ (by norm_num)).mp hz
  unfold collarPhase at h
  rcases min_cases 1 (max 0 ((z + 1) / 2)) with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at h
    norm_num at h
  · rw [he] at h
    rcases max_cases 0 ((z + 1) / 2) with ⟨he', _⟩ | ⟨he', _⟩ <;> linarith

omit [TopologicalSpace A] in
private theorem mem_middle_of_phase {e : A × ℝ → X} {q : C(X, PhaseCircle)}
    (hq : ∀ p, q (e p) = (collarPhase p.2 : PhaseCircle))
    (hout : ∀ x ∉ range e, q x = 0) {x : X} (hx : q x = ((1 / 2 : ℝ) : PhaseCircle)) :
    x ∈ range (fun y => e (y, 0)) := by
  by_cases h : x ∈ range e
  · obtain ⟨⟨y, z⟩, rfl⟩ := h
    have hz : z = 0 := zero_of_phase_eq_half ((hq (y, z)).symm.trans hx)
    exact ⟨y, by rw [hz]⟩
  · exact (half_ne_zero_mod_one (hx.symm.trans (hout x h))).elim

/-- A compactly liftable collar phase forces every path between the two
opposite ends of a transverse segment to meet its central slice. -/
theorem path_meets_middle_of_compact_lifts (e : A × ℝ → X) (he : Continuous e)
    (q : C(X, PhaseCircle)) (hq : ∀ p, q (e p) = (collarPhase p.2 : PhaseCircle))
    (hout : ∀ x ∉ range e, q x = 0) (hL : ∀ K : Set X, IsCompact K → HasRealLiftOn q K)
    (a : A) (γ : Path (e (a, -1)) (e (a, 1))) : ∃ t, γ t ∈ range (fun y => e (y, 0)) := by
  let axial : ℝ → X := fun u => e (a, u)
  have hac : Continuous axial := he.comp (continuous_const.prodMk continuous_id)
  let K := (axial '' Icc (-1 : ℝ) 1) ∪ range γ
  have hK : IsCompact K := (isCompact_Icc.image hac).union (isCompact_range γ.continuous)
  obtain ⟨θ, hθ⟩ := hL K hK
  let A₀ : Icc (-1 : ℝ) 1 → K := fun z => ⟨axial z, Or.inl (mem_image_of_mem axial z.2)⟩
  let Γ : unitInterval → K := fun t => ⟨γ t, Or.inr (mem_range_self t)⟩
  have hA₀ : Continuous A₀ := (hac.comp continuous_subtype_val).subtype_mk _
  have hΓ : Continuous Γ := γ.continuous.subtype_mk _
  let l : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let r : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let θ₀ := θ (A₀ l)
  have hθ₀ : (θ₀ : PhaseCircle) = 0 := by
    rw [show θ₀ = θ (A₀ l) from rfl, hθ]
    exact (hq (a, -1)).trans (by rw [collarPhase_of_le le_rfl, AddCircle.coe_zero])
  have hlift (z : Icc (-1 : ℝ) 1) : ((θ (A₀ z) - θ₀ : ℝ) : PhaseCircle) =
      (collarPhase z : PhaseCircle) := by rw [AddCircle.coe_sub, hθ₀, sub_zero, hθ]; exact hq _
  let : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hequal : (fun z => θ (A₀ z) - θ₀) =
      (fun z : Icc (-1 : ℝ) 1 => collarPhase (z : ℝ)) := by
    apply (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      ((θ.continuous.comp hA₀).sub continuous_const)
      (collarPhase_continuous.comp continuous_subtype_val) (funext hlift) l
    change θ₀ - θ₀ = collarPhase (-1)
    rw [sub_self, collarPhase_of_le le_rfl]
  have hg0 : Γ 0 = A₀ l := Subtype.ext γ.source
  have hg1 : Γ 1 = A₀ r := Subtype.ext γ.target
  let v := fun t => θ (Γ t) - θ₀
  have hv : Continuous v := (θ.continuous.comp hΓ).sub continuous_const
  have h0 : v 0 = 0 := by change θ (Γ 0) - θ₀ = 0; rw [hg0, sub_self]
  have h1 : v 1 = 1 := by
    change θ (Γ 1) - θ₀ = 1
    rw [hg1]
    exact (congrFun hequal r).trans (collarPhase_of_ge le_rfl)
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hv
    (show (1 / 2 : ℝ) ∈ Icc (v 0) (v 1) by rw [h0, h1]; norm_num)
  refine ⟨t, mem_middle_of_phase hq hout ?_⟩
  have hl : ((v t : ℝ) : PhaseCircle) = q (γ t) := by
    change ((θ (Γ t) - θ₀ : ℝ) : PhaseCircle) = _
    rw [AddCircle.coe_sub, hθ₀, sub_zero, hθ]
  rw [← hl, ht]

/-- Central sections of escaping locally nested simply connected collars separate.
This applies on a smooth regular locus. It needs no prior information about
the number of ends or the fundamental group of the ambient manifold. -/
theorem not_isPreconnected_compl_middle_of_escaping_collars
    [T2Space X] [LocallyPathConnectedSpace X] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [SimplyConnectedSpace (A × ℝ)] [LocallyPathConnectedSpace (A × ℝ)]
    [TopologicalSpace T] [PreconnectedSpace T]
    (e : T → A × ℝ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hnest : ∀ i, ∀ᶠ j in 𝓝 i,
      collarBand (e i) ⊆ range (e j) ∧ collarBand (e j) ⊆ range (e i))
    (hesc : ∀ K : Set X, IsCompact K → ∃ j, Disjoint K (collarBand (e j)))
    (i : T) : ¬ IsPreconnected (range (fun y => e i (y, 0)))ᶜ := by
  classical
  choose q hq hout using fun j => exists_collarPhaseMap (e j) (he j)
  have hlift (K : Set X) (hK : IsCompact K) := hasRealLiftOn_of_escaping_collars
    e he hnest hesc q hq hout hK i
  let a : A := Classical.arbitrary A
  let S := range (fun y => e i (y, 0))
  have hm (t : ℝ) (ht : t ≠ 0) : e i (a, t) ∈ Sᶜ := by
    rintro ⟨y, hy⟩
    exact ht (congrArg Prod.snd ((he i).injective hy)).symm
  have hc : IsCompact S := isCompact_range ((he i).continuous.comp
    (continuous_id.prodMk continuous_const))
  intro hpre
  have hconn : IsConnected Sᶜ := ⟨⟨_, hm (-1) (by norm_num)⟩, hpre⟩
  have hpath := (hc.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hconn).joinedIn
    _ (hm (-1) (by norm_num)) _ (hm 1 one_ne_zero)
  obtain ⟨t, ht⟩ := path_meets_middle_of_compact_lifts _ (he i).continuous _ (hq i)
    (hout i) hlift a hpath.somePath
  exact hpath.somePath_mem t ht

end BryantBlueprint.SphericalEnd
