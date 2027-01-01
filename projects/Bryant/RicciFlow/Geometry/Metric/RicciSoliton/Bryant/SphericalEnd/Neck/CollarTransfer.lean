/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CollarPhase
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact

/-!
# Transport of real lifts through locally nested collars

Every compact set misses one of the escaping collars. Its phase therefore
lifts to a real function on that compact set. A change of collars preserves
liftability in both directions, by expressing each phase as an integer multiple
of the other modulo a continuous real function. Connectedness propagates this
property to the whole family.
-/

open Filter Set Function Topology
open scoped Topology
noncomputable section

namespace BryantBlueprint.SphericalEnd

variable {A X T : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]

/-- The closed middle band where the axial phase of a collar can be nonzero. -/
def collarBand (e : A × ℝ → X) : Set X := e '' (univ ×ˢ Icc (-1 : ℝ) 1)

/-- A phase restricted to a set lifts through the covering of the circle by the real line. -/
def HasRealLiftOn (q : C(X, PhaseCircle)) (K : Set X) : Prop :=
  ∃ θ : C(K, ℝ), ∀ x : K, (θ x : PhaseCircle) = q x.val

omit [TopologicalSpace A] [T2Space X] in
private theorem support_phase_subset_band (e : A × ℝ → X) (q : C(X, PhaseCircle))
    (hq : ∀ p, q (e p) = (collarPhase p.2 : PhaseCircle)) (ho : ∀ x ∉ range e, q x = 0) :
    support q ⊆ collarBand e := by
  intro x hx
  by_cases hx' : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx'
    refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
    by_contra h
    rcases not_and_or.mp h with h | h
    · exact hx ((hq p).trans (by rw [collarPhase_of_le (le_of_not_ge h), AddCircle.coe_zero]))
    · exact hx ((hq p).trans (by rw [collarPhase_of_ge (le_of_not_ge h), AddCircle.coe_period]))
  · exact (hx (ho x hx')).elim

omit [T2Space X] in
private theorem exists_bounded_subcollar (e : A × ℝ → X) (he : IsOpenEmbedding e)
    {C : Set X} (hC : IsCompact C) (h : C ⊆ range e) :
    ∃ R : ℝ, 1 ≤ R ∧ C ⊆ e '' (univ ×ˢ Ioo (-R) R) := by
  have hc := he.isInducing.isCompact_preimage' hC h
  obtain ⟨b, hb⟩ := hc.bddAbove_image (f := fun p => |p.2|) continuous_snd.abs.continuousOn
  let R := max 1 b + 1
  refine ⟨R, by dsimp [R]; linarith [le_max_left (1 : ℝ) b], ?_⟩
  intro x hx
  obtain ⟨p, rfl⟩ := h hx
  have hp : |p.2| ≤ b := hb (mem_image_of_mem _ hx)
  exact ⟨p, ⟨mem_univ _, abs_lt.mp (hp.trans_lt (by dsimp [R]; linarith [le_max_right 1 b]))⟩,
    rfl⟩

omit [T2Space X] in
private theorem HasRealLiftOn.of_integer_difference {q u : C(X, PhaseCircle)}
    {K : Set X} (h : HasRealLiftOn q K) (k : ℤ) (d : C(X, ℝ))
    (hd : ∀ x, u x = (d x : PhaseCircle) + k • q x) : HasRealLiftOn u K := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨⟨fun x => d x.val + k • θ x, (d.continuous.comp continuous_subtype_val).add
    (θ.continuous.const_smul k)⟩, fun x => ?_⟩
  change ((d x.val + k • θ x : ℝ) : PhaseCircle) = _
  rw [hd, AddCircle.coe_add, AddCircle.coe_zsmul, hθ]

/-- For a connected family of locally mutually nested collars escaping every compact
set, each collar's axial phase admits a real lift on every compact subset of the manifold.
The parameter dependence only enters through nearby containment of the two middle bands. -/
theorem hasRealLiftOn_of_escaping_collars
    [T2Space A] [CompactSpace A] [ConnectedSpace A] [SimplyConnectedSpace (A × ℝ)]
    [LocallyPathConnectedSpace (A × ℝ)] [TopologicalSpace T] [PreconnectedSpace T]
    (e : T → A × ℝ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hnest : ∀ i, ∀ᶠ j in 𝓝 i,
      collarBand (e i) ⊆ range (e j) ∧ collarBand (e j) ⊆ range (e i))
    (hesc : ∀ K : Set X, IsCompact K → ∃ j, Disjoint K (collarBand (e j)))
    (q : T → C(X, PhaseCircle)) (hq : ∀ i p, q i (e i p) = (collarPhase p.2 : PhaseCircle))
    (hout : ∀ i x, x ∉ range (e i) → q i x = 0) {K : Set X} (hK : IsCompact K)
    (i : T) : HasRealLiftOn (q i) K := by
  let P := {j | HasRealLiftOn (q j) K}
  have hcompact (j : T) : IsCompact (collarBand (e j)) :=
    (isCompact_univ.prod isCompact_Icc).image (he j).continuous
  have hsupp (j : T) := support_phase_subset_band (e j) (q j) (hq j) (hout j)
  have transfer (j k : T) (hc : collarBand (e j) ⊆ range (e k)) (hk : k ∈ P) : j ∈ P := by
    obtain ⟨R, hR, hsub⟩ := exists_bounded_subcollar _ (he k) (hcompact j) hc
    obtain ⟨m, d, hd⟩ := exists_real_difference_collarPhase _ (he k) (q k) (q j)
      (hq k) (hout k) hR ((hsupp j).trans hsub)
    exact HasRealLiftOn.of_integer_difference hk m d hd
  have hpos : IsOpen P := isOpen_iff_mem_nhds.mpr fun j hj =>
    (hnest j).mono fun k h => transfer k j h.2 hj
  have hneg : IsOpen Pᶜ := isOpen_iff_mem_nhds.mpr fun j hj =>
    (hnest j).mono fun k h hk => hj (transfer j k h.1 hk)
  obtain ⟨j, hj⟩ := hesc K hK
  have hjP : j ∈ P := by
    refine ⟨ContinuousMap.const K 0, fun x => ?_⟩
    change ((0 : ℝ) : PhaseCircle) = q j x.val
    rw [AddCircle.coe_zero]
    exact (notMem_support.mp fun hx => disjoint_left.mp hj x.property (hsupp j hx)).symm
  have hall : P = univ := (show IsClopen P from ⟨isOpen_compl_iff.mp hneg, hpos⟩).eq_univ ⟨j, hjP⟩
  exact (show i ∈ P by rw [hall]; trivial)

end BryantBlueprint.SphericalEnd
