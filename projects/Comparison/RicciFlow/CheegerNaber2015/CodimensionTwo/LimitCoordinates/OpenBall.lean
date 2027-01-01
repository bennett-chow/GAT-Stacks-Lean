import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Ambient

/-! From a compact parameter disk to an explicit open chart of the ambient metric ball. -/
noncomputable section
open Set Metric TopologicalSpace
open scoped Topology
namespace Metric

/-- A compact parameter disk embedding covering an open neighborhood gives a homeomorphism
on Euclidean open sets when all parameters lying over that neighborhood are interior. -/
theorem exists_open_parameter_homeomorph {E Y : Type*} [PseudoMetricSpace E] [TopologicalSpace Y]
    (q : E) {a : ℝ} (ha : 0 < a) (F : closedBall q a → Y) (hF : _root_.Topology.IsEmbedding F)
    (V : Opens Y) (hV : (V : Set Y) ⊆ range F) (p : Y) (hp : p ∈ V)
    (hbase : F ⟨q, mem_closedBall_self ha.le⟩ = p)
    (hin : ∀ z, F z ∈ V → z.val ∈ ball q a) :
    ∃ (U : Opens E) (hU : (U : Set E) ⊆ ball q a) (hq : q ∈ U) (J : U ≃ₜ V),
      J ⟨q, hq⟩ = ⟨p, hp⟩ ∧ ∀ z : U, (J z : Y) = F ⟨z, ball_subset_closedBall (hU z.property)⟩ := by
  let K := closedBall q a
  let S : Set K := F ⁻¹' V
  have hS : IsOpen S := V.isOpen.preimage hF.continuous
  obtain ⟨W, hW, hWS⟩ := isOpen_induced_iff.mp hS
  let U₀ := (Subtype.val : K → E) '' S
  have hU₀ : U₀ = W ∩ ball q a := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, hin v hv⟩
      change v ∈ Subtype.val ⁻¹' W
      rwa [hWS]
    · rintro ⟨hzW, hz⟩
      let v : K := ⟨z, ball_subset_closedBall hz⟩
      have hv : v ∈ S := hWS ▸ hzW
      exact ⟨v, hv, rfl⟩
  let U : Opens E := ⟨U₀, hU₀ ▸ hW.inter isOpen_ball⟩
  have hU : (U : Set E) ⊆ ball q a := by change U₀ ⊆ _; rw [hU₀]; exact inter_subset_right
  let z₀ : K := ⟨q, mem_closedBall_self ha.le⟩
  have hq : q ∈ U := ⟨z₀, show F z₀ ∈ V from hbase ▸ hp, rfl⟩
  let KJ : S ≃ₜ U := _root_.Topology.IsEmbedding.subtypeVal.homeomorphImage S
  let J : U ≃ₜ V := KJ.symm.trans (hF.homeomorphOfSubsetRange hV)
  have hJ (z : U) : (J z : Y) = F ⟨z, ball_subset_closedBall (hU z.property)⟩ := by
    change F (KJ.symm z).val = _
    apply congrArg F
    apply Subtype.ext
    exact congrArg (fun u : U => u.val) (KJ.apply_symm_apply z)
  exact ⟨U, hU, hq, J, Subtype.ext ((hJ _).trans hbase), hJ⟩

end Metric
