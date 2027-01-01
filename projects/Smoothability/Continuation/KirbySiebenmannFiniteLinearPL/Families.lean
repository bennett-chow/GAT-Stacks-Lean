import Continuation.KirbySiebenmannSimplicialPL.Families
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Joint PL regularity of an actual continuous family with finitely many linear fiber maps. -/
noncomputable section
open Set TauCeti
namespace Smoothability.TopologicalHomeomorphismFamily
variable {P A F : Type*} [TopologicalSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hasPLFiberEvaluation_of_constant_linear (i : P → A)
    (e : TopologicalHomeomorphismFamily P F) (L : F ≃L[ℝ] F)
    (he : ∀ p v, e.homeomorph (p, v) = (p, L v)) : HasPLFiberEvaluation i e := by
  let D := L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A F)
  exact ⟨D, isPLOn_continuousAffineMap D.toContinuousAffineMap _,
    fun p v => (congrArg Prod.snd (he p v)).symm⟩

/-- A constant linear action on the fibers is jointly PL in any ambient parameter
coordinates, including its actual inverse. -/
theorem mem_plSubgroup_of_constant_linear (i : P → A) (e : TopologicalHomeomorphismFamily P F)
    (L : F ≃L[ℝ] F) (he : ∀ p v, e.homeomorph (p, v) = (p, L v)) : e ∈ plSubgroup i := by
  refine ⟨hasPLFiberEvaluation_of_constant_linear i e L he,
    hasPLFiberEvaluation_of_constant_linear i e⁻¹ L.symm ?_⟩
  intro p v
  change e.homeomorph.symm (p, v) = (p, L.symm v)
  apply e.homeomorph.injective
  rw [e.homeomorph.apply_symm_apply, he, L.apply_symm_apply]

/-- On a connected parameter, membership of every fiber map in a common finite set
of linear equivalences forces a single linear equivalence on the whole family. -/
theorem exists_constant_linear_of_finite [ConnectedSpace P] (e : TopologicalHomeomorphismFamily P F)
    (S : Set (F ≃L[ℝ] F)) (hS : S.Finite)
    (he : ∀ p : P, ∃ L ∈ S, ∀ v : F, e.homeomorph (p, v) = (p, L v)) :
    ∃ L ∈ S, ∀ (p : P) (v : F), e.homeomorph (p, v) = (p, L v) := by
  let q : P := Classical.arbitrary P
  obtain ⟨L, hL, hq⟩ := he q
  refine ⟨L, hL, fun p v => Prod.ext (e.projection (p, v)) ?_⟩
  let f (t : P) := (e.homeomorph (t, v)).2
  let C := (fun A : F ≃L[ℝ] F => A v) '' S
  have hC : C.Finite := hS.image _
  have hcont : Continuous f := continuous_snd.comp
    (e.homeomorph.continuous.comp (continuous_id.prodMk continuous_const))
  have hm : MapsTo f univ C := by
    intro t _
    obtain ⟨A, ha, ht⟩ := he t
    exact ⟨A, ha, (congrArg Prod.snd (ht v)).symm⟩
  have h : f p = f q :=
    isPreconnected_univ.constant_of_mapsTo hC.isDiscrete hcont.continuousOn hm trivial trivial
  have hqv := congrArg (fun z : P × F => z.2) (hq v)
  exact h.trans hqv

end Smoothability.TopologicalHomeomorphismFamily
