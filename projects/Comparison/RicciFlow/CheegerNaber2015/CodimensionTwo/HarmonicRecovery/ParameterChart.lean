import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.ParameterLimit
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! Interior maps of equal Euclidean dimension obtained from the prescribed comparisons. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace DifferentialGeometry
namespace HarmonicRadius

/-- An injective continuous map of a closed Euclidean disk into Euclidean space of
the same dimension yields a chart on the entire open disk, with its given values. -/
theorem exists_parameter_chart_of_injective_closedBall_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a : ℝ}
    (F : closedBall (0 : E) a → E) (hF : Continuous F) (hinj : Function.Injective F) :
    ∃ e : OpenPartialHomeomorph E E, e.source = ball (0 : E) a ∧
      ∀ x : closedBall (0 : E) a, x.val ∈ ball (0 : E) a → e x = F x := by
  classical
  let f (x : E) := if hx : x ∈ closedBall 0 a then F ⟨x, hx⟩ else 0
  have he (x : closedBall (0 : E) a) : f x = F x := dite_eq_left x.property
  have hco : ContinuousOn f (ball 0 a) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hi : Continuous (inclusion (ball_subset_closedBall (x := (0 : E)) (ε := a))) :=
      continuous_subtype_val.subtype_mk _
    exact (hF.comp hi).congr (fun x => (he ⟨x, ball_subset_closedBall x.property⟩).symm)
  have hI : InjOn f (ball 0 a) := by
    intro x hx y hy H
    let x' : closedBall (0 : E) a := ⟨x, ball_subset_closedBall hx⟩
    let y' : closedBall (0 : E) a := ⟨y, ball_subset_closedBall hy⟩
    exact congrArg Subtype.val (hinj ((he x').symm.trans (H.trans (he y'))))
  let J := hI.toPartialEquiv f (ball 0 a)
  have hopen : IsOpenMap ((ball (0 : E) a).domRestrict f) := by
    intro V hV
    have hset : ((ball (0 : E) a).domRestrict f) '' V =
        f '' (Subtype.val '' V) := by rw [image_image]; rfl
    rw [hset]
    have hsub : Subtype.val '' V ⊆ ball (0 : E) a := by rintro _ ⟨z, _, rfl⟩; exact z.property
    exact DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq rfl
      (isOpen_ball.isOpenMap_subtype_val V hV) (hco.mono hsub) (hI.mono hsub)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict J hco hopen isOpen_ball, rfl,
    fun x _ => he x⟩

end HarmonicRadius
end DifferentialGeometry
