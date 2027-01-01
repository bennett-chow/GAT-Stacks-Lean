import IndexTheory.Index.InteriorRetainedChartProducer
import IndexTheory.Index.RetainedRadiusLocalization

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.GlobalRetainedInteriorCoverage
open Set Topology
open scoped ContDiff

section SubtypeTopology
variable {X F : Type*} [TopologicalSpace X] [Zero F]

/-- A point of a relative level-set subset outside its ENTIRE frontier has an
ambient open neighborhood on which membership in its original ambient image
is equivalent to the actual level equation. This uses the original induced
subtype topology, and applies even when the level set is not ambient-open. -/
theorem exists_ambient_level_neighborhood (f : X → F)
    (W : Set {x : X // f x=0}) (a : {x : X // f x=0})
    (ha : a ∈ W) (hfront : a ∉ frontier W) :
    ∃ U : Set X, IsOpen U ∧ a.val ∈ U ∧
      ∀ y ∈ U, y ∈ Subtype.val '' W ↔ f y=0 := by
  have hi : a ∈ interior W := (mem_interior_iff_notMem_frontier ha).mpr hfront
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior W))
  refine ⟨U,hU,?_,?_⟩
  · change a ∈ Subtype.val ⁻¹' U
    rw [hpre]
    exact hi
  · intro y hy
    constructor
    · rintro ⟨z,_,rfl⟩
      exact z.property
    · intro hz
      refine ⟨⟨y,hz⟩,?_,rfl⟩
      apply interior_subset
      rw [← hpre]
      exact hy
end SubtypeTopology

section Retained
open RetainedRadiusLocalization MixedRadiusPhaseTransition InteriorRetainedChartData
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- The SAME upstairs retained exterior is closed in the original full zero
set, since its actual excised graph ball is relatively open. -/
theorem exterior_closed (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ) :
    IsClosed (LocalGraphExcision.exterior f P δ r) :=
  (LocalGraphExcision.isOpen_zeroBall f P P.continuous δ r).isClosed_compl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- All retained points outside the entire zero-set frontier admit exact
ambient interior neighborhoods, including points outside the recovery ball.
There is no radius inequality or replacement exterior in this statement. -/
theorem exists_retained_neighborhood (f : A × E → F) (P : (A × E) →L[ℝ] K)
    (δ r : ℝ) (x : retainedSet f P δ r)
    (hfront : (⟨x.val,x.property.1⟩ : {y : A × E // f y=0}) ∉
      frontier (LocalGraphExcision.exterior f P δ r)) :
    ∃ U : Set (A × E), IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, y ∈ retainedSet f P δ r ↔ f y=0 := by
  obtain ⟨U,hU,hxU,hl⟩ := exists_ambient_level_neighborhood f
    (LocalGraphExcision.exterior f P δ r) ⟨x.val,x.property.1⟩ x.property.2 hfront
  refine ⟨U,hU,hxU,fun y hy => ?_⟩
  rw [retainedSet_eq_image_exterior]
  exact hl y hy

/-- Genuine interior charts cover EVERY nonfrontier retained point for which
the actual phase derivative has a bounded right inverse. The analytic
producer is IFT on the ambient neighborhood extracted from the original
zero-set topology; a chart-covering hypothesis is not assumed. -/
theorem exists_actual_chart_at_nonfrontier [CompleteSpace (A × E)]
    (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K)
    (δ r : ℝ) (hf : ContDiff ℝ ∞ f) (x : retainedSet f P δ r)
    (hfront : (⟨x.val,x.property.1⟩ : {y : A × E // f y=0}) ∉
      frontier (LocalGraphExcision.exterior f P δ r))
    (hphase : 0<(ℓ x.val.2).re)
    (R : (F × ℝ) →L[ℝ] A × E)
    (hR : (fderiv ℝ (interiorEquation f ℓ) x.val).comp R=ContinuousLinearMap.id ℝ _) :
    ∃ U : Set (A × E), IsOpen U ∧ x.val ∈ U ∧
      (∀ y ∈ U, y ∈ retainedSet f P δ r ↔ f y=0) ∧
      ∃ I : Data f ℓ (retainedSet f P δ r) (fderiv ℝ (interiorEquation f ℓ) x.val),
        x.val ∈ I.chart.source ∧ I.chart.source ⊆ U := by
  obtain ⟨U,hU,hxU,hlocal⟩ := exists_retained_neighborhood f P δ r x hfront
  obtain ⟨I,hxI,hIU⟩ := InteriorRetainedChartProducer.exists_actual_data f ℓ
    (retainedSet f P δ r) U hU hf.contDiffOn hlocal x.val hxU hphase R hR
  exact ⟨U,hU,hxU,hlocal,I,hxI,hIU⟩

end Retained
end IndexTheory.Index.GlobalRetainedInteriorCoverage
#lint- only unusedArguments simpNF synTaut
