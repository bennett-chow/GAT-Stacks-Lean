/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeRegions
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree
import DifferentialGeometry.Topology.Manifold.LinearRechart
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SolidTorusCarrier

/-! # Why the three-torus supplies genuine surviving time slices

At every nonnegative observation time on a surgical history starting from any smooth initial
metric on the three-torus, the last stage is inhabited. The geometric input is reconstruction
from an empty observed history. The topological obstruction is that an abelian free product
of finite and cyclic groups is finite or cyclic, whereas the actual fundamental group is ℤ³.
-/

set_option autoImplicit false
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
universe u v w
namespace RicciFlow.Geometrization.ThreeTorusSurvival

/-- If the entire free product commutes, at most one factor has a nonidentity element. -/
theorem finite_or_cyclic_of_commutative_free_product {ι : Type u} (G : ι → Type v)
    [∀ i, Group (G i)] {Γ : Type w} [Group Γ] (e : Γ ≃* Monoid.CoprodI G)
    (comm : ∀ a b : Γ, a*b = b*a) (factor : ∀ i, Finite (G i) ∨ IsCyclic (G i)) :
    Finite Γ ∨ IsCyclic Γ := by
  classical
  by_cases someNontrivial : ∃ i, Nontrivial (G i)
  · obtain ⟨i, hi⟩ := someNontrivial
    let := hi
    obtain ⟨a, ha⟩ := exists_ne (1 : G i)
    have others (j : ι) (hj : j ≠ i) : Subsingleton (G j) := by
      by_contra h
      let := not_subsingleton_iff_nontrivial.mp h
      obtain ⟨b, hb⟩ := exists_ne (1 : G j)
      apply GC.Group.coprodI_noncommuting_letters G hj.symm a ha b hb
      apply e.symm.injective
      simpa only [map_mul] using comm (e.symm (Monoid.CoprodI.of a)) (e.symm (Monoid.CoprodI.of b))
    let f := e.symm.toMonoidHom.comp (Monoid.CoprodI.of : G i →* Monoid.CoprodI G)
    have onto : Surjective f := e.symm.surjective.comp (GC.Group.coprodI_of_surjective_of_others_trivial G i others)
    rcases factor i with finite | cyclic
    · let := finite
      exact Or.inl (Finite.of_surjective f onto)
    · let := cyclic
      exact Or.inr (isCyclic_of_surjective f onto)
  · have trivial (i : ι) : Subsingleton (G i) :=
      not_nontrivial_iff_subsingleton.mp fun h => someNontrivial ⟨i,h⟩
    let := (DifferentialGeometry.Algebra.Group.coprodI_subsingleton_iff G).mpr trivial
    exact Or.inl (Finite.of_equiv (Monoid.CoprodI G) e.symm.toEquiv)

/-- Reconstruction into spherical factors and sphere-times-circle factors prevents an
infinite, noncyclic abelian fundamental group. No classification of aspherical primes is used. -/
theorem finite_or_cyclic_of_standard (M : ConnectedClosedOrientedManifold.{u} 3)
    (p : M.Carrier) (standard : isPoincareStandard M.Carrier)
    (comm : ∀ a b : FundamentalGroup M.Carrier p, a*b = b*a) :
    Finite (FundamentalGroup M.Carrier p) ∨ IsCyclic (FundamentalGroup M.Carrier p) := by
  obtain ⟨R⟩ := standard
  let x := fun i : Fin R.factors.length => chosenPoint (R.factors.get i)
  let sumEquiv := (fundamentalGroup_finiteConnectedSum_freeProduct R.factors x (R.diffeomorph p)).some
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv R.diffeomorph.toHomeomorph.toHomotopyEquiv p
    (R.diffeomorph p) rfl).trans sumEquiv
  refine finite_or_cyclic_of_commutative_free_product _ e comm ?_
  intro i
  rcases R.standard _ (List.get_mem R.factors i) with ⟨G, ⟨f⟩⟩ | ⟨f, _⟩
  · let toGroup := (fundamentalGroupMulEquivOfHomotopyEquiv f.val.toHomeomorph.toHomotopyEquiv
      (x i) (f.val (x i)) rfl).trans (G.fundamentalGroupManifoldEquiv (f.val (x i)))
    exact Or.inl (Finite.of_equiv G.group toGroup.symm.toEquiv)
  · let toInt := (fundamentalGroupMulEquivOfHomotopyEquiv f.toHomeomorph.toHomotopyEquiv
      (x i) (f (x i)) rfl).trans (exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (f (x i))).some
    exact Or.inr (toInt.isCyclic.mpr inferInstance)

abbrev stage (M : ConnectedClosedOrientedManifold.{u} 3) :=
  OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold

/-- An actual empty observation supplies a finite controlled reconstruction of the
original connected manifold. This is the contrapositive bridge to Chapter 15. -/
theorem standard_of_empty_observation (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (stage M).Metric} (F : GC.Interface.RawSurgery (stage M) g)
    (b : ℝ) (hb : 0 ≤ b) (empty : IsEmpty ((F.observation.observe b hb).stage
      (Fin.last (F.observation.observe b hb).eventCount)).Carrier) : isPoincareStandard M.Carrier := by
  obtain ⟨extinction⟩ := exists_poincare_controlled_extinction_of_retainedCoreTower M g F.tower
    (F.tower.hasCutCapCompletion_toObservationTower (fun n i => (F.event_control n i).2.1))
    (F.tower.poincareStandardDiscarded_toObservationTower (fun n i => (F.event_control n i).2.2))
    ⟨b,hb,empty⟩
  exact extinction.isPoincareStandard

abbrev TorusThree := (_root_.Circle × _root_.Circle) × _root_.Circle
abbrev mark : TorusThree := ((1, 1), 1)

noncomputable def threeTorusFundamentalGroup :
    FundamentalGroup TorusThree mark ≃* (Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ :=
  (fundamentalGroupProdEquiv (1,1) (1 : _root_.Circle)).trans
    (GC.Topology.torusFundamentalGroup.prodCongr fundamentalGroupCircleEquivInt)

/-- This applies to every smooth closed oriented model of the three-torus, every
initial metric and every controlled surgery history, including observations at surgery times. -/
theorem every_observation_nonempty (M : ConnectedClosedOrientedManifold.{u} 3)
    (torus : M.Carrier ≃ₜ TorusThree) {g : (stage M).Metric}
    (F : GC.Interface.RawSurgery (stage M) g) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty ((F.observation.observe b hb).stage (Fin.last (F.observation.observe b hb).eventCount)).Carrier := by
  let p := torus.symm mark
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv torus.toHomotopyEquiv p mark
    (torus.apply_symm_apply mark)).trans threeTorusFundamentalGroup
  by_contra h
  have standard := standard_of_empty_observation M F b hb (not_nonempty_iff.mp h)
  have comm (a b : FundamentalGroup M.Carrier p) : a*b = b*a := by
    apply e.injective
    simp only [map_mul,mul_comm]
  rcases finite_or_cyclic_of_standard M p standard comm with finite | cyclic
  · let := finite
    let := Finite.of_equiv _ e.toEquiv
    exact not_finite ((Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ)
  · let := e.isCyclic.mp cyclic
    exact GC.Seifert.not_isCyclic_multiplicative_int_prod
      (isCyclic_of_surjective (MonoidHom.fst (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative ℤ)) Prod.fst_surjective)

theorem arbitrarily_late_three_torus_slices (M : ConnectedClosedOrientedManifold.{u} 3)
    (torus : M.Carrier ≃ₜ TorusThree) {g : (stage M).Metric}
    (F : GC.Interface.RawSurgery (stage M) g) :
    GC.LongTime.hasArbitrarilyLateNonemptySlices F.observation := by
  intro B
  obtain ⟨s, late⟩ := GC.LongTime.exists_regular_slice_after F.observation B
  exact ⟨s, late, every_observation_nonempty M torus F s.time s.positive.le⟩

private abbrev One := EuclideanSpace ℝ (Fin 1)
private abbrev Three := EuclideanSpace ℝ (Fin 3)
private abbrev ProductE := (One × One) × One
private abbrev ProductI := GC.Endpoint.torusModel.prod (𝓡 1)

private def toThree : ProductE ≃L[ℝ] Three :=
  Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [Module.finrank_prod]))

private instance torusProductCharts : ChartedSpace ProductE TorusThree :=
  inferInstanceAs (ChartedSpace (ModelProd (ModelProd One One) One) TorusThree)

private instance torusProductSmooth : IsManifold 𝓘(ℝ, ProductE) ∞ TorusThree := by
  have h : IsManifold ProductI ∞ (GC.Endpoint.Torus × _root_.Circle) := inferInstance
  simpa only [ProductI, GC.Endpoint.torusModel, ← modelWithCornersSelf_prod] using h

private def torusProductOrientation : ManifoldOrientation 𝓘(ℝ, ProductE) TorusThree 3 := by
  have orient := productOrientation GC.Endpoint.torusModel (𝓡 1) (by decide : 1 ≤ 2) le_rfl
    GC.Seifert.productTorusOrientation GC.Seifert.circleOrientation
  simpa only [GC.Endpoint.torusModel, ← modelWithCornersSelf_prod] using orient

/-- Literal product of three unit circles with the product orientation, recharted into
the library's Euclidean three-dimensional local model. -/
def productThreeTorus : ConnectedClosedOrientedManifold.{0} 3 := by
  let charts := linearRechart (M := TorusThree) toThree
  let smooth := linearRechart_isManifold (M := TorusThree) toThree ∞
  let e := linearRechartDiffeomorph (M := TorusThree) toThree ∞
  let o := smoothOrientationOfManifoldOrientation 𝓘(ℝ, ProductE)
    (OrientationAssembly.reindexManifoldOrientation _
      (finCongr (by simp [Module.finrank_prod] : 3 = Module.finrank ℝ ProductE))
      torusProductOrientation)
  let co := pullbackSmoothOrientation (𝓡 3) 𝓘(ℝ, ProductE) e.symm e.symm.contMDiff
    (fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) o
  let orient := OrientationAssembly.reindexManifoldOrientation (𝓡 3)
    (finCongr (by simp : Module.finrank ℝ Three = 3))
    (Classical.choose (exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 3) co))
  let : ConnectedSpace _root_.Circle :=
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).surjective.connectedSpace
      (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).continuous
  exact { Carrier := TorusThree, charts := charts, smooth := smooth, orientation := orient }

/-- Even the metric and the history have witnesses on this explicit manifold. -/
theorem concrete_three_torus_history :
    ∃ (g : (stage productThreeTorus).Metric)
      (F : GC.Interface.RawSurgery (stage productThreeTorus) g),
      GC.LongTime.hasArbitrarilyLateNonemptySlices F.observation := by
  obtain ⟨g⟩ := Geometry.nonempty_smoothRiemannianMetric_of_compact (M := productThreeTorus.Carrier) (𝓡 3)
  let F := GC.Interface.RawSurgery.ofInitial (stage productThreeTorus) g
  exact ⟨g,F,arbitrarily_late_three_torus_slices productThreeTorus (Homeomorph.refl TorusThree) F⟩

#print axioms finite_or_cyclic_of_commutative_free_product
#print axioms finite_or_cyclic_of_standard
#print axioms standard_of_empty_observation
#print axioms threeTorusFundamentalGroup
#print axioms every_observation_nonempty
#print axioms productThreeTorus
#print axioms concrete_three_torus_history

end RicciFlow.Geometrization.ThreeTorusSurvival
