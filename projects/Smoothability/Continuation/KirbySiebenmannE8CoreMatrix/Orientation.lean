import Continuation.KirbySiebenmannE8CoreMatrix.Winding

/-! Comparison of every geometric port with the single normalized absolute projective-line class. -/
noncomputable section
open CategoryTheory Set Metric
namespace Smoothability.EightPlumbing
open Kummer

local instance orientationLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ
private abbrev incDisk : transverseSource ⟶ Pℂ := TopPair.excisionMap _ _

private def sectionPair (i : Fin 8) : pointPair i ⟶ resolutionThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (centeredSection (baseCoord i 0))) fun p hp h =>
    hp ((centeredSection_zero_iff _ p).mp h)

private def chartSection (i : Fin 8) : Pℂ ⟶ resolutionChartThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (⟨fun z => (markedFiber i z, baseCoord i z),
    (markedFiber i).continuous.prodMk (by
      change Continuous (fun z : ℂ => (4 * (i.val : ℂ) + z) / 32); fun_prop)⟩ : C(ℂ, ℂ × ℂ)))
    fun z hz => by
      change markedFiber i z ≠ 0
      exact markedFiber_maps i hz

private theorem sectionPair_port (i : Fin 8) :
    portPairMap i ≫ sectionPair i = incDisk ≫ (chartSection i ≫ resolutionLeftThomPairMap) := by
  apply TopPair.hom_ext_of_fst
  ext z
  change OpenDisk at z
  exact centeredSection_left (baseCoord i 0) (baseCoord i z.val)

private theorem chartSection_fiber (i : Fin 8) :
    chartSection i ≫ resolutionChartFiberPairMap = markedFiberPair i := by
  apply TopPair.hom_ext_of_fst
  ext z
  rfl

private theorem pull_comp {P Q S : TopPair} (f : P ⟶ Q) (g : Q ⟶ S)
    (a : S.singularCohomology Rℤ ℤ Rℤ 2) :
    TopPair.singularCohomologyMap (f ≫ g) 2 a = TopPair.singularCohomologyMap f 2
      (TopPair.singularCohomologyMap g 2 a) := by
  simp only [TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

private theorem sectionPair_pullback_port (i : Fin 8) :
    TopPair.singularCohomologyMap (portPairMap i) 2
      (TopPair.singularCohomologyMap (sectionPair i) 2 resolutionThomClass) =
        TopPair.singularCohomologyMap incDisk 2 ((-2 : ℤ) • complexLocalThomClass) := by
  let L := TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) (chartSection i) 2
  let h := congrArg L resolutionThomClass_left
  have he := (pull_comp (chartSection i) resolutionLeftThomPairMap resolutionThomClass).trans
    (h.trans (pull_comp (chartSection i) resolutionChartFiberPairMap complexLocalThomClass).symm)
  rw [chartSection_fiber] at he
  have hc := he.trans (markedFiberPair_cohomology i complexLocalThomClass)
  let D := TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) incDisk 2
  have hP := (pull_comp (portPairMap i) (sectionPair i) resolutionThomClass).symm
  rw [sectionPair_port] at hP
  exact hP.trans ((pull_comp incDisk _ resolutionThomClass).trans (congrArg D hc))

private theorem sectionPair_coordinate (i : Fin 8) :
    pointCoordinate i
      (TopPair.singularCohomologyMap (sectionPair i) 2 resolutionThomClass) = -2 := by
  refine (congrArg transverseCoordinate (sectionPair_pullback_port i)).trans ?_
  let e := (asIso (TopPair.singularCohomologyMap
    (R := Rℤ) (k := ℤ) (M := Rℤ) incDisk 2)).toLinearEquiv
  change complexLocalCohomologyEquiv (e.symm (e ((-2 : ℤ) • complexLocalThomClass))) = -2
  rw [e.symm_apply_apply, map_zsmul, complexLocalCohomologyEquiv_thom]
  norm_num

private theorem cancel_double {A : Type*} [AddCommGroup A] (e : A ≃+ ℤ)
    {x y : A} (h : (-2 : ℤ) • x = (-2 : ℤ) • y) : x = y := by
  apply e.injective
  apply zsmul_right_injective (by decide : (-2 : ℤ) ≠ 0)
  exact (map_zsmul e (-2 : ℤ) x).symm.trans ((congrArg e h).trans (map_zsmul e (-2 : ℤ) y))

/-- All positive port classes have the same image in the single, original global integral
cohomology of the projective line, including the producer's right-chart orientation sign. -/
theorem positivePort_absolute (i : Fin 8) :
    (pointPair i).singularCohomologyπ Rℤ ℤ Rℤ 2 ((pointCoordinate i).symm 1) =
      projectiveLineCohomologyGenerator := by
  have hs : TopPair.singularCohomologyMap (sectionPair i) 2 resolutionThomClass =
      (-2 : ℤ) • (pointCoordinate i).symm 1 := by
    apply (pointCoordinate i).injective
    rw [sectionPair_coordinate, map_zsmul, LinearEquiv.apply_symm_apply]
    norm_num
  have hn := ConcreteCategory.congr_hom ((pointPair i).singularCohomologyπ_naturality
    (R := Rℤ) (k := ℤ) (M := Rℤ) (sectionPair i) 2) resolutionThomClass
  simp only [ConcreteCategory.comp_apply] at hn
  rw [hs] at hn
  change singularModuleCohomologyMap ℤ 2 (centeredSection (baseCoord i 0))
      resolutionThomAbsoluteClass = _ at hn
  rw [resolutionThomAbsoluteClass_eq, map_zsmul,
    resolutionSection_pullback_base _ (resolutionBase_centeredSection _) _, map_zsmul] at hn
  let a : singularModuleCohomology ℤ 2 ProjectiveLine :=
    (pointPair i).singularCohomologyπ Rℤ ℤ Rℤ 2 ((pointCoordinate i).symm 1)
  have hscaled : (-2 : ℤ) • projectiveLineCohomologyGenerator = (-2 : ℤ) • a := hn
  exact cancel_double projectiveLineCohomologyEquiv.toAddEquiv hscaled.symm

end Smoothability.EightPlumbing
