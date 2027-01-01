import Continuation.KirbySiebenmannE8CoreMatrix.Matrix
import Smoothability.Topology.IntegralRankOneEvaluation
import Smoothability.Topology.IntegralCohomologyEvaluation
import Smoothability.Kummer.ResolutionHomology
import Smoothability.Kummer.ResolutionSimplyConnected

/-! The native integral homology orientation of the embedded projective lines. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.EightPlumbing
open Kummer

local instance projectiveSimplyConnected : SimplyConnectedSpace ProjectiveLine :=
  resolutionProjectiveLineHomotopyEquiv.symm.simplyConnectedSpace

/-- The positive complex projective-line generator on the integral singular cochain carrier. -/
def positiveCoreCohomology : integralSingularCohomology 2 ProjectiveLine :=
  (integralSingularCohomologyModuleEquiv ProjectiveLine 2).symm projectiveLineCohomologyGenerator

private def cellularGenerator : integralSingularHomology 2 ProjectiveLine ≃ₗ[ℤ] ℤ :=
  (TauCeti.ComplexProjectiveSpace.singularHomologyIso (A := ModuleCat.{0} ℤ)
    integralSingularCoefficients (n := 1) (i := 1) (by omega)).toLinearEquiv.trans ULift.moduleEquiv

private theorem bijective_of_unit {A : Type*} [AddCommGroup A] (e : A ≃+ ℤ) (L : A →+ ℤ)
    (hg : L (e.symm 1) = 1 ∨ L (e.symm 1) = -1) : Function.Bijective L := by
  have hL (x : A) : L x = e x * L (e.symm 1) := by
    have hx : x = e x • e.symm 1 := calc
      x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ = e.symm (e x • (1 : ℤ)) := congrArg e.symm (by simp)
      _ = _ := map_zsmul e.symm _ _
    calc
      L x = L (e x • e.symm 1) := congrArg L hx
      _ = e x • L (e.symm 1) := map_zsmul L _ _
      _ = _ := by simp
  rcases hg with h | h
  · have hf : (L : A → ℤ) = e := funext fun x => (hL x).trans (by rw [h, mul_one])
    rw [hf]
    exact e.bijective
  · have hf : (L : A → ℤ) = Neg.neg ∘ e := funext fun x =>
      (hL x).trans (by rw [h, mul_neg_one]; rfl)
    rw [hf]
    exact neg_bijective.comp e.bijective

private theorem positiveCoreEvaluation_bijective :
    Function.Bijective (capEvaluationLinearMap 2 positiveCoreCohomology) := by
  let e := cellularGenerator
  let L := capEvaluationLinearMap 2 positiveCoreCohomology
  have he := integralEvaluation_generators ProjectiveLine
    ((integralSingularCohomologyModuleEquiv ProjectiveLine 2).trans projectiveLineCohomologyEquiv)
    e positiveCoreCohomology (e.symm 1) (by
      change projectiveLineCohomologyEquiv ((integralSingularCohomologyModuleEquiv ProjectiveLine 2)
        ((integralSingularCohomologyModuleEquiv ProjectiveLine 2).symm _)) = 1
      rw [LinearEquiv.apply_symm_apply, projectiveLineCohomologyEquiv_generator])
    (e.apply_symm_apply 1)
  exact bijective_of_unit e.toAddEquiv L.toAddMonoidHom he

/-- Period against the fixed complex orientation, on original integral singular 2-cycles. -/
def corePeriod : integralSingularHomology 2 ProjectiveLine ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective (capEvaluationLinearMap 2 positiveCoreCohomology)
    positiveCoreEvaluation_bijective

/-- The original integral singular class whose period against the fixed complex generator is +1. -/
def positiveCoreFundamental : integralSingularHomology 2 ProjectiveLine := corePeriod.symm 1

theorem capEvaluation_positiveCoreFundamental :
    capEvaluation 2 positiveCoreCohomology positiveCoreFundamental = 1 :=
  corePeriod.apply_symm_apply 1

/-- The integral class carried by the actual i-th embedded core with its complex orientation. -/
def coreCycle (i : Fin 8) : integralSingularHomology 2 Plumbing :=
  integralSingularHomologyMap 2 (core i) positiveCoreFundamental

end Smoothability.EightPlumbing
