/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.ExponentialRealization
import RicciFlow.Analysis.ODE.WeakCoframeDevelopment
import RicciFlow.Geometry.LieGroup.WeakCoefficientTransport
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! # Actual local realization of weak forms for an arbitrary Lie algebra

The target form is the constructed exponential integral on the original Lie
algebra with its specified inner-product core. No group, solvability, or
nilpotence is assumed. An actual weak coframe gives genuine C1 local inverses.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P

/-- Every continuous weak Maurer–Cartan form in the specified arbitrary Lie
algebra develops locally into its actual exponential-integral coframe.
The original coefficient carrier, bracket, core and norm are retained. -/
theorem exists_C1_local_realization_of_weak
    {omega : P → P →L[ℝ] L} {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (homega : ContinuousOn omega U) (hweak : HasWeakMaurerCartanEquationOn omega U μ) :
    ∃ r > 0, ball (0 : P) r ⊆ U ∧ ∃ f : P → L,
      ContDiffOn ℝ 1 f (ball (0 : P) r) ∧ f 0 = 0 ∧
      ∀ x ∈ ball (0 : P) r,
        (realizationForm (f x)).IsInvertible ∧
          (realizationForm (f x)).comp (fderiv ℝ f x) = omega x := by
  have hp : (realizationForm (0 : L)).IsInvertible := by
    rw [realizationForm_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ L, rfl⟩
  let V : Set L := {z | (realizationForm z).IsInvertible}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    contDiff_realizationForm.continuous
  obtain ⟨r, hr, hrU, f, hf, hfzero, hfV, hdf⟩ :=
    LocalCoframe.exists_C1_development_of_weak_equation (μ := μ) realizationForm
      contDiff_realizationForm continuousAdjoint (fun a b => (lie_skew a b).symm)
      (0 : L) hp hV hp (fun z _ => realizationForm_maurerCartan z)
      hU hzero homega (by
        intro u v φ hφ hc hs
        simpa only [continuousAdjoint_apply] using hweak u v φ hφ hc hs)
  exact ⟨r, hr, hrU, f, hf, hfzero, fun x hx => ⟨hfV hx, hdf x hx⟩⟩

/-- A continuous weak coframe for the original Lie algebra gives a normalized
actual C1 local diffeomorphism into the constructed smooth local model. This
does not yet assert a global group or continuation on a complete source. -/
theorem exists_C1_local_realization_of_weak_coframe
    {omega : P → P →L[ℝ] L} {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (homega : ContinuousOn omega U) (hweak : HasWeakMaurerCartanEquationOn omega U μ)
    (hcoframe : ∀ x ∈ U, Function.Bijective (omega x)) :
    ∃ r > 0, ball (0 : P) r ⊆ U ∧ ∃ f : P → L,
      ContDiffOn ℝ 1 f (ball (0 : P) r) ∧ f 0 = 0 ∧
      ∀ x ∈ ball (0 : P) r,
        (realizationForm (f x)).comp (fderiv ℝ f x) = omega x ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, P) 𝓘(ℝ, L) 1 f x := by
  obtain ⟨r, hr, hrU, f, hf, hfzero, hdf⟩ :=
    exists_C1_local_realization_of_weak hU hzero homega hweak
  refine ⟨r, hr, hrU, f, hf, hfzero, ?_⟩
  intro x hx
  refine ⟨(hdf x hx).2, ?_⟩
  obtain ⟨e, he⟩ := (hdf x hx).1
  let w : P ≃L[ℝ] L :=
    (LinearEquiv.ofBijective (omega x).toLinearMap (hcoframe x (hrU hx))).toContinuousLinearEquiv
  have hw (v : P) : w v = omega x v := rfl
  have hd : fderiv ℝ f x = (w.trans e.symm).toContinuousLinearMap := by
    ext v
    apply e.injective
    have hv := congrArg (fun T : P →L[ℝ] L => T v) (hdf x hx).2
    rw [← he] at hv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply, hw] using hv
  apply DifferentialGeometry.Coordinates.contMDiffAt_isLocalDiffeomorphAt_of_mfderiv
    (n := 1) le_rfl (by simp) ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).contMDiffAt)
  have hfd := (hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt_one.hasFDerivAt
  rw [hfd.hasMFDerivAt.mfderiv, hd]
  exact ⟨w.trans e.symm, rfl⟩

end LieAlgebra
