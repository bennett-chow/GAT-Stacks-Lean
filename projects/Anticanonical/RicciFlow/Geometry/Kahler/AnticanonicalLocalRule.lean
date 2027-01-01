/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalConnectionCoordinates
import RicciFlow.Geometry.Kahler.AnticanonicalLeviCivita
import RicciFlow.Geometry.Kahler.AnticanonicalTransition
import RicciFlow.Geometry.Kahler.ComplexScalarDerivative
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic

/-! # Recognizing a smooth connection from its fixed determinant frames -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Connection Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal
local notation "Iᵣ" => 𝓘(ℝ, E)
local notation "L" => AnticanonicalBundle E M
local notation "L₀" => AnticanonicalModel E

/-- A fixed holomorphic tangent chart represents the operator by `d + tr A` on
determinant coefficients. Both the test section and the chart are arbitrary. -/
def HasDeterminantCoefficients (g : SmoothRiemannianMetric Iᵣ M)
    (D : CovariantDerivative Iᵣ L₀ L) : Prop :=
  ∀ (p x : M), x ∈ (chartAt E p).source → ∀ (s : ∀ y, L y),
    MDifferentiableAt Iᵣ ((𝓘(ℝ, E)).prod 𝓘(ℝ, L₀)) (fun y => (⟨y, s y⟩ : TotalSpace L₀ L)) x →
    ∀ X : TangentSpace Iᵣ x,
    anticanonicalComponent (Module.finBasis ℂ E) p x (D s x X) =
      mvfderiv Iᵣ (fun y => anticanonicalComponent (Module.finBasis ℂ E) p y (s y)) x X +
        leviCivitaDeterminantForm g p x X *
          anticanonicalComponent (Module.finBasis ℂ E) p x (s x)

/-- Recover the endomorphism-valued connection form by testing constant sections
in the chosen frame. -/
theorem HasDeterminantCoefficients.form {g : SmoothRiemannianMetric Iᵣ M}
    {D : CovariantDerivative Iᵣ L₀ L} (hD : HasDeterminantCoefficients g D)
    (p : M) {x : M} (hx : x ∈ (chartAt E p).source) (X : TangentSpace Iᵣ x) (v : L₀) :
    D.connectionForm (anticanonicalTrivialization E M p) x X v =
      leviCivitaDeterminantForm g p x X • v := by
  let e := anticanonicalTrivialization E M p
  let b := Module.finBasis ℂ E
  have he : x ∈ e.baseSet := by simpa [e, anticanonicalTrivialization] using hx
  let s (y : M) : L y := e.symmL (F := L₀) (E := L) ℝ y v
  have hs : (fun y => anticanonicalComponent b p y (s y)) =ᶠ[𝓝 x]
      (fun _ => anticanonicalBasisEquiv E b v) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
    have hey : y ∈ e.baseSet := by simpa [e, anticanonicalTrivialization] using hy
    rw [anticanonicalComponent_eq_trivialization b p y hy,
      ← e.continuousLinearMapAt_apply_of_mem (F := L₀) (E := L) ℝ hey,
      e.continuousLinearMapAt_symmL (R := ℝ) (F := L₀) (E := L) hey]
  have hs' := (anticanonicalSection_mdifferentiableAt_iff b p x hx s).mpr
    (mdifferentiableAt_const.congr_of_eventuallyEq hs)
  have h := hD p x hx s hs' X
  change anticanonicalComponent b p x (D s x X) =
    mvfderiv Iᵣ (fun y => anticanonicalComponent b p y (s y)) x X + _ at h
  rw [mvfderiv_eventuallyEq hs, mvfderiv_const, zero_apply, zero_add, hs.eq_of_nhds] at h
  apply (anticanonicalBasisEquiv E b).injective
  rw [D.connectionForm_apply e he, map_smul]
  exact ((congrArg (anticanonicalBasisEquiv E b)
    (e.continuousLinearMapAt_apply_of_mem (F := L₀) (E := L) ℝ he (D s x X))).trans
    (anticanonicalComponent_eq_trivialization b p x hx (D s x X)).symm).trans h

variable [T2Space M]

/-- A connection satisfying the fixed-frame law sends every smooth section to a
smooth bundle-valued one-form. -/
theorem HasDeterminantCoefficients.smooth {g : SmoothRiemannianMetric Iᵣ M}
    {D : CovariantDerivative Iᵣ L₀ L} (hD : HasDeterminantCoefficients g D) :
    CovariantDerivative.ContMDiffCovariantDerivative D ∞ := by
  let _ : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := realSmoothComplexMul
  constructor
  constructor
  intro s hs
  have hsec : ContMDiff Iᵣ ((𝓘(ℝ, E)).prod 𝓘(ℝ, L₀)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace L₀ L)) := by
    apply contMDiffOn_univ.mp
    simpa using hs
  apply ContMDiff.contMDiffOn
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y p
  let b := Module.finBasis ℂ E
  let u := (chartAt E p).source
  let e := trivializationAt E (TangentSpace Iᵣ) p
  have hu : IsOpen u := (chartAt E p).open_source
  have hp : p ∈ u := mem_chart_source E p
  let f (y : M) := anticanonicalComponent b p y (s y)
  have hf : ContMDiffOn Iᵣ 𝓘(ℝ, ℂ) ∞ f u := fun y hy =>
    ((anticanonicalSection_contMDiffAt_iff b p y ∞ le_rfl hy s).mp (hsec y)).contMDiffWithinAt
  have hder := contMDiffOn_mvfderiv_vector hu hf Y.contMDiff
  have he : e.baseSet = u := by simp [e, u]
  have hA : ContMDiffOn Iᵣ 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => (LeviCivita g).connectionForm e y (Y y)) u := by
    rw [← he]
    exact ((LeviCivita g).contMDiffOn_connectionForm inferInstance e).comp
      Y.contMDiff.contMDiffOn (fun _ hy => hy)
  have hα : ContMDiffOn Iᵣ 𝓘(ℝ, ℂ) ∞ (fun y => leviCivitaDeterminantForm g p y (Y y)) u :=
    (complexDiagonal b).contMDiff.comp_contMDiffOn hA
  apply (anticanonicalSection_contMDiffAt_iff b p p ∞ le_rfl hp (fun y => D s y (Y y))).mpr
  apply ((hder.add (hα.mul hf)).contMDiffAt (hu.mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hp] with y hy
  exact hD p y hy s (hsec.mdifferentiable (by simp) y) (Y y)

end RicciFlow.Geometry.Kahler
