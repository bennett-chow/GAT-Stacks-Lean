/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSlices

/-! # Local holomorphic inverses of normalized columns -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- A complex left inverse for every accessible column of
the same normalized projector, on a neighborhood of the center. -/
def nativeDiscMarkingRetractContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {β : Type*} [Fintype β] [DecidableEq β] (Z : E → β → ℂ) (x : E) (o l : β),
    let ψ := fun z (j : {j : β // j ≠ o}) => Z z j
    (∀ᶠ y in 𝓝 x, Z y o = 1) → Z x l ≠ 0 →
    ContDiffAt ℂ 2 ψ x → Function.Injective (fderiv ℂ ψ x) →
    (∀ j, ContinuousAt (fun z => Z z j) x) →
    let F := fun z => nativeDiscProjector (Z z)
    let u := fun z j => F z j l / F z l l
    ∃ r : (β → ℂ) → E, ContDiffAt ℂ 2 r (u x) ∧ ∀ᶠ y in 𝓝 x, r (u y) = y

/-- Split the differential at a single point. In the new column
divide by the old pivot to recover precisely the original coordinates. -/
theorem native_disc_marking_retract : nativeDiscMarkingRetractContract := by
  intro E _ _ _ β _ _ Z x o l ψ ho hl hψ hder hc F u
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨L, hL⟩ := (fderiv ℂ ψ x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hder)
  let A := L.toContinuousLinearMap
  let G := A ∘ ψ
  have hG : ContDiffAt ℂ 2 G x := A.contDiff.contDiffAt.comp x hψ
  have hD : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) x := by
    have h := A.hasFDerivAt.comp x (hψ.differentiableAt (by decide)).hasFDerivAt
    have hid : A.comp (fderiv ℂ ψ x) = (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
    rw [hid] at h
    exact h
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let e := hG.toOpenPartialHomeomorph G hD hn
  have he : x ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hD hn
  have hi : ContDiffAt ℂ 2 e.symm (G x) := hG.to_localInverse hD hn
  let B := fun (z : β → ℂ) (j : {j : β // j ≠ o}) => z j / z o
  have hv : u x o ≠ 0 := by
    have hh : u x o = Z x o / Z x l := (native_disc_projector _ l hl).2.2.2 o
    rw [hh, ho.self_of_nhds]
    exact div_ne_zero one_ne_zero hl
  have hB : ContDiffAt ℂ 2 B (u x) := by
    have hp (j : β) : ContDiffAt ℂ 2 (fun z : β → ℂ => z j) (u x) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) j).contDiff.contDiffAt
    exact contDiffAt_pi.mpr fun j => (hp j).div (hp o) hv
  have hrec : ∀ᶠ z in 𝓝 x, B (u z) = ψ z := by
    filter_upwards [ho, (hc l).eventually_ne hl] with z hz hz'
    funext j
    have h := (native_disc_projector (Z z) l hz').2.2.2
    change F z j l / F z l l / (F z o l / F z l l) = Z z j
    unfold F
    rw [h, h, hz, div_div_div_cancel_right₀ hz', div_one]
  refine ⟨e.symm ∘ A ∘ B, ?_, ?_⟩
  · apply ContDiffAt.comp _ _ (A.contDiff.contDiffAt.comp _ hB)
    rw [Function.comp_apply, hrec.self_of_nhds]
    exact hi
  filter_upwards [hrec, e.open_source.mem_nhds he] with z hz hz'
  rw [Function.comp_apply, Function.comp_apply, hz]
  exact e.left_inv hz'

end DifferentialGeometry.PDE.RicciFlow
end
