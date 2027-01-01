/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Cartesian
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.GroupOrder

/-! Descend the metric of an original boundary collar to its actual angular quotient. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone HarmonicRadius Integral.Measure
local notation "E" => Coordinates 4
local notation "S" => sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : RoundSphereQuotient E 3}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

/-- At an interior radius the actual angular parametrization is smooth and immersive. -/
theorem angular_slice_immersion (r : positiveRadius) (h : ∀ z : Q.Q, (r,z) ∈ e.source) :
    let j (z : Q.Q) := e (r,z)
    ContMDiff (𝓡 3) (𝓡 4) ∞ j ∧ ∀ z, Function.Injective (mfderiv (𝓡 3) (𝓡 4) j z) := by
  let i (z : Q.Q) := (r,z)
  have hi : ContMDiff (𝓡 3) J ∞ i := contMDiff_const.prodMk contMDiff_id
  refine ⟨fun z => ((e.isLocalDiffeomorphAt _ _ _ (h z)).contMDiffAt.comp z (hi z)),?_⟩
  intro z
  have he := e.isLocalDiffeomorphAt _ _ _ (h z)
  have hli := mfderiv_comp z (mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 3) (x := i z))
    (hi.mdifferentiableAt (by simp))
  have hh : Function.Injective (mfderiv (𝓡 3) J i z) := by
    intro v w hvw
    have h' := congrArg (fun t => mfderiv J (𝓡 3) Prod.snd (i z) t) hvw
    let A := (mfderiv J (𝓡 3) Prod.snd (i z)).comp (mfderiv (𝓡 3) J i z)
    change A v = A w at h'
    dsimp only [A] at h'
    rw [← hli] at h'
    change (mfderiv (𝓡 3) (𝓡 3) id z) v = (mfderiv (𝓡 3) (𝓡 3) id z) w at h'
    simpa only [mfderiv_id,ContinuousLinearMap.id_apply] using h'
  change Function.Injective (mfderiv (𝓡 3) (𝓡 4) (e ∘ i) z)
  rw [mfderiv_comp z (he.contMDiffAt.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
  exact (he.isInvertible_mfderiv (by simp)).injective.comp hh

/-- Angular and Cartesian derivatives of the same sphere parametrization agree exactly,
including the length factor of the dilation into the original Euclidean collar. -/
theorem mfderiv_scaled_sphere_inclusion (r : positiveRadius) (z : S)
    (v : TangentSpace (𝓡 3) z) :
    mfderiv (𝓡 3) (𝓡 4) (fun w : S => r.val • w.val) z v = r.val • dIncl (n := 3) z v := by
  let T := (LinearEquiv.smulOfNeZero ℝ E r.val r.property.ne').toContinuousLinearEquiv
  have hT (y : E) : mfderiv (𝓡 4) (𝓡 4) T y = T.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact T.toContinuousLinearMap.fderiv
  change mfderiv (𝓡 3) (𝓡 4) (T ∘ Subtype.val) z v = _
  have h₁ : MDifferentiableAt (𝓡 4) (𝓡 4) (fun y : E => T y) z.val :=
    T.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val : S → E) z :=
    contMDiff_coe_sphere.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  exact (mfderiv_comp_apply z h₁ h₂ v).trans (by rw [hT]; rfl)

end DifferentialGeometry.FourManifold
