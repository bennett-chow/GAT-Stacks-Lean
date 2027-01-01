/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineGrowth
import OriginalDiscPrincipalTraceSources

/-! # The forcing of the enlarged state preserves the growth estimates -/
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

open FCapacityCanonicalApproximation

/-- The new source has controlled growth even when the
original smooth forcing has no global bound in the derivative. -/
def nativeDiscLiftGrowthContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F) (U : Set F),
    IsOpen U → (∀ i, ContDiffOn ℝ ∞ (A i) U) → ContDiffOn ℝ ∞ f (U ×ˢ univ) →
    let V := U ×ˢ (univ : Set (X →L[ℝ] F))
    ContDiffOn ℝ ∞ (nativeDiscLiftSource b A f) (V ×ˢ univ) ∧
      nativeDiscJetGrowth V (nativeDiscLiftSource b A f)

/-- On the enlarged state, the derivative of the old forcing
is a coefficient. The only new derivative argument enters
affinely, including in the principal variation term. -/
theorem native_disc_lift_growth : nativeDiscLiftGrowthContract := by
  intro X F _ _ _ _ _ _ b A f U ho ha hf V
  let W := F × (X →L[ℝ] F)
  let S := V ×ˢ (univ : Set (X →L[ℝ] W))
  let h := fun p : W × (X →L[ℝ] W) => (ContinuousLinearMap.snd ℝ F (X →L[ℝ] F)).comp p.2
  have hv : IsOpen V := ho.prod isOpen_univ
  have hh : ContDiffOn ℝ ∞ h S := contDiffOn_const.clm_comp contDiffOn_snd
  have hd : ContDiffOn ℝ ∞ (fun p : W × (X →L[ℝ] W) => p.1.2.prod (h p)) S := by
    apply contDiffOn_clm_apply.mpr
    intro v
    exact (contDiffOn_fst.snd.clm_apply contDiffOn_const).prodMk (hh.clm_apply contDiffOn_const)
  have hs : ContDiffOn ℝ ∞ (nativeDiscLiftSource b A f) S := by
    have hdF := (hf.fderiv_of_isOpen (m := ∞) hv (by simp)).comp
      (contDiffOn_fst (s := S)) (fun _ hp => hp.1)
    refine (hf.comp contDiffOn_fst (fun _ hp => hp.1)).prodMk ((hdF.clm_comp hd).add ?_)
    refine ContDiffOn.sum fun i _ => ?_
    have hdA := ((ha i).fderiv_of_isOpen (m := ∞) ho (by simp)).comp
      (contDiffOn_fst (s := S)).fst (fun _ hp => hp.1.1)
    exact (hh.clm_apply contDiffOn_const).clm_comp (hdA.clm_comp contDiffOn_fst.snd)
  refine ⟨hs, native_disc_affine_growth V _ hv hs ?_⟩
  intro x _ d r
  apply Prod.ext
  · simp [nativeDiscLiftSource]
  apply ContinuousLinearMap.ext
  intro v
  let S₁ := ∑ i, (d (b i)).2 ((fderiv ℝ (A i) x.1) (x.2 v))
  suffices fderiv ℝ f x (x.2 v, r • (d v).2) + r • S₁ =
      fderiv ℝ f x (x.2 v, 0) +
        r • (fderiv ℝ f x (x.2 v, (d v).2) + S₁ - fderiv ℝ f x (x.2 v, 0)) by
    simpa [nativeDiscLiftSource, _root_.sum_apply, S₁, Finset.smul_sum] using this
  have he : (x.2 v, r • (d v).2) = (x.2 v, (0 : X →L[ℝ] F)) +
      r • ((x.2 v, (d v).2) - (x.2 v, (0 : X →L[ℝ] F))) := by
    ext <;> simp
  rw [he, _root_.map_add, _root_.map_smul, _root_.map_sub]
  simp only [smul_sub, smul_add]
  abel

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_lift_growth))

end DifferentialGeometry.PDE.RicciFlow
end
