/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineGrowth

/-! # Joining the state and spatial derivative equations -/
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

/-- Keep the actual ordered pair and its actual derivative
in the complete source. The second component records the
variation of every principal direction. -/
def nativeDiscJetPairContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (t : ℝ) (z : X),
    let D := fun r => fderiv ℝ (w r)
    let H := fun r => fderiv ℝ (D r)
    let u := fun r x => (w r x, D r x)
    ContDiffAt ℝ ∞ (w t) z →
    HasDerivAt (fun r => w r z)
      ((∑ i, H t z (b i) (A i (w t z))) + f (w t z, D t z)) t →
    HasDerivAt (fun r => D r z)
      ((∑ i, fderiv ℝ (H t) z (b i) (A i (w t z))) +
        (fderiv ℝ f (w t z, D t z)).comp ((D t z).prod (H t z)) +
        ∑ i, (H t z (b i)).comp ((fderiv ℝ (A i) (w t z)).comp (D t z))) t →
    HasDerivAt (fun r => u r z)
      ((∑ i, fderiv ℝ (fderiv ℝ (u t)) z (b i) (A i (u t z).1)) +
        nativeDiscLiftSource b A f (u t z, fderiv ℝ (u t) z)) t

section Pair

variable {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem second_slot (u : X → F) (z a b : X) (h : ContDiffAt ℝ ∞ u z) :
    fderiv ℝ (fun y => fderiv ℝ u y b) z a = fderiv ℝ (fderiv ℝ u) z a b := by
  have h₁ := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  rw [(h₁.clm_apply (hasFDerivAt_const (𝕜 := ℝ) b z)).fderiv]
  simp

private theorem pair_hessian (u : X → F) (v : X → G) (z a b : X)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    fderiv ℝ (fderiv ℝ (fun y => (u y, v y))) z a b =
      (fderiv ℝ (fderiv ℝ u) z a b, fderiv ℝ (fderiv ℝ v) z a b) := by
  have he : (fun y => fderiv ℝ (fun p => (u p, v p)) y b) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ u y b, fderiv ℝ v y b) := by
    filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp),
      (hv.of_le (m := 1) (by simp)).eventually (by simp)] with y h₁ h₂
    rw [(h₁.differentiableAt_one.hasFDerivAt.prodMk h₂.differentiableAt_one.hasFDerivAt).fderiv]
    rfl
  have h₁ := (hu.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have h₂ := (hv.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have hb := hasFDerivAt_const (𝕜 := ℝ) b z
  rw [← second_slot _ _ _ _ (hu.prodMk hv), he.fderiv_eq,
    ((h₁.clm_apply hb).prodMk (h₂.clm_apply hb)).fderiv]
  simp

end Pair

/-- Substitute the actual Hessian into the enlarged source
by projection. Preserve the principal term in both components. -/
theorem native_disc_jet_pair : nativeDiscJetPairContract := by
  intro X F _ _ _ _ _ _ b A f w t z D H u h hp hq
  have hd : ContDiffAt ℝ ∞ (D t) z := h.fderiv_right (by simp)
  have hu : fderiv ℝ (u t) z = (D t z).prod (H t z) :=
    ((h.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hd.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hh : (ContinuousLinearMap.snd ℝ F (X →L[ℝ] F)).comp (fderiv ℝ (u t) z) = H t z := by
    rw [hu]
    rfl
  have he (a d : X) : fderiv ℝ (fderiv ℝ (u t)) z a d =
      (H t z a d, fderiv ℝ (H t) z a d) := pair_hessian _ _ z a d h hd
  apply (hp.prodMk hq).congr_deriv
  unfold nativeDiscLiftSource
  dsimp only
  rw [hh]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, he]
    rfl
  · simp only [Prod.snd_add, Prod.snd_sum, he, add_assoc]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
