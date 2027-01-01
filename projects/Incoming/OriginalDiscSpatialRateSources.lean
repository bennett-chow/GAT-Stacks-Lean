/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSpatialRate
import OriginalDiscSystemAbsorptionSources

/-! # First prolongation of the actual evolution equation -/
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

/-- No separate evolution of the gradient is assumed. The
time derivative is obtained on the given open product. -/
def nativeDiscProlongationContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (b : Fin m → X)
    (A : Fin m → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (I : Set ℝ) (Ω : Set X),
    let D := fun t => fderiv ℝ (w t)
    let H := fun t => fderiv ℝ (D t)
    IsOpen I → IsOpen Ω → ContDiffOn ℝ ∞ (Function.uncurry w) (I ×ˢ Ω) →
    (∀ t ∈ I, ∀ z ∈ Ω,
      HasDerivAt (fun r => w r z)
        ((∑ i, H t z (b i) (A i (w t z))) + f (w t z, D t z)) t) →
    ∀ t ∈ I, ∀ z ∈ Ω, (∀ i, DifferentiableAt ℝ (A i) (w t z)) →
      DifferentiableAt ℝ f (w t z, D t z) →
      HasDerivAt (fun r => D r z)
        ((∑ i, fderiv ℝ (H t) z (b i) (A i (w t z))) +
          (fderiv ℝ f (w t z, D t z)).comp ((D t z).prod (H t z)) +
          ∑ i, (H t z (b i)).comp ((fderiv ℝ (A i) (w t z)).comp (D t z))) t

/-- The differentiated law is for the actual Fréchet derivative.
Only the given open set is used for commuting the two operations. -/
theorem native_disc_prolongation : nativeDiscProlongationContract := by
  intro X F _ _ _ _ m b A f w I Ω D H hi ho hw he t ht z hz ha hf
  have hd : ContDiffOn ℝ ∞ (Function.uncurry D) (I ×ˢ Ω) :=
    hw.fderiv_snd ho (by simp)
  have hslice : ContDiffOn ℝ ∞ (fun r => D r z) I :=
    hd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr, hz⟩)
  have hs : ContDiffOn ℝ ∞ (w t) Ω :=
    hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨ht, hy⟩)
  have hcomm := DifferentialGeometry.Analysis.fderiv_derivWithin_time_comm
    (G := w) hi.uniqueDiffOn (by rw [hi.interior_eq]; exact subset_closure) ho ht hz hw
  have hloc : (fun y => derivWithin (fun r => w r y) I t) =ᶠ[𝓝 z]
      fun y => (∑ i, H t y (b i) (A i (w t y))) + f (w t y, D t y) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (he t ht y hy).hasDerivWithinAt.derivWithin (hi.uniqueDiffOn t ht)
  have htime := ((hslice.contDiffAt (hi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  apply htime.congr_deriv
  rw [← derivWithin_of_isOpen hi ht, ← hcomm, hloc.fderiv_eq]
  exact (native_disc_spatial_rate b A f (w t) z (hs.contDiffAt (ho.mem_nhds hz)) ha hf).fderiv

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_prolongation))

end DifferentialGeometry.PDE.RicciFlow
end
