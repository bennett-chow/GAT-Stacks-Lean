/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIntrinsicKahler

/-! # Spatial derivatives of a time primitive -/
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

/-- Time differentiation of every spatial derivative of a primitive on
an open cylinder. The given rate need only agree on that cylinder. -/
def nativeDiscPrimitiveRateContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w u : ℝ → X → F) (I : Set ℝ) (Ω : Set X),
    IsOpen I → IsOpen Ω → ContDiffOn ℝ ∞ (Function.uncurry w) (I ×ˢ Ω) →
    (∀ t ∈ I, ∀ z ∈ Ω, HasDerivAt (fun r => w r z) (u t z) t) →
    ∀ k : ℕ, ContDiffOn ℝ ∞
      (Function.uncurry fun t => iteratedFDeriv ℝ k (w t)) (I ×ˢ Ω) ∧
      ∀ t ∈ I, ∀ z ∈ Ω, HasDerivAt (fun r => iteratedFDeriv ℝ k (w r) z)
        (iteratedFDeriv ℝ k (u t) z) t

private theorem spatial_rate {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w u : ℝ → X → F) {I : Set ℝ} {Ω : Set X}
    (hi : IsOpen I) (ho : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (I ×ˢ Ω))
    (he : ∀ t ∈ I, ∀ z ∈ Ω, HasDerivAt (fun r => w r z) (u t z) t)
    {t : ℝ} (ht : t ∈ I) {z : X} (hz : z ∈ Ω) :
    HasDerivAt (fun r => fderiv ℝ (w r) z) (fderiv ℝ (u t) z) t := by
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × X => fderiv ℝ (w p.1) p.2) (I ×ˢ Ω) :=
    hw.fderiv_snd ho (by simp)
  have hs : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (w r) z) I :=
    hd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr, hz⟩)
  have hc := DifferentialGeometry.Analysis.fderiv_derivWithin_time_comm
    (G := w) hi.uniqueDiffOn (by rw [hi.interior_eq]; exact subset_closure) ho ht hz hw
  have hl : (fun y => derivWithin (fun r => w r y) I t) =ᶠ[𝓝 z] u t := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (he t ht y hy).hasDerivWithinAt.derivWithin (hi.uniqueDiffOn t ht)
  apply ((hs.contDiffAt (hi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt.congr_deriv
  rw [← derivWithin_of_isOpen hi ht, ← hc, hl.fderiv_eq]

/-- Commute first on the open spatial germ, then uncurry each
successive derivative by a fixed continuous linear isometry. -/
theorem native_disc_primitive_rate : nativeDiscPrimitiveRateContract := by
  intro X F _ _ _ _ w u I Ω hi ho hw he k
  induction k with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ X F).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
    exact ⟨L.contDiff.comp_contDiffOn hw, fun t ht z hz =>
      L.hasFDerivAt.comp_hasDerivAt t (he t ht z hz)⟩
  | succ k ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => X) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hd := ih.1.fderiv_snd ho (m := ∞) (by simp)
    refine ⟨L.contDiff.comp_contDiffOn hd, ?_⟩
    intro t ht z hz
    exact L.hasFDerivAt.comp_hasDerivAt t
      (spatial_rate _ _ hi ho ih.1 ih.2 ht hz)

end DifferentialGeometry.PDE.RicciFlow
end
