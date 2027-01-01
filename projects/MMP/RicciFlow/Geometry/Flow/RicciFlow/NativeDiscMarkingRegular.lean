/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSlice

/-! # Local data for the induced volume of a principal piece -/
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

open MvPolynomial

/-- Local data for induced volume in a chart at the missing
point. The count precedes all projections and their values. -/
def nativeDiscMarkingArea {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  S ⊆ U ∧ IsOpen U ∧ x ∈ U ∧
    ∃ (n j : ℕ) (w : E → Fin n → ℂ) (N : ℕ),
      0 < j ∧ (∀ z ∈ S, nativeDiscMarkingPatch S z j) ∧
      ContDiffAt ℂ ∞ w x ∧ Function.Injective (fderiv ℂ w x) ∧
      ∀ (L : (Fin n → ℂ) →L[ℂ] (Fin j → ℂ)) (b : Fin j → ℂ) (B : Set E), B ⊆ S →
        (∀ z ∈ B, L (w z) = b ∧
          ∃ G : EuclideanSpace ℂ (Fin j) → E, G 0 = z ∧
            DifferentiableAt ℂ G 0 ∧ (∀ᶠ a in 𝓝 0, G a ∈ S) ∧
            Function.Surjective (fderiv ℂ (L ∘ w ∘ G) 0)) →
        B.Finite ∧ B.ncard ≤ N

/-- A fixed presentation without existential replacement of
the polynomial system or of its chosen rank. -/
def nativeDiscMarkingRegularContract : Prop :=
  ∀ {n m k : ℕ} (V : Set (Fin n → ℂ)) (P : Fin m → MvPolynomial (Fin n) ℂ)
    (s : Fin k → Fin m) (t : Fin k → Fin n),
    V = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) →
    Ideal.span (Set.range P) = MvPolynomial.vanishingIdeal ℂ V →
    let J := Matrix.of fun a r => MvPolynomial.pderiv r (P a)
    (∀ y ∈ V, ∀ a b, MvPolynomial.eval y
      (J.submatrix (Fin.cons a s) (Fin.cons b t)).det = 0) →
    let R := {w ∈ V | MvPolynomial.eval w (J.submatrix s t).det ≠ 0}
    ∀ y ∈ R, nativeDiscMarkingPatch R y (n - k)

open private polynomial_smooth affine_minors from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private minor_onto from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

/-- Use the selected equations and the full residual with the
identical rank and pivot that enter the count. -/
theorem native_disc_marking_regular : nativeDiscMarkingRegularContract := by
  intro n m k V P s t he hspan J hv R a ha
  let F := fun z i => eval z (P (s i))
  have hzero (j) : eval a (P j) = 0 := by
    have h : P j ∈ vanishingIdeal ℂ V := by
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self j)
    exact mem_vanishingIdeal_iff.mp h a ha.1
  let Q := fun z j => eval z (P j)
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun j => polynomial_smooth (P j)
  have hf : ContDiffAt ℂ 2 F a := contDiffAt_pi.mpr fun j =>
    (polynomial_smooth (P (s j))).contDiffAt
  have hsur : Function.Surjective (fderiv ℂ F a) := by
    intro b
    obtain ⟨w, hw⟩ := minor_onto (fderiv ℂ Q a) s t ((affine_minors P a s t).trans_ne ha.2) b
    refine ⟨w, ?_⟩
    funext j
    exact (DFunLike.congr_fun (fderiv_apply (hf.differentiableAt (by decide)) j) w).symm.trans
      ((DFunLike.congr_fun (fderiv_apply (hq.differentiable (by decide) a) (s j)) w).trans
        (congrFun hw j))
  obtain ⟨G, L, hG, hL, hg, hl, hsol, hret⟩ :=
    native_disc_marking_kernel F a (funext fun j => hzero (s j)) hf hsur
  have hmem : G 0 ∈ R := hG.symm ▸ ha
  have hres := native_disc_marking_residual V P s t he hspan hv G hmem.1 hmem.2 hg
    (hsol.mono fun _ h j => congrFun h.1 j)
  refine ⟨G, L, hG, hL, hg, hl.contDiffAt, (hres.and hsol).mono fun _ h => ⟨h.1, h.2.2⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hret.filter_mono nhdsWithin_le_nhds] with w hw hr'
  apply hr'
  funext j
  have h : P (s j) ∈ vanishingIdeal ℂ V := by
    rw [← hspan]
    exact Ideal.subset_span (Set.mem_range_self _)
  exact mem_vanishingIdeal_iff.mp h w hw.1

end DifferentialGeometry.PDE.RicciFlow
end
