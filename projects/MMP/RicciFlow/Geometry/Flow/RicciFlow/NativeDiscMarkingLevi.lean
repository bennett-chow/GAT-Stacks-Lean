/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingDescent

/-! # Terminal Levi formula in an ambient chart -/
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

/-- The smooth terminal metric in a holomorphic chart is
the real diagonal Levi form of any germ representing the sum
of the terminal scalar and its local background potential. -/
def nativeDiscMarkingLeviContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : Form E M 2)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), CanonicalKahler.Hermitian g →
    canonicalFundamentalForm g = B + manifoldDdc J f f.contMDiff →
    ∀ c : OpenPartialHomeomorph M E, c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
    ∀ z ∈ c.target, ∀ V P : E → ℝ, ContDiffAt ℝ 2 P z →
    V =ᶠ[𝓝 z] (fun x => f (c.symm x) + P x) →
    let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z
    (∀ w, nativeDiscLevi P z w = B (c.symm z) ![d w, J (c.symm z) (d w)]) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 c.symm z ∧ ContDiffAt ℝ 2 V z ∧
      ∀ w, g.inner (c.symm z) (d w) (d w) = nativeDiscLevi V z w

/-- Differentiate only in the smooth germ. The Hermitian
identity converts the fundamental form into the real diagonal. -/
theorem native_disc_marking_levi : nativeDiscMarkingLeviContract := by
  intro E _ _ _ M _ _ _ g B f hg he c hc z hz V P hP hV d hB
  have h₁ := contMDiffAt_symm_of_mem_maximalAtlas hc hz
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hz
  obtain ⟨hf, hd⟩ := native_disc_intrinsic_levi f c.symm z (⇑f ∘ c.symm) h₁ EventuallyEq.rfl
  refine ⟨h₂.of_le (by simp), (hf.add hP).congr_of_eventuallyEq hV, ?_⟩
  intro w
  have hsum : nativeDiscLevi V z w =
      nativeDiscLevi (⇑f ∘ c.symm) z w + nativeDiscLevi P z w := by
    have hloc : nativeDiscLevi V z w =
        nativeDiscLevi (fun y => f (c.symm y) + P y) z w := by
      unfold nativeDiscLevi
      rw [(hV.fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [hloc]
    simpa only [one_mul, add_zero, Function.comp_apply] using
      (native_disc_affine_levi _ _ _ 1 0 hf hP).2 w
  have hvalue := hsum.trans (congrArg₂ (· + ·) (hd w) (hB w))
  rw [hvalue, add_comm]
  change _ = (B + manifoldDdc J f f.contMDiff) (c.symm z) ![d w, J (c.symm z) (d w)]
  rw [← he, canonicalFundamentalForm_apply g hg, hg]

end DifferentialGeometry.PDE.RicciFlow
end
