/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviOverlap

/-! # The affine potential inequality from a chart margin -/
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

/-- Transfer the chart comparison to every tangent vector and
retain the exact affine coefficient in the potential estimate. -/
def nativeDiscTraceMarginContract (B : Form E M 2) : Prop :=
  ∀ (c : OpenPartialHomeomorph M E) (z : E) (r : ℝ)
    (F : C^∞⟮II, M; ℝ⟯) (P H : E → ℝ),
    c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M → z ∈ c.target →
    let x := c.symm z
    let d := mfderiv II II c.symm z
    let A := manifoldDdc J F F.contMDiff
    (∀ w, r * nativeDiscLevi H z w ≤ nativeDiscLevi P z w) →
    (∀ w, nativeDiscLevi P z w = B x ![d w, J x (d w)]) →
    (∀ w, nativeDiscLevi H z w = A x ![d w, J x (d w)]) →
    (∀ v : TangentSpace II x, let e := ![v, J x v]
      r * A x e ≤ B x e) ∧
    ∀ (g : SmoothRiemannianMetric II M) (χ : Form E M 2) (f : C^∞⟮II, M; ℝ⟯)
      (T t : ℝ), CanonicalKahlerPotential.IsKahler g → t ∈ Ioo 0 T →
      (∀ v : TangentSpace II x, let e := ![v, J x v]
        0 ≤ B x e + T * χ x e) →
      canonicalFundamentalForm g = B + t • χ + manifoldDdc J f f.contMDiff →
      ΔG g f x + (1 - t / T) * r * laplacian (LeviCivita g) g F x ≤
        (Module.finrank ℝ E : ℝ)

omit [SigmaCompactSpace M] in
/-- Take the convex combination of the original chart margin
and the terminal sign before tracing on the physical tangent space. -/
theorem native_disc_trace_margin (B : Form E M 2) : nativeDiscTraceMarginContract B := by
  intro c z r F P H hc hz x d A hcomp hB hF
  have hm (v : TangentSpace II x) : r * A x ![v, J x v] ≤ B x ![v, J x v] := by
    have ht := ComplexManifold.maximalAtlas_real hc
    have hd : c.MDifferentiable II II :=
      ⟨(contMDiffOn_of_mem_maximalAtlas ht).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas ht).mdifferentiableOn (by simp)⟩
    obtain ⟨w, hw⟩ := (hd.symm.mfderiv_bijective hz).2 v
    change d w = v at hw
    rw [← hw, ← hF w, ← hB w]
    exact hcomp w
  refine ⟨hm, ?_⟩
  intro g χ f T t hg ht hend he
  have hT := ht.1.trans ht.2
  have ha : 0 ≤ t / T := div_nonneg ht.1.le hT.le
  have hb : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr ht.2.le)
  have haux := native_disc_clock_laplacian g hg F f (-((1 - t / T) * r)) x (by
    intro v e
    have h₁ : 0 ≤ (1 - t / T) * (B x e - r * A x e) :=
      mul_nonneg hb (sub_nonneg.mpr (hm v))
    have h₂ : 0 ≤ t / T * (B x e + T * χ x e) := mul_nonneg ha (hend v)
    rw [he]
    change 0 ≤ B x e + t * χ x e + manifoldDdc J f f.contMDiff x e +
      -((1 - t / T) * r) * A x e - manifoldDdc J f f.contMDiff x e
    have h₃ := congrArg (fun u => u * χ x e) (div_mul_cancel₀ t hT.ne')
    linarith only [h₁, h₂, h₃])
  have hL : laplacian (LeviCivita g) g F x = ΔG g F x :=
    laplacian_levi_eq g F.contMDiff x
  rw [hL]
  linarith only [haux]

end DifferentialGeometry.PDE.RicciFlow
end
