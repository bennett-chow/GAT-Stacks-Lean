/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchwarzMass

/-! # Trace growth in the physical orthonormal frame -/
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

/-- A single ambient form bound and the metric comparison on
one slice give an exponential ceiling for the normalized trace. -/
def nativeDiscTraceGrowthContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
  ∀ (h : SmoothRiemannianMetric II M) (B : Form E M 2) (H r : ℝ),
    CanonicalKahler.Hermitian h → 0 ≤ H → 0 < r →
    IsSemipositive11 (H • canonicalFundamentalForm h - B) →
    ∀ (x : M) (F : C^∞⟮II, M; ℝ⟯) (s z : ℝ),
      (∀ v : TangentSpace II x, let e := ![v, J x v]
        r * manifoldDdc J F F.contMDiff x e ≤ B x e) →
      4 * s = laplacian (LeviCivita g) g F x →
      (∀ v, Real.exp (-z) * h.inner x v v ≤ g.inner x v v) →
      s ≤ ((Module.finrank ℝ E : ℝ) * H / (4 * r)) * Real.exp z

open private clock_lap_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian

omit [SigmaCompactSpace M] in
/-- The same real trace used for the lower comparison now bounds
the normalized trace above, with no inverse of the resolution map. -/
theorem native_disc_trace_growth (g : SmoothRiemannianMetric II M) :
    nativeDiscTraceGrowthContract g := by
  intro hg h B H r hh hH hr hdom x F s z hF he hm
  let b := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [b, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  have hδ : laplacian (LeviCivita g) g F x = ΔG g F x := laplacian_levi_eq g F.contMDiff x
  rw [hδ, clock_lap_sum g hg x b ho F] at he
  have hsum : r * (4 * s) ≤ ∑ _i : Fin (Module.finrank ℝ E), H * Real.exp z := by
    rw [he, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hm (b i)
    rw [ho, ite_eq_left rfl, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hi
    have hu := hdom.2 x (b i)
    let e := ![b i, J x (b i)]
    rw [sub_eq_add_neg] at hu
    change 0 ≤ H * canonicalFundamentalForm h x e + (-1) * B x e at hu
    have hline : B x e ≤ H * canonicalFundamentalForm h x e := by linarith only [hu]
    unfold e at hline
    rw [canonicalFundamentalForm_apply h hh, hh] at hline
    exact (hF _).trans (hline.trans (mul_le_mul_of_nonneg_left hi hH))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * r)]
  linarith only [hsum]

end DifferentialGeometry.PDE.RicciFlow
end
