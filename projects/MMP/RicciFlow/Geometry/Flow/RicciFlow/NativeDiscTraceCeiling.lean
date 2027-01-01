/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReverseMargin

/-! # From a semipositive Levi trace to each tangent direction -/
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

/-- A nonnegative Levi form on the original tangent space is
bounded in every direction by its real trace times the metric. -/
def nativeDiscTraceCeilingContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
    ∀ (F : C^∞⟮II, M; ℝ⟯) (x : M),
      (∀ u : TangentSpace II x, 0 ≤ manifoldDdc J F F.contMDiff x ![u, J x u]) →
      ∀ u : TangentSpace II x,
        manifoldDdc J F F.contMDiff x ![u, J x u] ≤
          laplacian (LeviCivita g) g F x * g.inner x u u

open private clock_lap_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian
open private ortho_repr from RicciFlow.Geometry.Operator.KahlerDirichletHessian

private lemma diagonal_ceiling {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ v, 0 ≤ B v v) (v : V) (c : ℝ) (hc : 0 < c)
    (he : (∑ i, (b.repr v i) ^ 2) = c) :
    B v v ≤ (∑ i, B (b i) (b i)) * c := by
  let a := fun i => b.repr v i
  have h₁ : ∑ i, a i * B (b i) v = B v v := by
    have h := congrArg (fun w => B w v) (b.sum_repr v)
    simpa only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] using h
  have h₂ : ∑ i, a i * B v (b i) = B v v := by
    have h := congrArg (B v) (b.sum_repr v)
    simpa only [_root_.map_sum, map_smul, smul_eq_mul] using h
  have hs (i) : 0 ≤ c ^ 2 * B (b i) (b i) - c * (a i * B (b i) v) -
      c * (a i * B v (b i)) + a i ^ 2 * B v v := by
    have h := hB (c • b i - a i • v)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact h.trans_eq (by ring)
  have hl := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hs i)
  have he' : ∑ i, a i ^ 2 = c := he
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    h₁, h₂, he'] at hl
  apply le_of_mul_le_mul_left _ hc
  linarith only [hl]

omit [SigmaCompactSpace M] in
/-- Apply nonnegativity to the components orthogonal to the test
vector and trace in a real orthonormal frame for the current metric. -/
theorem native_disc_trace_ceiling (g : SmoothRiemannianMetric II M) :
    nativeDiscTraceCeilingContract g := by
  intro hg F x hF u
  let e := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  let B := FCapacityCanonicalApproximation.twistedForm (manifoldDdc J F F.contMDiff x) (J x)
  have hδ : laplacian (LeviCivita g) g F x = ΔG g F x := laplacian_levi_eq g F.contMDiff x
  rw [hδ, clock_lap_sum g hg x e ho F]
  change B u u ≤ (∑ i, B (e i) (e i)) * g.inner x u u
  by_cases hu : u = 0
  · simp [hu]
  refine diagonal_ceiling e B hF u _ (g.pos x u hu) ?_
  have h := congrArg (fun w => g.inner x w u) (e.sum_repr u)
  simpa only [_root_.map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, pow_two, ortho_repr g x e ho] using h

end DifferentialGeometry.PDE.RicciFlow
end
