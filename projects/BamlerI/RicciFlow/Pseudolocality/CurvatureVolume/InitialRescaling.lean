/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Normalization
import RicciFlow.Pseudolocality.CurvatureVolume.Solution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation

/-!
# Rescaling the same initial-to-selected-time curvature cylinder

The initial slice stays at zero. The selected pole becomes the included
terminal slice and has full curvature norm one. The same fixed initial ball
and its cap are transported, with no new flow or kernel chosen.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] in
/-- The two curvature APIs agree before and after squaring; no norm-square is
mistaken for the full norm in the rescaling argument. -/
theorem curvatureNorm_sq_solution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    curvatureNorm (S.base.metric t) x ^ 2 = nablaKRm04NormSqIntrinsic S 0 t x := by
  simp only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero]
  exact Real.sq_sqrt (normSq0S_nonneg _ _ _ _)

omit [I.Boundaryless] [T2Space M] in
/-- Initial and positive-time bounds combine on the physical closed slab. -/
theorem curvature_cap_Icc_of_initial_and_Ioc
    {g : ℝ → SmoothRiemannianMetric I M} {a T Q : ℝ} {U : Set M}
    (hinit : ∀ x ∈ U, curvatureNorm (g a) x ≤ Q)
    (hcap : ∀ t ∈ Ioc a T, ∀ x ∈ U, curvatureNorm (g t) x ≤ Q) :
    ∀ t ∈ Icc a T, ∀ x ∈ U, curvatureNorm (g t) x ≤ Q := by
  intro t ht x hx
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · simpa only [← heq] using hinit x hx
  · exact hcap t ⟨hlt, ht.2⟩ x hx

omit [I.Boundaryless] in
/-- Exact curvature bounds on the forward rescaled initial cylinder. -/
theorem rescaled_initial_curvature_cylinder
    {g : ℝ → SmoothRiemannianMetric I M} {T Q A : ℝ} (hQ : 0 < Q) (p : M)
    (hcap : ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (g 0) p (A / Real.sqrt Q),
      curvatureNorm (g t) x ≤ 4 * Q)
    (hinit : ∀ x ∈ riemannianBallOf (g 0) p (A / Real.sqrt Q),
      curvatureNorm (g 0) x ≤ 1)
    (hpole : curvatureNorm (g T) p = Q) :
    let ĝ := fun s => scaleMetric Q hQ (g (s / Q))
    curvatureNorm (ĝ (Q * T)) p = 1 ∧
      (∀ x ∈ riemannianBallOf (ĝ 0) p A, curvatureNorm (ĝ 0) x ≤ Q⁻¹) ∧
      ∀ s ∈ Icc 0 (Q * T), ∀ x ∈ riemannianBallOf (ĝ 0) p A,
        curvatureNorm (ĝ s) x ≤ 4 := by
  let ĝ := fun s => scaleMetric Q hQ (g (s / Q))
  have hrad : Real.sqrt Q * (A / Real.sqrt Q) = A := by
    field_simp
  have hball : riemannianBallOf (ĝ 0) p A =
      riemannianBallOf (g 0) p (A / Real.sqrt Q) := by
    have hh := riemannianBallOf_scaleMetric Q hQ (g 0) p (A / Real.sqrt Q)
    simpa only [ĝ, zero_div, hrad] using hh
  refine ⟨?_, ?_, ?_⟩
  · change Real.sqrt _ = 1
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    change Q⁻¹ * curvatureNorm (g ((Q * T) / Q)) p = 1
    rw [mul_div_cancel_left₀ _ hQ.ne', hpole, inv_mul_cancel₀ hQ.ne']
  · intro x hx
    change Real.sqrt _ ≤ _
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric, zero_div]
    have hh := mul_le_mul_of_nonneg_left (hinit x (hball ▸ hx)) (inv_nonneg.mpr hQ.le)
    simpa only [mul_one, curvatureNorm] using hh
  · intro s hs x hx
    have ht : s / Q ∈ Icc 0 T := ⟨div_nonneg hs.1 hQ.le,
      (div_le_iff₀ hQ).mpr (by nlinarith only [hs.2])⟩
    change Real.sqrt _ ≤ _
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    have hh := mul_le_mul_of_nonneg_left (hcap _ ht x (hball ▸ hx))
      (inv_nonneg.mpr hQ.le)
    have heq : Q⁻¹ * (4 * Q) = 4 := by field_simp
    exact hh.trans_eq heq

variable [CompleteSpace E] [SigmaCompactSpace M]

/-- The very same rescaled family packaged as the receiver's actual pointed
solution on its closed initial-to-pole interval. -/
def rescaledInitialPointedFlow
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (hg : IsRicciFlowOn g (Icc 0 T)) (Q : ℝ) (hQ : 0 < Q) (p : M) :
    PointedFlowData I (RealTimeInterval.closed 0 (Q * T) (mul_pos hQ hT).le) where
  M := M
  basepoint := p
  S := { base.metric := fun s => scaleMetric Q hQ (g (s / Q)) }
  isSolution := by
    have hh : IsRicciFlowOn (fun s => scaleMetric Q hQ (g (s / Q))) (Icc 0 (Q * T)) := by
      simpa only [zero_add] using
        (hg.parabolic Q hQ 0).mono (by
          simpa only [zero_add] using parabolic_closed_slab_subset (a := 0) (T := T) hQ)
    exact hh.isSolutionOn (uniqueDiffOn_Icc (mul_pos hQ hT))

end RicciFlow.Pseudolocality
