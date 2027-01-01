/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.InitialBallCurvature
import RicciFlow.Geometry.Flow.RicciFlow.CurvatureDistanceEndpoints

/-!
# Finite cutoff propagation under an initial-ball curvature cap

This is the bounded rescaled-time input to the Lu point-selection argument.
The cap is an explicit intermediate assumption on a fixed initial ball.
The final curvature-volume theorem is not assumed or asserted here.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Pseudolocality RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- The boundary error for the fixed inner comparison radius one. -/
def curvatureCutoffError (d : ℕ) (Q Csq w : ℝ) : ℝ :=
  Csq / w ^ 2 + Analysis.CutoffProfile.derivBound *
    ((2 * ((d : ℝ) - 1) * Analysis.CutoffProfile.derivBound ^ 2 +
      (d : ℝ) ^ 2 * Q) / w + 1 / w ^ 2)

theorem curvatureCutoffError_nonneg {d : ℕ} (hd : 1 ≤ d)
    {Q Csq w : ℝ} (hQ : 0 ≤ Q) (hCsq : 0 ≤ Csq) (hw : 0 ≤ w) :
    0 ≤ curvatureCutoffError d Q Csq w := by
  have hd' : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hD := Analysis.CutoffProfile.derivBound_nonneg
  unfold curvatureCutoffError
  positivity

/-- The actual cutoff boundary error vanishes when the outer radius diverges. -/
theorem curvatureCutoffError_tendsto (d : ℕ) (Q Csq : ℝ) :
    Tendsto (curvatureCutoffError d Q Csq) atTop (𝓝 0) := by
  have hi : Tendsto (fun w : ℝ => w⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := ((hi.pow 2).const_mul Csq).add
    (((hi.const_mul (2 * ((d : ℝ) - 1) * Analysis.CutoffProfile.derivBound ^ 2 +
      (d : ℝ) ^ 2 * Q)).add (hi.pow 2)).const_mul Analysis.CutoffProfile.derivBound)
  convert hh using 1 <;> simp [funext_iff, curvatureCutoffError, div_eq_mul_inv, inv_pow]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Uniform finite-cutoff estimate from a point-selected fixed initial-ball cap.
Both physical endpoints are included. The exponential spatial buffer is explicit. -/
theorem curvatureNormSq_bound_of_initial_ball_cap
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T L w Q A Csq : ℝ} (hT : 0 < T) (hw : 1 ≤ w)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hbuffer : 2 * w ≤ Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * Q * T)) * L)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioo 0 T ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric 0 T) (p : M)
    (hinit : ∀ x ∈ riemannianBallOf (S.base.metric 0) p L,
      nablaKRm04NormSqIntrinsic S 0 0 x ≤ A)
    (hcap : ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (S.base.metric 0) p L,
      curvatureNorm (S.base.metric t) x ≤ Q) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p w,
      nablaKRm04NormSqIntrinsic S 0 t x ≤
        Real.exp ((rmTowerCost (Module.finrank ℝ E) 0 * Q) * t) *
          (A + (18 * curvatureCutoffError (Module.finrank ℝ E) Q Csq w * Q ^ 2) * t) := by
  have hcontain (t : ℝ) (ht : t ∈ Icc 0 T) :
      riemannianBallOf (S.base.metric t) p (2 * w) ⊆
        riemannianBallOf (S.base.metric 0) p L := by
    have hh := moving_ball_subset_initial_ball_of_curvature_bound S hS hQ p hslab hreg hcap ht
    simp only [sub_zero] at hh
    exact (riemannianBallOf_mono _ _ hbuffer).trans hh
  have hi : ∀ x ∈ riemannianBallOf (S.base.metric 0) p (2 * w),
      nablaKRm04NormSqIntrinsic S 0 0 x ≤ A :=
    fun x hx => hinit x (hcontain 0 ⟨le_rfl, hT.le⟩ hx)
  have hc : ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (S.base.metric t) p (2 * w),
      Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x) ≤ Q := by
    intro t ht x hx
    simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero,
      curvatureNorm_solution] using hcap t ht x (hcontain t ht hx)
  simpa only [curvatureCutoffError, div_one, mul_one] using
    curvatureNormSq_bound_on_distance_ball_Icc S hS hT (by norm_num : (0 : ℝ) < 1)
      hw hQ hA hCsq hsq hslab hreg hg p hi hc

end DifferentialGeometry.PDE.RicciFlow
