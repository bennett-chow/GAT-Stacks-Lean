/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.RicciCutoffGap
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-! Transition-width Ricci cutoffs at arbitrary positive geometric scales. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]


/-- Actual metric scaling gives smooth cutoffs for arbitrary separated radii
within B(2R), with the inverse-square bound in the original transition width. -/
theorem exists_smooth_ricci_cutoff_between_radii_at_scale
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R a b : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R ^ 2)) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o ((a + b) / 2) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o a) ∧
      (∀ x, normGradSqFun g χ x ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let c := (R⁻¹) ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric c hc g
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric c hc g o (t * R)
    have heq : Real.sqrt c * (t * R) = t := by
      rw [show Real.sqrt c = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hclosed (t : ℝ) :
      riemannianClosedBallOf g' o t = riemannianClosedBallOf g o (t * R) := by
    have hh := riemannianClosedBallOf_scaleMetric c hc g o (t * R)
    have heq : Real.sqrt c * (t * R) = t := by
      rw [show Real.sqrt c = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    change -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (scaleMetric c hc g).inner x v v ≤
      ricciTensor (scaleMetric c hc g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    convert hRic x hx' v using 1
    dsimp only [c]
    ring
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχone, hχg, hχl⟩ :=
    exists_smooth_ricci_cutoff_between_radii g' (hg.scaleMetric c hc) hn o
      (div_nonneg ha hR.le) ((div_lt_div_iff_of_pos_right hR).mpr hab)
      ((div_le_iff₀ hR).mpr hb) hRic'
  have hmid : ((a / R + b / R) / 2) * R = (a + b) / 2 := by field_simp
  rw [hclosed, hmid] at hχs
  rw [hclosed, div_mul_cancel₀ a hR.ne'] at hχone
  have hfactor : (ricciCutoffGapBound (Module.finrank ℝ E) /
      (b / R - a / R) ^ 2) / R ^ 2 =
      ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 := by
    rw [← sub_div, div_pow]
    field_simp
  refine ⟨χ, hχ, hχc, hχs, hχ01, hχone, ?_, ?_⟩
  · intro x
    have hh := hχg x
    change normGradSqFun (scaleMetric c hc g) χ x ≤ _ at hh
    rw [normGradSqFun_scaleMetric] at hh
    change ((R⁻¹) ^ 2)⁻¹ * normGradSqFun g χ x ≤ _ at hh
    rw [inv_pow, inv_inv] at hh
    exact ((le_div_iff₀ (sq_pos_of_pos hR)).mpr
      (by simpa only [mul_comm] using hh)).trans_eq hfactor
  · intro x
    have hh := hχl x
    change |laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g) χ x| ≤ _ at hh
    have hconn : LeviCivita (scaleMetric c hc g) = LeviCivita g :=
      lcConn_scaleMetric c hc g
    rw [hconn, laplacian_scaleMetric c hc (LeviCivita g) g
      ((gradientFun_contMDiffAt g hχ.contMDiffAt).mdifferentiableAt (by simp))] at hh
    change |((R⁻¹) ^ 2)⁻¹ * laplacian (LeviCivita g) g χ x| ≤ _ at hh
    rw [inv_pow, inv_inv, abs_mul, abs_of_nonneg (sq_nonneg R)] at hh
    exact ((le_div_iff₀ (sq_pos_of_pos hR)).mpr
      (by simpa only [mul_comm] using hh)).trans_eq hfactor
end DifferentialGeometry
