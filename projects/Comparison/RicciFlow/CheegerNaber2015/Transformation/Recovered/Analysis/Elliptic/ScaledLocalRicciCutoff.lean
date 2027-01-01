/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalRicciCutoff
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-! Smooth Ricci cutoffs at arbitrary positive radii with the actual metric scaling. -/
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

/-- Actual rescaling gives a compact smooth cutoff at radius R with squared
 gradient and absolute Laplacian bounded by the same dimension constant over R². -/
theorem exists_smooth_cutoff_of_local_ricci_at_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R : ℝ} (hR : 0 < R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R ^ 2)) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2 * R) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o R) ∧
      (∀ x, normGradSqFun g χ x ≤ localRicciCutoffBound (Module.finrank ℝ E) / R ^ 2) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤
        localRicciCutoffBound (Module.finrank ℝ E) / R ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hclosed (t : ℝ) :
      riemannianClosedBallOf g' o t = riemannianClosedBallOf g o (t * R) := by
    have hh := riemannianClosedBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    change -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (scaleMetric a ha g).inner x v v ≤
      ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    have hh := hRic x hx' v
    convert hh using 1
    dsimp only [a]
    ring
  obtain ⟨χ, hχ, hχc, hχs, hχr, hχi, hχg, hχl⟩ :=
    exists_smooth_cutoff_of_local_ricci g' (hg.scaleMetric a ha) hn o hRic'
  rw [hclosed] at hχs
  rw [hclosed, one_mul] at hχi
  refine ⟨χ, hχ, hχc, hχs, hχr, hχi, ?_, ?_⟩
  · intro x
    have hh := hχg x
    change normGradSqFun (scaleMetric a ha g) χ x ≤ _ at hh
    rw [normGradSqFun_scaleMetric] at hh
    change ((R⁻¹) ^ 2)⁻¹ * normGradSqFun g χ x ≤ _ at hh
    rw [inv_pow, inv_inv] at hh
    exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa only [mul_comm] using hh)
  · intro x
    have hh := hχl x
    change |laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) χ x| ≤ _ at hh
    have hconn : LeviCivita (scaleMetric a ha g) = LeviCivita g :=
      lcConn_scaleMetric a ha g
    rw [hconn, laplacian_scaleMetric a ha (LeviCivita g) g
      ((gradientFun_contMDiffAt g hχ.contMDiffAt).mdifferentiableAt (by simp))] at hh
    change |((R⁻¹) ^ 2)⁻¹ * laplacian (LeviCivita g) g χ x| ≤ _ at hh
    rw [inv_pow, inv_inv, abs_mul, abs_of_nonneg (sq_nonneg R)] at hh
    exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa only [mul_comm] using hh)
end DifferentialGeometry
