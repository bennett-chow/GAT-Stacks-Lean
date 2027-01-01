/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CriticalTestBound
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SmoothMeasureExt
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.WeightedHessian

/-! Dominated convergence for shrinking critical-energy tests on the original manifold. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Analysis
  Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted integrability of the actual energy derivatives makes the
square-root pairing with shrinking smooth critical-energy tests tend to zero. -/
theorem tendsto_integral_sqrt_mul_laplacian_energy_cutoff_zero
    (g : SmoothRiemannianMetric I M) {e φ : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hL : IntegrableOn (fun x => |laplacian (LeviCivita g) g e x| / Real.sqrt (e x))
      (tsupport φ) (riemannianVolumeMeasure I M g))
    (hE : IntegrableOn (fun x => normGradSqFun g e x / Real.sqrt (e x) ^ 3)
      (tsupport φ) (riemannianVolumeMeasure I M g))
    {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i) (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, Real.sqrt (e x) * laplacian (LeviCivita g) g
      (fun y => φ y * CutoffProfile.value (e y / ε i)) x
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := tsupport φ
  let q := fun x => Real.sqrt (e x)
  let D := CutoffProfile.derivBound
  let W1 := fun x => |laplacian (LeviCivita g) g e x| / q x
  let W2 := fun x => normGradSqFun g e x / q x ^ 3
  let B0 := fun x => q x * |laplacian (LeviCivita g) g φ x| +
    2 * D * |φ x| * W1 x + 4 * D * |φ x| * W2 x +
    2 * D * (q x * normGradSqFun g φ x + W2 x)
  let B := K.indicator B0
  let F (i : ℕ) := fun y => φ y * CutoffProfile.value (e y / ε i)
  have hF (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F i) :=
    hφ.mul (CutoffProfile.contDiff.contMDiff.comp (he.div_const (ε i)))
  have hFEq (i : ℕ) (x : M) :
      laplacian (LeviCivita g) g (F i) x = ΔG g ⟨F i, hF i⟩ x :=
    laplacian_levi_eq g (hF i) x
  have hq : Continuous q := he.continuous.sqrt
  have hΔφ : Continuous (fun x => laplacian (LeviCivita g) g φ x) := by
    simpa only [laplacian_levi_eq g hφ] using (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous
  have hBi : Integrable B μ := by
    have h1 : IntegrableOn (fun x => q x * |laplacian (LeviCivita g) g φ x|) K μ :=
      (hq.mul hΔφ.abs).continuousOn.integrableOn_compact hφc
    have h2 := IntegrableOn.continuousOn_mul hφ.continuous.abs.continuousOn hL hφc
    have h3 := IntegrableOn.continuousOn_mul hφ.continuous.abs.continuousOn hE hφc
    have h4 : IntegrableOn (fun x => q x * normGradSqFun g φ x) K μ :=
      (hq.mul (normGradSqFun_contMDiff g hφ).continuous).continuousOn.integrableOn_compact hφc
    have hh := ((h1.add (h2.const_mul (2 * D))).add (h3.const_mul (4 * D))).add
      ((h4.add hE).const_mul (2 * D))
    apply IntegrableOn.integrable_indicator ?_ (isClosed_tsupport φ).measurableSet
    convert hh using 1
    funext x
    simp only [B0, W1, W2, Pi.add_apply, mul_assoc, q]
  have hFzero (i : ℕ) (x : M) (hx : x ∉ K) : ΔG g ⟨F i, hF i⟩ x = 0 := by
    have heq : (F i : M → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      change φ z * CutoffProfile.value (e z / ε i) = 0
      simp only [hz, Pi.zero_apply, zero_mul]
    rw [← laplacian_levi_eq g (hF i) x,
      laplacian_congr_of_eventuallyEq (LeviCivita g) g (hF i).contMDiffAt
        contMDiffAt_const heq, laplacian_const]
  have hpoint (x : M) : Tendsto (fun i => q x * ΔG g ⟨F i, hF i⟩ x) atTop (𝓝 0) := by
    by_cases hz : e x = 0
    · simp only [q, hz, Real.sqrt_zero, zero_mul]
      exact tendsto_const_nhds
    have hp : 0 < e x := lt_of_le_of_ne (he0 x) (Ne.symm hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [hεzero.eventually (gt_mem_nhds (half_pos hp))] with i hi
    have hex : 2 * ε i < e x := by linarith
    have heq : (F i : M → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const he.continuous).mem_nhds hex] with y hy
      change φ y * CutoffProfile.value (e y / ε i) = 0
      rw [CutoffProfile.zero_of_two_le ((le_div_iff₀ (hε i)).mpr hy.le), mul_zero]
    have hzF : ΔG g ⟨F i, hF i⟩ x = 0 := by
      rw [← laplacian_levi_eq g (hF i) x,
        laplacian_congr_of_eventuallyEq (LeviCivita g) g (hF i).contMDiffAt
          contMDiffAt_const heq, laplacian_const]
    simp only [hzF, mul_zero]
  have hlim : Tendsto (fun i => ∫ x, q x * ΔG g ⟨F i, hF i⟩ x ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun i =>
        (hq.mul (Δ_g_contMDiff g ⟨F i, hF i⟩).continuous).aestronglyMeasurable
    · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
        by_cases hx : x ∈ K
        · rw [show B x = B0 x from indicator_of_mem hx _]
          rw [Real.norm_eq_abs]
          rw [← hFEq]
          exact abs_sqrt_mul_laplacian_energy_cutoff_le g he he0 hφ (hε i) x
        · rw [hFzero i x hx, mul_zero, norm_zero,
            show B x = 0 from indicator_of_notMem hx _]
    · exact hBi
    · exact Eventually.of_forall hpoint
  simpa only [integral_zero, ← hFEq, q, μ, F] using hlim

end DifferentialGeometry
