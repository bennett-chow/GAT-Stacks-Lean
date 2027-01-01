/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalMeasureExt
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianMeasure

/-! Identification of the correction measure from tests on the original open domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an open set where the original function agrees with a genuine smooth
function, its nonnegative correction measure equals the actual classical
Laplacian density. Positivity of that density is derived from the measure identity. -/
theorem measure_restrict_eq_density_of_local_smooth_laplacian
    (g : SmoothRiemannianMetric I M) {u b F : M → ℝ} (hb : Continuous b)
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {U : Set M} (hU : IsOpen U)
    (hFu : EqOn F u U) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    ν.restrict U = ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (ΔG g ⟨F, hF⟩ x + b x))).restrict U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let d := fun x => ΔG g ⟨F, hF⟩ x + b x
  have hd : Continuous d := (Δ_g_contMDiff g ⟨F, hF⟩).continuous.add hb
  let : IsLocallyFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (d x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hd
  have hp (φ : C^∞⟮I, M; ℝ⟯) (hs : tsupport (φ : M → ℝ) ⊆ U) :
      (fun x => u x * ΔG g φ x) = (fun x => F x * ΔG g φ x) := by
    funext x
    by_cases hx : x ∈ tsupport (φ : M → ℝ)
    · rw [hFu (hs hx)]
    · have hz : ΔG g φ x = 0 := by
        change ΔG g ⟨φ, φ.contMDiff⟩ x = 0
        rw [← laplacian_levi_eq g φ.contMDiff x,
          laplacian_congr_of_eventuallyEq (LeviCivita g) g φ.contMDiff.contMDiffAt
            contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hx), laplacian_const]
      simp only [hz, mul_zero]
  have hw : IsLaplacianLEDistributionalOn g (fun x => -F x) b U := by
    refine ⟨hU, hF.continuous.neg.continuousOn.locallyIntegrableOn hU.measurableSet,
      hb.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro φ hφ hs hφ0
    have hh := hν φ hφ hs
    rw [hp φ hs] at hh
    have hn : 0 ≤ ∫ x, φ x ∂ν := integral_nonneg hφ0
    simp only [neg_mul, integral_neg]
    linarith
  have hd0 (x : M) (hx : x ∈ U) : 0 ≤ d x := by
    have hh := hw.laplacian_le hF.neg hb.continuousOn x hx
    rw [Δ_g_neg (g := g) hF] at hh
    dsimp only [d]
    linarith
  apply restrict_eq_of_integral_eq_smooth_supported (I := I) hU
  intro φ hφ hs
  have hJ : Integrable (fun x => F x * ΔG g φ x) μ :=
    (hF.continuous.mul (Δ_g_contMDiff g φ).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφ)).mul_left
  have hT : Integrable (fun x => φ x * ΔG g ⟨F, hF⟩ x) μ :=
    (φ.contMDiff.continuous.mul
      (Δ_g_contMDiff g ⟨F, hF⟩).continuous).integrable_of_hasCompactSupport hφ.mul_right
  have hB : Integrable (fun x => b x * φ x) μ :=
    (hb.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφ.mul_left
  have hgreen := green_second_identity_of_hasCompactSupport g hF φ.contMDiff (Or.inr hφ)
  change (∫ x, F x * ΔG g φ x - φ x * ΔG g ⟨F, hF⟩ x ∂μ) = 0 at hgreen
  rw [integral_sub hJ hT, sub_eq_zero] at hgreen
  have hh := hν φ hφ hs
  rw [hp φ hs, hgreen] at hh
  have hm : Measurable (fun x => ENNReal.ofReal (d x)) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have hden : (∫ x, φ x ∂μ.withDensity (fun x => ENNReal.ofReal (d x))) =
      ∫ x, d x * φ x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (d x)).toReal • φ x = d x * φ x
      by_cases hx : x ∈ U
      · rw [ENNReal.toReal_ofReal (hd0 x hx), smul_eq_mul]
      · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
        simp only [hz, smul_zero, mul_zero]
  rw [hden]
  have heq : (fun x => d x * φ x) =
      (fun x => φ x * ΔG g ⟨F, hF⟩ x + b x * φ x) := by
    funext x
    dsimp only [d]
    ring
  rw [heq, integral_add hT hB]
  exact hh.symm

end DifferentialGeometry
