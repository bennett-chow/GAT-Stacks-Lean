/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalizedLaplacianMeasure
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Total mass of an actual compactly localized Laplacian correction measure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
  Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The mass of a localized correction measure is obtained by testing with one
near the original cutoff; its support is derived from the distribution identity. -/
theorem measure_univ_toReal_of_local_laplacian_identity
    (g : SmoothRiemannianMetric I M) (η : C^∞⟮I, M; ℝ⟯)
    (hηc : HasCompactSupport (η : M → ℝ)) {u b : M → ℝ}
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, u x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * (η * φ) x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    (ν univ).toReal =
      (∫ x, u x * ΔG g η x ∂riemannianVolumeMeasure I M g) +
        ∫ x, b x * η x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨χ, hχ, hχc, hχone⟩ := Analysis.exists_bump_nhds (I := I) hηc
  let χs : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ⟩
  have hprod : η * χs = η := by
    ext x
    change η x * χ x = η x
    by_cases hx : x ∈ tsupport (η : M → ℝ)
    · rw [hχone.self_of_nhdsSet hx, Pi.one_apply, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hνzero := measure_compl_tsupport_eq_zero_of_local_laplacian_identity g η hν
  have hae : χ =ᵐ[ν] (fun _ => (1 : ℝ)) := by
    apply ae_iff.mpr
    apply measure_mono_null ?_ hνzero
    intro x hx hK
    exact hx (hχone.self_of_nhdsSet hK)
  have hm : (∫ x, χs x ∂ν) = (ν univ).toReal := by
    change (∫ x, χ x ∂ν) = _
    rw [integral_congr_ae hae]
    simp [Measure.real]
  have hh := hν χs hχc
  rw [hprod, hm] at hh
  exact hh.symm
end DifferentialGeometry
