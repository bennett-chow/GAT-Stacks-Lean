/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorMeasure
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-! Finite actual Laplacian representatives on compact original subdomains. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On a compact original subdomain, the actual harmonic differential-wedge
norm has a finite native Laplacian representative. The cutoff and the measure
are constructed; no cutoff derivative bound or excluded rank-loss set is used. -/
theorem exists_signed_measure_laplacian_exterior_on_compact
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧ σ.variation Uᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        tsupport (φ : M → ℝ) ⊆ K →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ := by
  obtain ⟨β, hβ, hβc, hβU, hβrange, hβone⟩ :=
    Topology.exists_contMDiff_cutoff_of_isCompact (I := I) hK hU hKU
  let η : C^∞⟮I, M; ℝ⟯ := ⟨β, hβ⟩
  obtain ⟨σ, hσfin, hσsupport, _, _, _, hσ⟩ :=
    exists_local_signed_measure_harmonic_exterior_variation_le
      g u hU hu hharm hL0 hκ hL hRic η hβc hβU (fun x => (hβrange x).1)
  refine ⟨σ, hσfin, ?_, ?_⟩
  · exact measure_mono_null (compl_subset_compl.mpr hβU) hσsupport
  · intro φ hφ hs
    have hp : η * φ = φ := by
      ext x
      change β x * φ x = φ x
      by_cases hx : x ∈ K
      · rw [show β x = 1 from hβone.self_of_nhdsSet hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), mul_zero]
    simpa only [hp] using (hσ φ hφ).symm
end DifferentialGeometry
