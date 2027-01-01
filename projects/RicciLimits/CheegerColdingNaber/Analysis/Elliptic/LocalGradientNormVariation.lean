/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.GradientNormDensityRestriction
import CheegerColdingNaber.Analysis.Elliptic.GradientNormVariation

/-! Original-domain scalar Bochner densities, with the original ambient volume. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar Laplacian absolute-density estimate holds on the
original open harmonic domain, with the original ambient volume and cutoff. -/
theorem integral_abs_gradient_norm_density_le_of_contMDiffOn_harmonic_cutoff
    (g : SmoothRiemannianMetric I M) {U A K : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hA : MeasurableSet A) (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
      ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
    (∫ x in A, |ρ x| ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, |q x - c| ∂riemannianVolumeMeasure I M g) +
        2 * κ * ∫ x in K, q x ∂riemannianVolumeMeasure I M g := by
  let O : TopologicalSpace.Opens M := ⟨U, hU⟩
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I hU)
  let : MeasurableSpace O := borel O
  let : BorelSpace O := ⟨rfl⟩
  let f : O → ℝ := fun x => u x
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
    ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
  let gO := g.restrictOpen O
  let μO := riemannianVolumeMeasure I O gO
  let μ := riemannianVolumeMeasure I M g
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hu.contMDiffAt (hU.mem_nhds x.property))
  have hh (x : O) : laplacian (LeviCivita gO) gO f x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g O hU hu x x.property]
    exact hharm x x.property
  have hr : ricciBoundedBelowOn gO univ (-κ) := by
    intro x _ v
    change ricciTensor (g.restrictOpen O) x v v ≥ _
    rw [ricciTensor_restrictOpen, mfderiv_subtype_val_apply]
    exact hRic (x : M) x.property v
  have hgrad (x : O) : normGradSqFun gO f x = normGradSqFun g u (x : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g O x
      ((hu.contMDiffAt (hU.mem_nhds x.property)).mdifferentiableAt (by simp))
  have hdens (x : O) :
      (normSq0S gO x 2 (hessTensorAt gO f x) +
        ricciTensor gO x (gradFun gO f x) (gradFun gO f x) -
        normGradSqFun gO (fun y => Real.sqrt (normGradSqFun gO f y)) x) /
          Real.sqrt (normGradSqFun gO f x) = ρ (x : M) :=
    gradient_norm_laplacian_density_restrictOpen g O hu x
  have hme : MeasurableEmbedding (Subtype.val : O → M) :=
    O.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel O)
  have hKO : IsCompact ((Subtype.val : O → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  let ηO : C^∞⟮I, O; ℝ⟯ :=
    ⟨fun x => η (x : M), η.contMDiff.comp (contMDiff_subtype_val (I := I) (U := O))⟩
  have hηOK : tsupport (ηO : O → ℝ) ⊆ (Subtype.val : O → M) ⁻¹' K :=
    (tsupport_comp_subset_preimage (η : M → ℝ) continuous_subtype_val).trans
      (preimage_mono hηK)
  have hΔO (x : O) (hx : (x : M) ∈ K) : |ΔG gO ηO x| ≤ D := by
    have h1 := laplacian_levi_eq gO ηO.contMDiff x
    change laplacian (LeviCivita gO) gO (fun y : O => η (y : M)) x = ΔG gO ηO x at h1
    rw [← h1, laplacian_restrictOpen g O η η.contMDiff]
    have h2 := laplacian_levi_eq g η.contMDiff (x : M)
    change laplacian (LeviCivita g) g (η : M → ℝ) (x : M) = ΔG g η (x : M) at h2
    rw [h2]
    exact hΔ (x : M) hx
  have hb := integral_abs_gradient_norm_laplacian_density_le_oscillation gO hf hh hκ hr
    ηO (hA.preimage hme.measurable) hKO hηOK (fun x => hη0 (x : M))
      (fun x => hη1 (x : M)) (fun x hx => hηA (x : M) hx) hΔO c
  dsimp only at hb
  simp_rw [hdens] at hb
  simp only [hgrad] at hb
  have htransfer (v : M → ℝ) {S : Set M} (hSU : S ⊆ U) :
      (∫ x in (Subtype.val : O → M) ⁻¹' S, v (x : M) ∂μO) = ∫ x in S, v x ∂μ := by
    rw [← hme.setIntegral_map v S, map_riemannianVolumeMeasure_restrictOpen g O]
    change (∫ x, v x ∂(μ.restrict U).restrict S) = _
    rw [Measure.restrict_restrict_of_subset hSU]
  have hAU : A ⊆ U := by
    intro x hx
    apply hKU
    by_contra hn
    have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hn (hηK ht))
    linarith [hηA x hx]
  change (∫ x in (Subtype.val : O → M) ⁻¹' A, |ρ (x : M)| ∂μO) ≤
    D * (∫ x in (Subtype.val : O → M) ⁻¹' K, |q (x : M) - c| ∂μO) +
      2 * κ * ∫ x in (Subtype.val : O → M) ⁻¹' K, q (x : M) ∂μO at hb
  rw [htransfer (fun x => |ρ x|) hAU, htransfer (fun x => |q x - c|) hKU,
    htransfer q hKU] at hb
  exact hb

end DifferentialGeometry
