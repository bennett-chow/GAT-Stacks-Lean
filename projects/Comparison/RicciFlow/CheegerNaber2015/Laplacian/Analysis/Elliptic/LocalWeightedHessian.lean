/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.WeightedHessian
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalRestriction
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! Local-domain weighted Hessian proof via the canonical open submanifold. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Local smoothness suffices for the actual Hessian to commute with open restriction. -/
theorem hessFun_restrictOpen_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (x : U)
    (v w : TangentSpace I x) :
    hessFun (g.restrictOpen U) (fun y : U => u y) x v w =
      hessFun g u (x : M) (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) := by
  obtain ⟨F, hF, heq⟩ := exists_smooth_germ U.isOpen x.property hu
  have heqU : (fun y : U => F (y : M)) =ᶠ[𝓝 x] (fun y : U => u (y : M)) :=
    heq.comp_tendsto continuous_subtype_val.continuousAt.tendsto
  rw [← hessFun_congr (g.restrictOpen U) heqU,
    hessFun_restrictOpen_of_contMDiff g U F hF, hessFun_congr g heq]

/-- The canonical invariant Hessian norm survives restriction to the original
open domain. Smoothness outside that domain is unnecessary. -/
theorem normSq_hessTensorAt_restrictOpen_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (x : U) :
    normSq0S (g.restrictOpen U) x 2 (hessTensorAt (g.restrictOpen U) (fun y : U => u y) x) =
      normSq0S g (x : M) 2 (hessTensorAt g u (x : M)) := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis (g.restrictOpen U) x
  rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis (g.restrictOpen U) _ x B hB]
  have hB' : ∀ i j, g.inner (x : M) (B i) (B j) = if i = j then (1 : ℝ) else 0 := hB
  rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u (x : M) B hB']
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hessFun_restrictOpen_of_contMDiffOn g U hu, mfderiv_subtype_val_apply,
    mfderiv_subtype_val_apply]
  rfl

omit [I.Boundaryless] in
/-- Actual gradient energy is unchanged by the canonical open inclusion. -/
theorem normGradSqFun_restrictOpen_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (x : U) (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u (x : M)) :
    normGradSqFun (g.restrictOpen U) (fun y : U => u y) x = normGradSqFun g u (x : M) := by
  have hg := gradFun_restrictOpen g U u x hu
  rw [mfderiv_subtype_val_apply] at hg
  simp only [normGradSqFun_def, hg]
  rfl

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted Hessian integrability holds for a function smooth and harmonic
only on its original open domain, measured with the original ambient volume. -/
theorem integrableOn_weighted_hessian_of_contMDiffOn_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {U K : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))) K
        (riemannianVolumeMeasure I M g) := by
  let O : TopologicalSpace.Opens M := ⟨U, hU⟩
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I hU)
  let : MeasurableSpace O := borel O
  let : BorelSpace O := ⟨rfl⟩
  let f : O → ℝ := fun x => u x
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hu.contMDiffAt (hU.mem_nhds x.property))
  have hh (x : O) : laplacian (LeviCivita (g.restrictOpen O)) (g.restrictOpen O) f x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g O hU hu x x.property]
    exact hharm x x.property
  have hr : ricciBoundedBelowOn (g.restrictOpen O) univ (-κ) := by
    intro x _ v
    simp only [ricciTensor_restrictOpen, mfderiv_subtype_val_apply]
    exact hRic (x : M) x.property v
  have hKO : IsCompact ((Subtype.val : O → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  have hint := integrableOn_weighted_hessian_of_harmonic (g.restrictOpen O) hf hh hκ hr hKO
  have heq (x : O) :
      normSq0S (g.restrictOpen O) x 2 (hessTensorAt (g.restrictOpen O) f x) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun (g.restrictOpen O) f x)) =
      normSq0S g (x : M) 2 (hessTensorAt g u (x : M)) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u (x : M))) := by
    rw [normSq_hessTensorAt_restrictOpen_of_contMDiffOn g O hu,
      normGradSqFun_restrictOpen_of_mdifferentiableAt g O x
        ((hu.contMDiffAt (hU.mem_nhds x.property)).mdifferentiableAt (by simp))]
  have hint' : IntegrableOn
      ((fun x => normSq0S g x 2 (hessTensorAt g u x) /
        ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))) ∘
          (Subtype.val : O → M)) ((Subtype.val : O → M) ⁻¹' K)
            (riemannianVolumeMeasure I O (g.restrictOpen O)) := by
    exact hint.congr_fun (fun x _ => heq x) hKO.measurableSet
  have hme : MeasurableEmbedding (Subtype.val : O → M) :=
    O.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel O)
  have hmap := hme.integrableOn_map_iff.mpr hint'
  rw [map_riemannianVolumeMeasure_restrictOpen g O] at hmap
  change Integrable _ ((riemannianVolumeMeasure I M g).restrict U |>.restrict K) at hmap
  rw [Measure.restrict_restrict_of_subset hKU] at hmap
  exact hmap


/-- A supplied cutoff gives the weighted Hessian oscillation estimate on the
original open domain and with the original ambient Riemannian volume. -/
theorem integral_weighted_hessian_le_oscillation_of_contMDiffOn_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {U A K : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hA : MeasurableSet A) (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))
        ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, |Real.sqrt (normGradSqFun g u x) - c|
        ∂riemannianVolumeMeasure I M g) +
      κ * ∫ x in K, Real.sqrt (normGradSqFun g u x)
        ∂riemannianVolumeMeasure I M g := by
  let O : TopologicalSpace.Opens M := ⟨U, hU⟩
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I hU)
  let : MeasurableSpace O := borel O
  let : BorelSpace O := ⟨rfl⟩
  let f : O → ℝ := fun x => u x
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hu.contMDiffAt (hU.mem_nhds x.property))
  have hh (x : O) : laplacian (LeviCivita (g.restrictOpen O)) (g.restrictOpen O) f x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g O hU hu x x.property]
    exact hharm x x.property
  have hr : ricciBoundedBelowOn (g.restrictOpen O) univ (-κ) := by
    intro x _ v
    simp only [ricciTensor_restrictOpen, mfderiv_subtype_val_apply]
    exact hRic (x : M) x.property v
  have hKO : IsCompact ((Subtype.val : O → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  let ηO : C^∞⟮I, O; ℝ⟯ :=
    ⟨fun x => η (x : M), η.contMDiff.comp (contMDiff_subtype_val (I := I) (U := O))⟩
  have hηOK : tsupport (ηO : O → ℝ) ⊆ (Subtype.val : O → M) ⁻¹' K :=
    (tsupport_comp_subset_preimage (η : M → ℝ) continuous_subtype_val).trans
      (preimage_mono hηK)
  have hΔO (x : O) (hx : (x : M) ∈ K) : |ΔG (g.restrictOpen O) ηO x| ≤ D := by
    have h1 := laplacian_levi_eq (g.restrictOpen O) ηO.contMDiff x
    change laplacian (LeviCivita (g.restrictOpen O)) (g.restrictOpen O)
      (fun y : O => η (y : M)) x = ΔG (g.restrictOpen O) ηO x at h1
    rw [← h1, laplacian_restrictOpen g O η η.contMDiff]
    have h2 := laplacian_levi_eq g η.contMDiff (x : M)
    change laplacian (LeviCivita g) g (η : M → ℝ) (x : M) = ΔG g η (x : M) at h2
    rw [h2]
    exact hΔ (x : M) hx
  have hme : MeasurableEmbedding (Subtype.val : O → M) :=
    O.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel O)
  have hint := integral_weighted_hessian_le_oscillation_of_harmonic_cutoff
    (g.restrictOpen O) hf hh hκ hr ηO (hA.preimage hme.measurable) hKO hηOK
    (fun x => hη0 (x : M)) (fun x => hη1 (x : M))
    (fun x hx => hηA (x : M) hx) hΔO c
  have hgrad (x : O) : normGradSqFun (g.restrictOpen O) f x =
      normGradSqFun g u (x : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g O x
      ((hu.contMDiffAt (hU.mem_nhds x.property)).mdifferentiableAt (by simp))
  have hhess (x : O) : normSq0S (g.restrictOpen O) x 2
      (hessTensorAt (g.restrictOpen O) f x) = normSq0S g (x : M) 2
        (hessTensorAt g u (x : M)) :=
    normSq_hessTensorAt_restrictOpen_of_contMDiffOn g O hu x
  simp_rw [hgrad, hhess] at hint
  have htransfer (v : M → ℝ) {S : Set M} (hSU : S ⊆ U) :
      (∫ x in (Subtype.val : O → M) ⁻¹' S, v (x : M)
        ∂riemannianVolumeMeasure I O (g.restrictOpen O)) =
      ∫ x in S, v x ∂riemannianVolumeMeasure I M g := by
    rw [← hme.setIntegral_map v S, map_riemannianVolumeMeasure_restrictOpen g O]
    change (∫ x, v x ∂((riemannianVolumeMeasure I M g).restrict U).restrict S) = _
    rw [Measure.restrict_restrict_of_subset hSU]
  have hAU : A ⊆ U := by
    intro x hx
    apply hKU
    by_contra hn
    have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hηK h))
    linarith [hηA x hx]
  rw [htransfer (fun x => normSq0S g x 2 (hessTensorAt g u x) /
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normGradSqFun g u x))) hAU,
    htransfer (fun x => |Real.sqrt (normGradSqFun g u x) - c|) hKU,
    htransfer (fun x => Real.sqrt (normGradSqFun g u x)) hKU] at hint
  exact hint

end DifferentialGeometry
