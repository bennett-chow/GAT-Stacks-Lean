/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDensityRestriction
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormL1Density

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

/-- The explicit scalar Bochner density is integrable on compact subsets of
its original harmonic domain and represents the Laplacian in the original
ambient volume. No global smoothness or harmonic extension is required. -/
theorem laplacian_gradient_norm_density_of_contMDiffOn_harmonic
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
      ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
    (∀ K : Set M, IsCompact K → K ⊆ U →
      IntegrableOn ρ K (riemannianVolumeMeasure I M g)) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ U →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          ∫ x, ρ x * φ x ∂riemannianVolumeMeasure I M g := by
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
  have hd := laplacian_gradient_norm_eq_locallyIntegrable_density_of_harmonic gO hf hh hκ hr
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
  have hKO {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
      IsCompact ((Subtype.val : O → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  constructor
  · intro K hK hKU
    have hint := hd.1 _ (hKO hK hKU)
    have hint' : IntegrableOn (ρ ∘ (Subtype.val : O → M))
        ((Subtype.val : O → M) ⁻¹' K) μO :=
      hint.congr_fun (fun x _ => hdens x) (hKO hK hKU).measurableSet
    have hmap := hme.integrableOn_map_iff.mpr hint'
    rw [map_riemannianVolumeMeasure_restrictOpen g O] at hmap
    change Integrable _ ((μ.restrict U).restrict K) at hmap
    rw [Measure.restrict_restrict_of_subset hKU] at hmap
    exact hmap
  · intro φ hφc hφU
    let φO : C^∞⟮I, O; ℝ⟯ :=
      ⟨fun x => φ (x : M), φ.contMDiff.comp (contMDiff_subtype_val (I := I) (U := O))⟩
    have hφOc : HasCompactSupport (φO : O → ℝ) :=
      (hKO hφc hφU).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset_preimage (φ : M → ℝ) continuous_subtype_val)
    have htest := hd.2 φO hφOc
    have hΔ (x : O) : ΔG gO φO x = ΔG g φ (x : M) := by
      have h1 := laplacian_levi_eq gO φO.contMDiff x
      change laplacian (LeviCivita gO) gO (fun y : O => φ (y : M)) x = ΔG gO φO x at h1
      rw [← h1, laplacian_restrictOpen g O φ φ.contMDiff]
      exact laplacian_levi_eq g φ.contMDiff (x : M)
    dsimp only at htest
    simp_rw [hdens] at htest
    simp only [hgrad, hΔ] at htest
    have htransfer (v : M → ℝ) : (∫ x : O, v (x : M) ∂μO) = ∫ x in U, v x ∂μ := by
      rw [← hme.integral_map, map_riemannianVolumeMeasure_restrictOpen g O]
      rfl
    change (∫ x : O, q (x : M) * ΔG g φ (x : M) ∂μO) =
      ∫ x : O, ρ (x : M) * φ (x : M) ∂μO at htest
    rw [htransfer (fun x => q x * ΔG g φ x), htransfer (fun x => ρ x * φ x)] at htest
    have hoff (x : M) (hx : x ∉ U) : φ x = 0 ∧ ΔG g φ x = 0 := by
      have hn : x ∉ tsupport (φ : M → ℝ) := fun h => hx (hφU h)
      refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
      change ΔG g ⟨φ, φ.contMDiff⟩ x = 0
      rw [Δ_g_congr_of_eventuallyEq g φ.contMDiff contMDiff_const
        (notMem_tsupport_iff_eventuallyEq.mp hn)]
      exact Δ_g_const g 0 x
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [(hoff x hx).2, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [(hoff x hx).1, mul_zero])] at htest
    exact htest

end DifferentialGeometry
