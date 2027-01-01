/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorJordanVariation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRestriction

/-! Quantitative entire-domain variation on the original open harmonic domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original local harmonic wedge has an entire-domain Jordan pair whose
variation on an inner open set satisfies the explicit original Gram/Hessian bound.
The original ambient cutoff, compact support and volume normalization are retained. -/
theorem exists_locallyFinite_jordan_harmonic_exterior_on_open_variation_le
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) {D ε τ : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D)
    (hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|
        ∂riemannianVolumeMeasure I M g) ≤ ε * (riemannianVolumeMeasure I M g).real K)
    (hhess : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ τ * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (hA : IsOpen A) (hηone : EqOn (η : M → ℝ) (fun _ => 1) A) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I U (g.restrictOpen U)).withDensity
        (fun x : U => ENNReal.ofReal (b (x : M))) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      (P + N) ((Subtype.val : U → M) ⁻¹' A) ≤ ENNReal.ofReal
        ((D * ε + 2 * (k : ℝ) * κ * (1 + ε) +
          2 * L ^ (k - 2) * (k : ℝ) * τ) * (riemannianVolumeMeasure I M g).real K) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  let f : Fin k → U → ℝ := fun a x => u a (x : M)
  have hf (a : Fin k) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f a) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr ((hu a).contMDiffAt (U.isOpen.mem_nhds x.property))
  have hh (a : Fin k) (x : U) :
      laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) (f a) x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g U U.isOpen (hu a) x x.property]
    exact hharm a x x.property
  have hr : ricciBoundedBelowOn (g.restrictOpen U) univ (-κ) := by
    intro x _ v
    simp only [ricciTensor_restrictOpen, mfderiv_subtype_val_apply]
    exact hRic (x : M) x.property v
  have hgrad (a : Fin k) (x : U) :
      normGradSqFun (g.restrictOpen U) (f a) x = normGradSqFun g (u a) (x : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g U x
      (((hu a).contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
  have hLf (x : U) (a : Fin k) : Real.sqrt ((g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (f a) x) (gradFun (g.restrictOpen U) (f a) x)) ≤ L := by
    change Real.sqrt (normGradSqFun (g.restrictOpen U) (f a) x) ≤ L
    rw [hgrad]
    exact hL (x : M) x.property a
  have hq (x : U) := norm_exterior_mfderiv_restrictOpen g U u hu x
  have hH (a : Fin k) (x : U) := normSq_hessTensorAt_restrictOpen_of_contMDiffOn g U (hu a) x
  have hKO : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  let ηO : C^∞⟮I, U; ℝ⟯ :=
    ⟨fun x => η (x : M), η.contMDiff.comp (contMDiff_subtype_val (I := I) (U := U))⟩
  have hηOK : tsupport (ηO : U → ℝ) ⊆ (Subtype.val : U → M) ⁻¹' K :=
    (tsupport_comp_subset_preimage (η : M → ℝ) continuous_subtype_val).trans
      (preimage_mono hηK)
  have hΔO (x : U) (hx : (x : M) ∈ K) : |ΔG (g.restrictOpen U) ηO x| ≤ D := by
    have h1 := laplacian_levi_eq (g.restrictOpen U) ηO.contMDiff x
    change laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U)
      (fun y : U => η (y : M)) x = ΔG (g.restrictOpen U) ηO x at h1
    rw [← h1, laplacian_restrictOpen g U η η.contMDiff]
    have h2 := laplacian_levi_eq g η.contMDiff (x : M)
    change laplacian (LeviCivita g) g (η : M → ℝ) (x : M) = ΔG g η (x : M) at h2
    rw [h2]
    exact hΔ (x : M) hx
  have hme : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have htransfer (v : M → ℝ) :
      (∫ x in (Subtype.val : U → M) ⁻¹' K, v (x : M)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
      ∫ x in K, v x ∂riemannianVolumeMeasure I M g := by
    rw [← hme.setIntegral_map v K, map_riemannianVolumeMeasure_restrictOpen g U]
    change (∫ x, v x ∂((riemannianVolumeMeasure I M g).restrict U).restrict K) = _
    rw [Measure.restrict_restrict_of_subset hKU]
  have hVol : (riemannianVolumeMeasure I U (g.restrictOpen U)).real
      ((Subtype.val : U → M) ⁻¹' K) = (riemannianVolumeMeasure I M g).real K := by
    rw [Measure.real, Measure.real, ← hme.map_apply,
      map_riemannianVolumeMeasure_restrictOpen g U, Measure.restrict_apply hK.measurableSet,
      inter_eq_left.mpr hKU]
  have hgg (a b : Fin k) (x : U) :
      (g.restrictOpen U).inner x (gradFun (g.restrictOpen U) (f a) x)
        (gradFun (g.restrictOpen U) (f b) x) =
      g.inner (x : M) (gradFun g (u a) (x : M)) (gradFun g (u b) (x : M)) := by
    have hg (c : Fin k) := gradFun_restrictOpen g U (u c) x
      (((hu c).contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
    simp only [mfderiv_subtype_val_apply] at hg
    change g.inner (x : M) _ _ = _
    rw [hg a, hg b]
  have hgramO : (∫ x in (Subtype.val : U → M) ⁻¹' K,
      |Matrix.det (Matrix.of fun a b : Fin k => (g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) (f a) x) (gradFun (g.restrictOpen U) (f b) x)) - 1|
        ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤
      ε * (riemannianVolumeMeasure I U (g.restrictOpen U)).real
        ((Subtype.val : U → M) ⁻¹' K) := by
    simp_rw [hgg]
    rw [htransfer (fun x => |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1|), hVol]
    exact hgram
  have hhessO : (∫ x in (Subtype.val : U → M) ⁻¹' K,
      ∑ a, normSq0S (g.restrictOpen U) x 2 (hessTensorAt (g.restrictOpen U) (f a) x)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤
      τ * (riemannianVolumeMeasure I U (g.restrictOpen U)).real
        ((Subtype.val : U → M) ⁻¹' K) := by
    dsimp only [f]
    simp_rw [hH]
    rw [htransfer (fun x => ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)), hVol]
    exact hhess
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    exists_locallyFinite_jordan_harmonic_exterior_variation_le
      (g.restrictOpen U) f hf hh hL0 hκ hLf hr ηO hKO hηOK
      (fun x => hη0 (x : M)) (fun x => hη1 (x : M)) hΔO hgramO hhessO
      (hA.preimage continuous_subtype_val) (fun x hx => hηone hx)
  dsimp only [f] at hN hPs ht
  simp only [hq, hH] at hN hPs ht
  rw [hVol] at hmass
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩
end DifferentialGeometry
