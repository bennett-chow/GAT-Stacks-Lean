/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorWeakCutoff
import CheegerColdingNaber.Geometry.Comparison.WeakCutoffRestriction
import CheegerColdingNaber.Geometry.Metric.GradientExteriorRestriction

/-! Quantitative entire-domain variation on the original open harmonic domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal NNReal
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
/-- An ambient weak cutoff with smooth lower barriers bounds the full native
Jordan variation on the original open harmonic domain, in the original volume. -/
theorem exists_locallyFinite_jordan_harmonic_exterior_on_open_weak_cutoff_estimate
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ))
    {χ : M → ℝ} {K A : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hA : IsOpen A) (hAK : A ⊆ K) {D : ℝ} (hD : 0 ≤ D) {Λ : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (Λ : ENNReal) * riemannianEDistOf g x y)
    (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hsupp : ∀ x ∈ U, ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ -D ≤ laplacian (LeviCivita g) g ψ x) :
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
        (D * (∫ x in K, L ^ k - q x ∂riemannianVolumeMeasure I M g) +
          2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g) ∧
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
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hq (x : U) := norm_exterior_mfderiv_restrictOpen g U u hu x
  have hH (a : Fin k) (x : U) := normSq_hessTensorAt_restrictOpen_of_contMDiffOn g U (hu a) x
  obtain ⟨hKO, hχcO, hχKO, hχO⟩ := compact_lipschitz_cutoff_restrictOpen g U hK hKU hχK hχ
  have hme : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have htransfer (v : M → ℝ) :
      (∫ x in (Subtype.val : U → M) ⁻¹' K, v (x : M)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
      ∫ x in K, v x ∂riemannianVolumeMeasure I M g := by
    rw [← hme.setIntegral_map v K, map_riemannianVolumeMeasure_restrictOpen g U]
    change (∫ x, v x ∂((riemannianVolumeMeasure I M g).restrict U).restrict K) = _
    rw [Measure.restrict_restrict_of_subset hKU]
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    exists_locallyFinite_jordan_harmonic_exterior_weak_cutoff_estimate
      (g.restrictOpen U) f hf hh hL0 hκ hLf hr hKO
      (hA.preimage continuous_subtype_val) (preimage_mono hAK) hD hχO hχcO hχKO
      (fun x => hχ0 (x : M)) (fun x => hχ1 (x : M)) (fun x hx => hχA hx)
      (fun _ _ hψ hmax => laplacian_upper_test_restrictOpen_ge_of_lower_supports
        g U hsupp hψ hmax)
  dsimp only [f] at hN hPs hmass ht
  simp only [hq, hH] at hN hPs hmass ht
  have hmass' : (P + N) ((Subtype.val : U → M) ⁻¹' A) ≤ ENNReal.ofReal
      (D * (∫ x in (Subtype.val : U → M) ⁻¹' K, L ^ k - q (x : M)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U)) +
      2 * ∫ x in (Subtype.val : U → M) ⁻¹' K, b (x : M)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U)) := by
    exact hmass
  rw [htransfer (fun x => L ^ k - q x), htransfer b] at hmass'
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass', ht⟩
end DifferentialGeometry
