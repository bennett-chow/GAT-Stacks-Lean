/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorVariationOscillation
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalizedLaplacianVariation

/-! Quantitative variation bounds for actual harmonic differential wedges. -/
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual local harmonic wedge has a native signed Laplacian measure with
variation controlled by original oscillation or Gram/Hessian errors. Rank loss
is retained, and the negative and singular parts are controlled canonically. -/
theorem exists_local_signed_measure_harmonic_exterior_variation_le_oscillation
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ σ : SignedMeasure M, IsFiniteMeasure σ.variation ∧
      σ.variation (tsupport (η : M → ℝ))ᶜ = 0 ∧
      σ.toJordanDecomposition.negPart ≤ (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (b x * η x)) ∧
      (∀ A : Set M, 0 ≤ σ.singularPart (riemannianVolumeMeasure I M g) A) ∧
      σ.variation univ ≤ ENNReal.ofReal
        (D * (∫ x in K, |q x - c| ∂riemannianVolumeMeasure I M g) +
          2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ᵛ x, φ x ∂<•σ) =
          ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  classical
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  choose F hF hFu using fun a => exists_contMDiff_eq_near_closed_of_contMDiffOn
    hK.isClosed hU hKU (hu a)
  let V := U ∩ ⋂ a, interior {x | F a x = u a x}
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite (fun _ => isOpen_interior))
  have hKV : K ⊆ V := fun x hx =>
    ⟨hKU hx, mem_iInter.mpr (fun a => mem_interior_iff_mem_nhds.mpr (hFu a x hx))⟩
  have hnear (a : Fin k) {x : M} (hx : x ∈ V) : F a =ᶠ[𝓝 x] u a :=
    mem_interior_iff_mem_nhds.mp (mem_iInter.mp hx.2 a)
  have hgrad (a : Fin k) {x : M} (hx : x ∈ V) :
      gradFun g (F a) x = gradFun g (u a) x := by
    rw [gradFun_def, gradFun_def, (hnear a hx).mfderiv_eq]
    rfl
  have hhess (a : Fin k) {x : M} (hx : x ∈ V) :
      hessTensorAt g (F a) x = hessTensorAt g (u a) x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hnear a hx)]
  have hFharm (a : Fin k) (x : M) (hx : x ∈ V) :
      laplacian (LeviCivita g) g (F a) x = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g (hF a).contMDiffAt
      ((hu a).contMDiffAt (hU.mem_nhds hx.1)) (hnear a hx)]
    exact hharm a x hx.1
  have hFL (x : M) (hx : x ∈ V) (a : Fin k) :
      Real.sqrt (g.inner x (gradFun g (F a) x) (gradFun g (F a) x)) ≤ L := by
    rw [hgrad a hx]
    exact hL x hx.1 a
  let qF : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (F a) x)‖
  let bF := fun x => (k : ℝ) * κ * qF x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (F a) x)
  have hqeq {x : M} (hx : x ∈ V) : qF x = q x := by
    dsimp only [qF, q]
    congr 1
    congr 1
    funext a
    exact (hnear a hx).mfderiv_eq
  have hbeq {x : M} (hx : x ∈ V) : bF x = b x := by
    simp only [bF, b, hqeq hx, hhess _ hx]
  obtain ⟨σ, hσf, hσs, hσneg, hσsing, hσmass, hσid⟩ :=
    exists_signed_measure_harmonic_exterior_variation_le_oscillation
    g F hF hV hFharm hL0 hκ hFL (fun x hx v => hRic x hx.1 v) η hK hηK (hηK.trans hKV) hη0 hη1 hΔ c
  have hl (ψ : C^∞⟮I, M; ℝ⟯) (hψ : tsupport (ψ : M → ℝ) ⊆ tsupport (η : M → ℝ)) :
      (fun x => qF x * ΔG g ψ x) = (fun x => q x * ΔG g ψ x) := by
    funext x
    by_cases hx : x ∈ tsupport (η : M → ℝ)
    · rw [hqeq (hKV (hηK hx))]
    · have hz : ΔG g ψ x = 0 := by
        change ΔG g ⟨ψ, ψ.contMDiff⟩ x = 0
        rw [← laplacian_levi_eq g ψ.contMDiff x,
          laplacian_congr_of_eventuallyEq (LeviCivita g) g ψ.contMDiff.contMDiffAt
            contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hψ h))),
          laplacian_const]
      simp only [hz, mul_zero]
  have hr : (fun x => bF x * η x) = (fun x => b x * η x) := by
    funext x
    by_cases hx : x ∈ tsupport (η : M → ℝ)
    · rw [hbeq (hKV (hηK hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [mul_zero]
  change σ.toJordanDecomposition.negPart ≤ (riemannianVolumeMeasure I M g).withDensity
    (fun x => ENNReal.ofReal (bF x * η x)) at hσneg
  have hden := congrArg (fun f : M → ℝ => (riemannianVolumeMeasure I M g).withDensity
    (fun x => ENNReal.ofReal (f x))) hr
  rw [hden] at hσneg
  change σ.variation univ ≤ ENNReal.ofReal
    (D * (∫ x in K, |qF x - c| ∂riemannianVolumeMeasure I M g) +
      2 * ∫ x in K, bF x ∂riemannianVolumeMeasure I M g) at hσmass
  have hosc : (∫ x in K, |qF x - c| ∂riemannianVolumeMeasure I M g) =
      ∫ x in K, |q x - c| ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change |qF x - c| = |q x - c|
    rw [hqeq (hKV hx)]
  have hbint : (∫ x in K, bF x ∂riemannianVolumeMeasure I M g) =
      ∫ x in K, b x ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    exact hbeq (hKV hx)
  rw [hosc, hbint] at hσmass
  refine ⟨σ, hσf, hσs, hσneg, hσsing, hσmass, ?_⟩
  intro φ hφ
  have hh := hσid φ hφ
  change (∫ᵛ x, φ x ∂<•σ) = ∫ x, qF x * ΔG g (η * φ) x
    ∂riemannianVolumeMeasure I M g at hh
  rwa [hl (η * φ) tsupport_mul_subset_left] at hh
end DifferentialGeometry
