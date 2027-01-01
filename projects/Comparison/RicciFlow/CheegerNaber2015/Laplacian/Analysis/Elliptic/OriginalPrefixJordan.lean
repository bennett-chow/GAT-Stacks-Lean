/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanOuterErrors
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.DegreeOneJordanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramSquareMean
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One tolerance controls every original first-l wedge of the same
harmonic family, with all maps and original domains retained. The scalar
singular part vanishes in the very same quantitative Jordan construction. -/
theorem exists_pos_uniform_original_prefix_jordan_variation_lt
    (n : ℕ) {L D V R W θ : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ n →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (-(R * δ)))
    (η : C^∞⟮I, M; ℝ⟯) {B K : Set M} (_ : IsCompact K) (_ : K ⊆ U) (_ : K ⊆ B)
    (_ : tsupport (η : M → ℝ) ⊆ K) (_ : ∀ x, 0 ≤ η x)
    (_ : ∀ x, η x ≤ 1) (_ : ∀ x ∈ K, |ΔG g η x| ≤ D),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, IntegrableOn (fun x =>
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2)
        B (riemannianVolumeMeasure I M g))
    (_ : ∀ a : Fin k, IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x))
      B (riemannianVolumeMeasure I M g))
    (_ : ∀ a b : Fin k, (∫ x in B,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real B)
    (_ : ∀ a : Fin k, (∫ x in B, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real B)
    (_ : (riemannianVolumeMeasure I M g).real B ≤
      W * (riemannianVolumeMeasure I M g).real K)
    {A : Set M} (_ : IsOpen A) (_ : EqOn (η : M → ℝ) (fun _ => 1) A)
    (_ : 0 < (riemannianVolumeMeasure I M g).real A)
    (_ : (riemannianVolumeMeasure I M g).real K ≤
      V * (riemannianVolumeMeasure I M g).real A),
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k),
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ (show Fin ℓ → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castLE hℓ a)) x)‖;
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≪ riemannianVolumeMeasure I U (g.restrictOpen U) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' A)).toReal /
        (riemannianVolumeMeasure I M g).real A < θ ∧
      (ℓ = 1 → P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  obtain ⟨δ, hδ, hδ1, hgood⟩ := exists_pos_uniform_jordan_variation_lt_of_outer_errors
    (I := I) n (V := V) hL0 hD hR hW hθ
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro k hk M _ _ _ _ _ g U u hu hharm hL hRic η B K hK hKU hKB hηK hη0 hη1 hΔ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hGi hHi hsquare hhess hvolB A hA hηone hApos hvol ℓ hℓ
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let f : Fin ℓ → M → ℝ := fun a => u (Fin.castLE hℓ a)
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hNac, hNs, hPs, hmass, ht⟩ :=
    hgood ℓ (hℓ.trans hk) M g U f (fun a => hu (Fin.castLE hℓ a))
      (fun a => hharm (Fin.castLE hℓ a))
      (fun x hx a => hL x hx (Fin.castLE hℓ a)) hRic
      η hK hKU hKB hηK hη0 hη1 hΔ
      (by
        intro a b
        simpa only [f, Fin.castLE_inj] using hGi (Fin.castLE hℓ a) (Fin.castLE hℓ b))
      (fun a => hHi (Fin.castLE hℓ a))
      (by
        intro a b
        simpa only [f, Fin.castLE_inj] using hsquare (Fin.castLE hℓ a) (Fin.castLE hℓ b))
      (fun a => hhess (Fin.castLE hℓ a)) hvolB hA hηone hApos hvol
  let : P.Regular := hPr
  let : N.Regular := hNr
  refine ⟨P, N, hPr, hNr, hPf, hNf, hPN, hNac, hNs, hPs, hmass, ?_, ht⟩
  intro h1
  subst ℓ
  exact (jordan_measures_degree_one_harmonic_exterior_absolutelyContinuous
    g U f (fun a => hu (Fin.castLE hℓ a)) (fun a => hharm (Fin.castLE hℓ a))
      (mul_nonneg hR hδ.le) hRic P N hPN ht).2.2.1
end DifferentialGeometry
