/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalBallWeakJordan
import CheegerColdingNaber.Analysis.Elliptic.OriginalPrefixJordan
import CheegerColdingNaber.Geometry.Comparison.HigherOrderBallVolume
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import CheegerColdingNaber.Geometry.Metric.UniformGradientGramDetIntegral
import CheegerColdingNaber.Analysis.Elliptic.UniformJordanOuterErrors
import CheegerColdingNaber.Analysis.Elliptic.DegreeOneJordanAbsolute
import CheegerColdingNaber.Geometry.Metric.GradientGramSquareMean
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One dimension-only tolerance controls all first-prefix wedge variations
of the original harmonic family on the original balls, with no supplied cutoff. -/
theorem exists_pos_original_ball_prefix_jordan_variation_lt_of_gradient_bound
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ Module.finrank ℝ E →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
      isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
    ∀ (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 1 + δ)
    (_ : ricciBoundedBelowOn g U (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, IntegrableOn (fun x =>
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2)
        U (riemannianVolumeMeasure I M g))
    (_ : ∀ a : Fin k, IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x))
      U (riemannianVolumeMeasure I M g))
    (_ : ∀ a b : Fin k, (∫ x in U,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U)
    (_ : ∀ a : Fin k, 4 * (∫ x in U, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U),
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
      ((P + N) ((Subtype.val : U → M) ⁻¹' riemannianBallOf g o (3 / 2))).toReal /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ ∧
      (ℓ = 1 → P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  classical
  let n := Module.finrank ℝ E
  have hh (i : Fin (n + 1)) :=
    exists_pos_original_ball_jordan_variation_lt_of_gradient_bound (I := I) i.val hθ
  choose ds hds hds1 hgood using hh
  let δ := Finset.univ.inf' Finset.univ_nonempty ds
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun i _ => hds i)
  have hle (i : Fin (n + 1)) : δ ≤ ds i := Finset.inf'_le _ (Finset.mem_univ i)
  have hδ1 : δ ≤ 1 := (hle 0).trans (hds1 0)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro k hk M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hGi hHi hG hH ℓ hℓ
  let i : Fin (n + 1) := ⟨ℓ, Nat.lt_succ_of_le (hℓ.trans hk)⟩
  have hRi : ricciBoundedBelowOn g U
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-ds i)) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_le_neg (hle i)) (Nat.cast_nonneg _))
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  have hsq : δ ^ 2 * (riemannianVolumeMeasure I M g).real U ≤
      ds i ^ 2 * (riemannianVolumeMeasure I M g).real U :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hle i) 2) measureReal_nonneg
  let f : Fin ℓ → M → ℝ := fun a => u (Fin.castLE hℓ a)
  exact hgood i M g hg o f (fun a => hu (Fin.castLE hℓ a))
    (fun a => hharm (Fin.castLE hℓ a))
    (fun x hx a => (hL x hx (Fin.castLE hℓ a)).trans (by linarith [hle i])) hRi
    (by
      intro a b
      simpa only [f, Fin.castLE_inj] using hGi (Fin.castLE hℓ a) (Fin.castLE hℓ b))
    (fun a => hHi (Fin.castLE hℓ a))
    (by
      intro a b
      simpa only [f, Fin.castLE_inj] using
        (hG (Fin.castLE hℓ a) (Fin.castLE hℓ b)).trans hsq)
    (fun a => (hH (Fin.castLE hℓ a)).trans hsq)
end DifferentialGeometry
