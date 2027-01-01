/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorJordan
import CheegerColdingNaber.Analysis.Elliptic.WeakCutoffJordanMass
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorRegularMeasure
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorVariationEnergy
import CheegerColdingNaber.Analysis.Elliptic.LocalLaplacianSingularSupport
import CheegerColdingNaber.Analysis.Elliptic.LaplacianMeasure

/-! Quantitative bounds for the actual entire-domain harmonic-wedge variation. -/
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual entire-domain harmonic-wedge Jordan pair satisfies a quantitative
upper-deficit estimate from a weak one-sided cutoff. Singular mass is retained. -/
theorem exists_locallyFinite_jordan_harmonic_exterior_weak_cutoff_estimate
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    (hharm : ∀ a x, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g univ (-κ))
    {χ : M → ℝ} {K A : Set M} (hK : IsCompact K) (hA : IsOpen A) (hAK : A ⊆ K)
    {D : ℝ} (hD : 0 ≤ D) {Λ : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (Λ : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    let b := fun x => (k : ℝ) * κ * q x +
      L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x);
    ∃ P N : Measure M, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (b x)) ∧
      N.singularPart (riemannianVolumeMeasure I M g) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I M g) (frontier {x | q x = 0})ᶜ = 0 ∧
      (P + N) A ≤ ENNReal.ofReal
        (D * (∫ x in K, L ^ k - q x ∂riemannianVolumeMeasure I M g) +
          2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) :=
    contMDiffOn_univ.mp (contMDiffOn_norm_exterior_mfderiv_sq g u isOpen_univ
      (fun a => (hu a).contMDiffOn))
  have hqc : Continuous q := by
    have hh := he.continuous.sqrt
    simpa only [Real.sqrt_sq (hq0 _)] using hh
  have hH (a : Fin k) : Continuous (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      (hu a).contMDiffOn (mem_univ x)
  have hb : Continuous b := (continuous_const.mul hqc).add
    (continuous_const.mul (continuous_finsetSum _ (fun a _ => hH a)))
  have hb0 (x : M) : 0 ≤ b x := add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hκ) (hq0 x))
    (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg k))
      (Finset.sum_nonneg (fun a _ => normSq0S_nonneg g x 2 _)))
  have hql (x : M) : q x ≤ L ^ k := by
    apply (norm_exterior_mfderiv_le_prod_sqrt_inner_gradFun g u x).trans
    calc
      _ ≤ ∏ _a : Fin k, L := Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
        (fun a _ => hL x a)
      _ = L ^ k := by simp
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, ht⟩ :=
    exists_locallyFinite_jordan_harmonic_exterior_on_univ g u hu hharm hL0 hκ hL hRic
  let : P.Regular := hPr
  let : N.Regular := hNr
  obtain ⟨ν, hνr, _, _, hν⟩ :=
    exists_regular_measure_harmonic_exterior_on_univ g u hu hharm hL0 hκ hL hRic
  let : ν.Regular := hνr
  have hmass := jordan_sqrt_variation_le_upper_deficit_of_weak_cutoff
    g he (fun x => sq_nonneg (q x)) hb hb0 hPN
    (fun φ hφ _ => by simpa only [Real.sqrt_sq (hq0 _)] using ht φ hφ)
    (fun φ hφ _ => by simpa only [Real.sqrt_sq (hq0 _)] using hν φ hφ)
    (c := (L ^ k) ^ 2) hA hAK hK hχ hχc hχK hχ0 hχ1 hχA hD
    (fun x _ => pow_le_pow_left₀ (hq0 x) (hql x) 2)
    (by
      intro ε hε _ x _
      have hh := laplacian_regularized_harmonic_exterior_ge g u hu isOpen_univ
        (fun a y _ => hharm a y) (mem_univ x) hL0 hκ hε (hL x) (hRic x (mem_univ x))
      simp_rw [norm_exterior_gradient_eq_norm_exterior_mfderiv g u] at hh
      change -(k : ℝ) * κ * q x -
        L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ≤ _ at hh
      dsimp only [b]
      linarith only [hh]) hupper
  simp only [Real.sqrt_sq (pow_nonneg hL0 _), Real.sqrt_sq (hq0 _)] at hmass
  exact ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩
end DifferentialGeometry
