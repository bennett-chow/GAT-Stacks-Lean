/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocallyFiniteLaplacianJordan
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalLaplacianSingularSupport
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianMeasure

/-! Native locally finite Jordan measures for original harmonic differential wedges. -/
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
/-- The actual harmonic differential wedge has canonical mutually singular
positive and negative locally finite measures on the whole manifold. The negative
part is bounded by the Ricci/Hessian forcing and the singular part is positive,
with support confined to the boundary of the original zero set. -/
theorem exists_locallyFinite_jordan_harmonic_exterior_on_univ
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    (hharm : ∀ a x, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g univ (-κ)) :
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
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) :=
    contMDiffOn_univ.mp (contMDiffOn_norm_exterior_mfderiv_sq g u isOpen_univ
      (fun a => (hu a).contMDiffOn))
  have hqsqrt : (fun x => Real.sqrt (q x ^ 2)) = q :=
    funext fun x => Real.sqrt_sq (hq0 x)
  have hqc : Continuous q := by rw [← hqsqrt]; exact he.continuous.sqrt
  have hH (a : Fin k) : Continuous (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      (hu a).contMDiffOn (mem_univ x)
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hb : Continuous b := (continuous_const.mul hqc).add
    (continuous_const.mul (continuous_finsetSum _ (fun a _ => hH a)))
  have hweak := neg_harmonic_exterior_norm_isLaplacianLEDistributionalOn
    g u hu isOpen_univ (fun a x _ => hharm a x) hL0 hκ (fun x _ a => hL x a) hRic
  obtain ⟨ν, hνr, _, hν⟩ := exists_regular_measure_of_laplacian_lower_bound g hqc hb hweak
  let : ν.Regular := hνr
  have hqpos : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q (univ ∩ {x | q x = 0}ᶜ) := by
    intro x hx
    have hh := (Real.contDiffAt_sqrt (pow_ne_zero 2 (show q x ≠ 0 from hx.2))).contMDiffAt.comp
      x he.contMDiffAt
    change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (q y ^ 2)) x at hh
    rw [hqsqrt] at hh
    exact hh.contMDiffWithinAt
  have hb0 (x : M) : 0 ≤ b x := add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hκ) (hq0 x))
    (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg k))
      (Finset.sum_nonneg (fun a _ => normSq0S_nonneg g x 2 _)))
  exact exists_locallyFinite_jordan_measures_of_laplacian_correction
    g hb hb0 (by simpa only [univ_inter] using hqpos) hν
end DifferentialGeometry
