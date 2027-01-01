/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ScalarTransformationSequence

/-! A uniform scalar transformation tolerance from the original sequential closure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One positive scalar splitting tolerance, chosen before the original
manifold and functions, gives a positive scalar normalization at every positive
half-ball radius above the actual native singular scale. -/
theorem exists_pos_scalar_componentSplitting_transformation_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ o : M, ricciBoundedBelowOn g (riemannianBallOf g o 3)
        (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      ∀ u : Fin 1 → M → ℝ, IsComponentSplittingOnBall g u o 2 δ →
      ∀ x ∈ riemannianBallOf g o 1,
      letI : MeasurableSpace M := borel M
      let w := fun (ℓ : Fin 2) (y : M) =>
        letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
        ‖exteriorPower.ιMulti ℝ ℓ.val
          (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
            mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖;
      ∀ σ : Fin 2 → SignedMeasure M,
      (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        tsupport (φ : M → ℝ) ⊆ riemannianBallOf g x (1 / 2) →
        (∫ y, w ℓ y * ΔG g φ y ∂riemannianVolumeMeasure I M g) =
          ∫ᵛ y, φ y ∂<•σ ℓ) →
      let s := variationSingularScale (riemannianBallOf g x)
        (fun ℓ => (σ ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
          (fun y => ENNReal.ofReal (w ℓ y))) δ (1 / 2);
      ∀ R : ℝ, 0 < R → R ≤ 1 / 2 → s ≤ R → ∃ A : ℝ, 0 < A ∧
        IsComponentSplittingOnBall g (fun (_ : Fin 1) y => A * u 0 y) x R ε := by
  classical
  by_contra hnot
  dsimp only at hnot
  push Not at hnot
  let d := fun i : ℕ => min ε (1 / ((i : ℝ) + 1))
  have hd (i : ℕ) : 0 < d i := by dsimp [d]; positivity
  have hdε (i : ℕ) : d i ≤ ε := min_le_left _ _
  have hd1 (i : ℕ) : d i ≤ 1 := by
    apply (min_le_right _ _).trans
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hdzero : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_right hε.le] using
      (tendsto_const_nhds (x := ε)).min tendsto_one_div_add_atTop_nhds_zero_nat
  choose M topo chart manifold t2 tangent_t2 compact connected g hg o hRic u hu
    x hx σ hσ R hR hRhalf hsR hfailure using fun i => hnot (d i) (hd i) (hdε i) (hd1 i)
  let : ∀ i, TopologicalSpace (M i) := topo
  let : ∀ i, ChartedSpace H (M i) := chart
  let : ∀ i, IsManifold I ∞ (M i) := manifold
  let : ∀ i, T2Space (M i) := t2
  let : ∀ i, T2Space (TangentBundle I (M i)) := tangent_t2
  let : ∀ i, SigmaCompactSpace (M i) := compact
  let : ∀ i, ConnectedSpace (M i) := connected
  have hh := eventually_scalarSplitting_above_native_singularScale
    M g hg o hn hRic u d hdzero hu x hx σ hσ ε hε
  obtain ⟨i, hi⟩ := hh.exists
  obtain ⟨A, hA, hAS⟩ := hi (R i) (hR i) (hRhalf i) (hsR i)
  exact hfailure i A hA hAS
end DifferentialGeometry
