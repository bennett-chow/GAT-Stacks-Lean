/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.SmallParallelismLieCoframe
import RicciFlow.Geometry.Hodge.FrameIterationThreshold

/-! # A uniform small-torsion threshold for a quantitative equivariant Lie coframe

The output predicate retains the actual weak coframe, the same bracket, its
norm bound, two-sided comparison with the original metric, and every original
constant orthogonal frame symmetry. The positive threshold is chosen before
the manifold or parallelism, using only the dimension and scalar constants.
-/

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame Integral.Measure Geometry.Operator
namespace SmoothOrthonormalParallelism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

/-- One actual weak Lie coframe with quantitative bounds and the exact action
of every original constant frame symmetry. -/
def HasQuantitativeEquivariantLieCoframe
    (P₀ : SmoothOrthonormalParallelism I M ι) (μ : Measure E) (ε Q : ℝ) : Prop :=
    ∃ B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      (∀ u v, B u v = -B v u) ∧
      (∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0) ∧
      ‖B‖ ≤ ε ∧
    ∃ omegaL : ∀ x : M, TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ ι,
      (∀ p : M,
        let omega := oneFormInExtChart (fun x => (omegaL x).toContinuousLinearMap) p
        ContinuousOn omega (extChartAt I p).target ∧
        ∀ u v, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ (extChartAt I p).target →
          (∫ y, (fderiv ℝ f y u) • omega y v - (fderiv ℝ f y v) • omega y u ∂μ) =
            ∫ y, f y • B (omega y u) (omega y v) ∂μ) ∧
      (∀ x v, P₀.metric.inner x v v ≤ Q * ‖omegaL x v‖ ^ 2 ∧
        ‖omegaL x v‖ ^ 2 ≤ Q * P₀.metric.inner x v v) ∧
      ∀ (Φ : M ≃ₘ⟮I, I⟯ M) (A : ι → ι → ℝ),
        (∀ x v w, P₀.metric.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
          P₀.metric.inner x v w) →
        (∀ i x, mfderiv I I Φ x (P₀.frame i x) = ∑ j, A i j • P₀.frame j (Φ x)) →
        ∃ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
          L.toContinuousLinearEquiv.toContinuousLinearMap =
            (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap ∧
          (∀ u v, L (B u v) = B (L u) (L v)) ∧
          ∀ x, (omegaL (Φ x)).toContinuousLinearMap.comp (mfderiv I I Φ x) =
            L.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (omegaL x).toContinuousLinearMap

end SmoothOrthonormalParallelism

universe v w
/-- A dimension-only scalar-constant threshold produces any requested bracket
bound, with fixed metric factor exp(1). There is no future-iterate input. -/
theorem exists_pos_equivariant_lie_coframe_threshold
    (n : ℕ) (hn : n ≠ 0) {C₀ S₀ κ a : ℝ}
    (hC₀ : 0 ≤ C₀) (hS₀ : 0 ≤ S₀) (hκ : 1 < κ) (ha : 0 < a) :
    ∃ δ > 0,
      ∀ (H : Type v) [TopologicalSpace H]
        (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M]
        (P₀ : SmoothOrthonormalParallelism I M (Fin n)) (_ : M),
        (∀ f : C^∞⟮I, M; ℝ⟯,
          let ν := riemannianVolumeMeasure I M P₀.metric
          (∫ x, ‖f x - ⨍ y, f y ∂ν‖ ^ 2 ∂ν) ≤
            C₀ * ∫ x, normGradSqFun P₀.metric f x ∂ν) →
        (∀ f : C^∞⟮I, M; ℝ⟯,
          let ν := riemannianVolumeMeasure I M P₀.metric
          let ν₁ := (ν Set.univ)⁻¹ • ν
          (∫ x, ‖f x‖ ^ (2 * κ) ∂ν₁) ^ κ⁻¹ ≤
            S₀ * ((∫ x, ‖f x‖ ^ 2 ∂ν₁) + ∫ x, normGradSqFun P₀.metric f x ∂ν₁)) →
        (∀ x, orderedTorsionNorm P₀.metric P₀.connection P₀.frame x ≤ δ) →
        P₀.HasQuantitativeEquivariantLieCoframe volume a (Real.exp 1) := by
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_coframe_iteration_threshold n C₀ S₀ κ
  let δ := min ε (a / 2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro H instH I instIB M instM instChart instMan instT2 instComp P₀ b hgap hsob htor
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn⟩
  obtain ⟨ht, h1, h2, h3, h4⟩ := hsmall δ hδ.le (min_le_left _ _)
  have hactual := exists_equivariant_lie_coframe_of_small_parallelism
    (μ := volume) P₀ b hC₀ hS₀ hκ hδ.le ht (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
    hgap hsob htor
  dsimp only at hactual
  simp only [finrank_euclideanSpace_fin, Fintype.card_fin,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num] at hactual
  obtain ⟨B, hB, hJac, hnorm, omegaL, hweak, hmetric, hsym⟩ := hactual h1 h2 h3 h4
  exact ⟨B, hB, hJac, hnorm.trans (by dsimp [δ]; linarith [min_le_right ε (a / 2)]),
    omegaL, hweak, hmetric, hsym⟩

end DifferentialGeometry
