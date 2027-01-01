/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingSplitting
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingMixedConstancy

/-!
# Mixed oscillation from improving prefix splittings

The prefix coordinates normalized at radius two by Claim 2 of Section 3.2
supply the positive constant energy required in the mixed harmonic estimate.
The reference mean of a mixed entry may vary along the sequence.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- Radius-two normalization and the radius-dependent improving splittings that the
induction hypothesis gives for the prefix. -/
structure HasImprovingReferenceSplittings {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] (g : ∀ i, SmoothRiemannianMetric I (M i))
    (o : ∀ i, M i) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ) : Prop where
  /-- The original reference coordinates have vanishing splitting tolerance. -/
  reference : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (u i) (o i) 2 (δ i)
  /-- Each larger fixed ball admits improving invertible normalizations. -/
  normalized : ∀ R : ℝ, 2 ≤ R → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∃ A : Matrix (Fin k) (Fin k) ℝ, IsUnit A.det ∧
      IsComponentSplittingOnBall (g i) (fun a y => ∑ j, A a j * u i j y) (o i) R (δ i)

/-- Entrywise original Gram convergence for the improving first coordinates of an
expanding family, on both sides of the radius-two reference ball. -/
theorem IsExpandingSplittingFamily.prefix_gram
    {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)] [NeZero (Module.finrank ℝ E)]
    {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ} {k : ℕ}
    {v : ∀ i, Fin (k + 1) → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    {η : ℝ} (h : IsExpandingSplittingFamily g o scale v B η)
    (hp : HasImprovingReferenceSplittings g o (fun i (a : Fin k) => v i a.castSucc))
    (r : ℝ) (hr : 0 < r) (a b : Fin k) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (v i a.castSucc) x) (gradFun (g i) (v i b.castSucc) x) -
        if a = b then 1 else 0|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, href⟩ := hp.reference
  exact tendsto_original_prefix_gram_of_improving_normalizations M g h.complete o
    (fun i (a : Fin k) => v i a.castSucc) (by norm_num) hδ href hp.normalized
    (fun R _ => ⟨1, zero_le_one, h.eventually_ricci_fixed R⟩) r hr a b

/-- A universal tolerance for full-rank splittings yields mixed gradient energy and
centered square oscillation tending to zero between each improving prefix coordinate and
any coordinate of the full map. The centers are the actual mixed unit-ball means. -/
theorem exists_pos_mixed_oscillation_of_improving_prefix
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
      {v : ∀ i, Fin (k + 1) → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ},
      IsExpandingSplittingFamily g o scale v B η →
      HasImprovingReferenceSplittings g o (fun i (a : Fin k) => v i a.castSucc) →
      let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      ∀ (a : Fin k) (b : Fin (k + 1)),
      let w := fun i y => (g i).inner y
        (gradFun (g i) (v i a.castSucc) y) (gradFun (g i) (v i b) y)
      ∀ R : ℝ, 0 < R →
        Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (normGradSqFun (g i) (w i) y)
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫⁻ y, ‖w i y - ∫ z, w i z
            ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 1]‖ₑ ^ 2
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η, hη, hηε, hη1, hmix⟩ :=
    exists_pos_componentSplitting_mixed_constancy_tolerance (I := I) hn (Nat.succ_pos k) hε
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g o scale v B h hp
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  dsimp only
  intro a b
  apply hmix M g h.complete o scale h.scale_pos h.scale_zero h.ricci v h.smooth h.harmonic
    B h.reference h.splitting a.castSucc b 1 zero_lt_one
  intro r hr
  simpa only [normGradSqFun_def, ite_true] using h.prefix_gram hp r hr a a

end DifferentialGeometry
