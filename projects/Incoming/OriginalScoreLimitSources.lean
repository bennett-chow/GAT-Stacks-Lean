/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScoreLimit
import OriginalScorePairSources

/-! # Score convergence on the selected profile -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The two scores evaluated in the same physical row. -/
def nativeScoreFields (g : ℕ → Met) (ρ u : ℕ → Sc) (q : ℕ → ℝ)
    (X Y : ℕ → M → ℝ) (N : ℕ → Measure M) : Prop :=
  let V := fun i => gradG (g i) (u i)
  let R := fun i x => Real.sqrt (q i) * nativeRowDiv (g i) (ρ i) (V i) x + X i x / 2
  let U := fun i x =>
    Real.sqrt (q i) * nativeRowDiv (g i) (ρ i) (nativeQuarterTurn (V i)) x + Y i x / 2
  (∀ i, Integrable (fun x => R i x ^ 2) (N i) ∧ Integrable (fun x => U i x ^ 2) (N i)) ∧
  Tendsto (fun i => ∫ x, R i x ^ 2 ∂N i) atTop (𝓝 0) ∧
  Tendsto (fun i => ∫ x, U i x ^ 2 ∂N i) atTop (𝓝 0)

/-- Keep every sampled conclusion on exactly the witnesses used by the scores. -/
def nativeScoredPair {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (a T B l y C : ℝ)
    (ν : ℝ → ℝ → Measure M) (ρ : ℝ → Sc)
    (r lam : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (u : ℕ → ℝ → Sc) : Prop :=
  let g := S.family.metric
  let m : ℝ := Module.finrank ℝ E
  let F := fun t => normGradSqFun (g t) (fun x => Real.log (ρ t x))
  let R := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
  let A := fun t => nativeSolitonSquare (g t) (ρ t) (T - t)
  let H := fun i t => frobeniusSqGradVector (g t) (fun x => gradFun (g t) (u i t) x)
  ∃ (q : ℕ → ℝ) (v : ℕ → Sc),
    let t := fun i => T - q i
    let X := fun i x => (u i (t i) x - w i y) / Real.sqrt (q i)
    let Y := fun i x => v i x / Real.sqrt (q i)
    let Z := fun i x => gradFun (g (t i)) (v i) x -
      ComplexManifold.canonicalRealTangentJ x (gradFun (g (t i)) (u i (t i)) x)
    let err := fun i x => (g (t i)).inner x (Z i x) (Z i x)
    nativeScoreFields (fun i => g (t i)) (fun i => ρ (t i)) (fun i => u i (t i))
      q X Y (fun i => ν y (t i)) ∧
    StrictAnti q ∧ Tendsto q atTop (𝓝[>] 0) ∧
    (∀ i, q i ∈ Icc (lam i / 32) (lam i / 16) ∧
      t i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T ∧
      let N := ν y (t i)
      Integrable (F (t i)) N ∧ Integrable (R (t i)) N ∧
      Integrable (H i (t i)) N ∧ Integrable (A (t i)) N ∧
      q i * (∫ x, F (t i) x ∂N) ≤ m / 2 + B * q i ∧
      q i ^ 2 * (∫ x, R (t i) x ∂N) ≤ 32 * (8 * m + B * (T - a) / 2 + 1) ∧
      Integrable (err i) N ∧ Integrable (X i) N ∧ Integrable (Y i) N ∧
      (∫ x, X i x ∂N) = 0 ∧ (∫ x, Y i x ∂N) = 0 ∧
      (∃ K : ℝ, ∀ x, |X i x| ≤ K ∧ |Y i x| ≤ K) ∧
      ∀ b, Integrable (X i) (ν b (t i)) ∧
        (∫ x, X i x ∂ν b (t i)) = (w i b - w i y) / Real.sqrt (q i)) ∧
    Tendsto (fun i => ∫ x, normGradSqFun (g (t i)) (u i (t i)) x ∂ν y (t i)) atTop (𝓝 1) ∧
    Tendsto (fun i => ∫ x, err i x ∂ν y (t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => q i * (∫ x, H i (t i) x ∂ν y (t i)) +
      q i ^ 2 * ∫ x, A (t i) x ∂ν y (t i)) atTop (𝓝 0) ∧
    nativeProfileControl (fun i b => ν b (t i)) X l y C q ∧
    (∀ i, let N := ν y (t i)
      let D₁ := normGradSqFun (g (t i)) (u i (t i))
      let D₂ := normGradSqFun (g (t i)) (v i)
      Integrable D₁ N ∧ Integrable D₂ N ∧
      Integrable (fun x => X i x ^ 2) N ∧ Integrable (fun x => Y i x ^ 2) N ∧
      (∫ x, X i x ^ 2 ∂N) ≤ 2 * (∫ x, D₁ x ∂N) ∧ (∫ x, D₁ x ∂N) ≤ 1 ∧
      (∫ x, Y i x ^ 2 ∂N) ≤ 2 * (∫ x, D₂ x ∂N) ∧
      (∫ x, D₂ x ∂N) ≤ 2 * ((∫ x, err i x ∂N) + 1)) ∧
    (∀ᶠ i in atTop, let N := ν y (t i)
      (∫ x, X i x ^ 2 ∂N) + (∫ x, Y i x ^ 2 ∂N) ≤ 8 ∧
      1 / 2 ≤ N.real {x | |X i x| ≤ 4 ∧ |Y i x| ≤ 4}) ∧
    ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ z ∈ Icc 0 L,
      y + z * √(q i) ≤ l ∧
      |(∫ x, X i x ∂ν (y + z * √(q i)) (t i)) - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- Row and longitudinal data are needed only on the original proper intervals. -/
def nativeScoredProfileContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  let g := S.family.metric
  let μ := fun s => riemannianVolumeMeasure II M (g s)
  ∀ (a T B l y C : ℝ) (ν : ℝ → ℝ → Measure M) (ρ : ℝ → Sc) (r lam : ℕ → ℝ)
      (w : ℕ → ℝ → ℝ) (u : ℕ → ℝ → Sc),
    (∀ t ∈ Ioo a T, CanonicalKahler.Hermitian (g t) ∧
      DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm (g t)) = 0 ∧
      (∀ x, 0 < ρ t x) ∧ hasRowCutoffs (g t) (ρ t) ∧ IsProbabilityMeasure (ν y t) ∧
      ∃ k : Lp ℝ 2 (μ t), ⇑(ρ t) =ᵐ[μ t] k ∧ ν y t = nativeRowMeasure (μ t) k) →
    (∀ i, a < r i ∧ ∀ t ∈ Ioo (r i) T, ∀ x, normGradSqFun (g t) (u i t) x ≤ 1) →
    nativeProfilePair S a T B l y C ν ρ r lam w u →
    nativeScoredPair S a T B l y C ν ρ r lam w u

/-- No second choice of clocks, coordinates or soliton estimates is made. -/
theorem native_scored_profile {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeScoredProfileContract S := by
  unfold nativeScoredProfileContract
  intro g μ a T B l y C ν ρ r lam w u hrow hgrad hpair
  obtain ⟨q, v, hp⟩ := hpair
  refine ⟨q, v, ?_, hp⟩
  obtain ⟨_, _, htime, _, herr, hsmall, _, hboth, _⟩ := hp
  let t := fun i => T - q i
  let N := fun i => ν y (t i)
  let V := fun i => gradG (g (t i)) (u i (t i))
  let H := fun i => frobeniusSqGradVector (g (t i)) (V i)
  let A := fun i => nativeSolitonSquare (g (t i)) (ρ (t i)) (T - t i)
  let X := fun i x => (u i (t i) x - w i y) / Real.sqrt (q i)
  let Y := fun i x => v i x / Real.sqrt (q i)
  let Z := fun i x => gradFun (g (t i)) (v i) x - nativeQuarterTurn (V i) x
  let err := fun i x => (g (t i)).inner x (Z i x) (Z i x)
  let R := fun i x => Real.sqrt (q i) * nativeRowDiv (g (t i)) (ρ (t i)) (V i) x + X i x / 2
  let U := fun i x => Real.sqrt (q i) *
    nativeRowDiv (g (t i)) (ρ (t i)) (nativeQuarterTurn (V i)) x + Y i x / 2
  have ht (i) : t i ∈ Ioo (r i) T := (htime i).2.1.1
  have heq (i) : T - t i = q i := sub_sub_cancel _ _
  have hq (i) : 0 < q i := (heq i) ▸ sub_pos.mpr (ht i).2
  have hb (i) :
      let c := q i * ((∫ x, H i x ∂N i) + Real.sqrt (∫ x, A i x ∂N i))
      Integrable (fun x => R i x ^ 2) (N i) ∧ Integrable (fun x => U i x ^ 2) (N i) ∧
        (∫ x, R i x ^ 2 ∂N i) ≤ c ∧ (∫ x, U i x ^ 2 ∂N i) ≤ c + (∫ x, err i x ∂N i) / 2 := by
    obtain ⟨hg, hd, hρ, hc, hν, k, hk, hN⟩ :=
      hrow (t i) ⟨(hgrad i).1.trans (ht i).1, (ht i).2⟩
    obtain ⟨_, _, hF, _, hH, hA, _⟩ := htime i
    obtain ⟨hu, hv, hx, hy, hX, _, hY, _⟩ := hboth i
    have hNi : N i = nativeRowMeasure (μ (t i)) k := hN
    have ha : A i = nativeSolitonSquare (g (t i)) (ρ (t i)) (q i) := by
      unfold A
      rw [heq]
    change Integrable (A i) (N i) at hA
    rw [ha] at hA
    rw [ha, hNi]
    apply native_paired_scores (g (t i)) (ρ (t i)) k hρ hk hc _ _ hg hd
      (q i) (w i y) (u i (t i)) (v i) (hq i) ((hgrad i).2 _ (ht i))
    all_goals rw [← hNi]
    all_goals assumption
  refine ⟨fun i => ⟨(hb i).1, (hb i).2.1⟩, ?_⟩
  exact native_score_limit q (fun i => ∫ x, H i x ∂N i) (fun i => ∫ x, A i x ∂N i)
    (fun i => ∫ x, err i x ∂N i) (fun i => ∫ x, R i x ^ 2 ∂N i)
    (fun i => ∫ x, U i x ^ 2 ∂N i) hq
    (fun i => integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg (g (t i)) x _)
    (fun i => integral_nonneg (tensorSq_nonneg _ _)) hsmall herr
    (fun i => ⟨integral_nonneg fun x => sq_nonneg _, (hb i).2.2.1⟩)
    (fun i => ⟨integral_nonneg fun x => sq_nonneg _, (hb i).2.2.2⟩)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_scored_profile))

end DifferentialGeometry.PDE.RicciFlow
end
