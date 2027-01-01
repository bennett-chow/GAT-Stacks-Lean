/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProfileCost
import OriginalShiftedEdgeSources

/-! # Uniform shifted bounds on the sampled physical rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

/-- A single error for all offsets and bounded tests on each fixed interval. -/
def nativeProfileControl {U : Type*} [MeasurableSpace U]
    (ν : ℕ → ℝ → Measure U) (X : ℕ → U → ℝ) (l y C : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L →
    let cap := Real.exp (L ^ 2 / 4 + 3 * L)
    let ε := fun i : ℕ => cap * C * ((1 : ℝ) / 2) ^ (i + 1) * L ^ 2
    Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ j ∈ Icc 0 L,
      let b := y + j * Real.sqrt (q i)
      let E' := fun x => Real.exp (j * X i x / 2 - j ^ 2 / 4)
      b ≤ l ∧
      0 ≤ j * (j - ∫ x, X i x ∂ν i b) ∧
      cap * (j * (j - ∫ x, X i x ∂ν i b)) ≤ ε i ∧
      ∀ (Z : U → ℝ) (N : ℝ), Measurable Z → 0 ≤ N →
        (∀ x, 0 ≤ Z x) → (∀ x, Z x ≤ N) →
        let cost := 2 * (∫ x, Z x ∂ν i b) + N * ε i
        (∫ x, min (E' x) cap * Z x ∂ν i y) ≤ cost ∧
        ((∀ x, j + 6 < X i x → Z x = 0) → (∫ x, E' x * Z x ∂ν i y) ≤ cost)

/-- The lags and the physical tests are fixed before the length. -/
def nativeShiftedFamilyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (ι : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Continuous p → ∀ a T : ℝ,
    let μ := fun s => riemannianVolumeMeasure II M (S.family.metric s)
    ∀ k : ∀ t, X → Lp ℝ 2 (μ t), (∀ s ∈ Ioo a T, nativeRegularClock S G ι s T (k s)) →
    (∀ x y : G, Tendsto (fun t => riemannianEDistOf (S.family.metric t) (ι x) (ι y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    ∀ (γ : ℝ → X) (l y C : ℝ) (q : ℕ → ℝ) (f : ℕ → Sc) (w : ℕ → ℝ → ℝ),
    let t := fun i => T - q i
    let ν := fun i b => nativeRowMeasure (μ (t i)) (k (t i) (γ b))
    let X₀ := fun i x => (f i x - w i y) / Real.sqrt (q i)
    0 ≤ y → 0 ≤ C → (∀ i, t i ∈ Ioo a T) →
    (∀ i b, IsProbabilityMeasure (ν i b)) →
    (∀ b ∈ Icc 0 l, ∀ c ∈ Icc 0 l, dist (p (γ b)) (p (γ c)) = |b - c|) →
    (∀ i, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, |f i x| ≤ B ∧ normGradSqFun (S.family.metric (t i)) (f i) x ≤ 1) →
    (∀ i, LipschitzOnWith 1 (w i) (Icc 0 l)) →
    (∀ i b, (∫ x, f i x ∂ν i b) = w i b) →
    (∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ j ∈ Icc 0 L,
      y + j * √(q i) ≤ l ∧
      |(∫ x, X₀ i x ∂ν i (y + j * √(q i))) - j| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L) →
    nativeProfileControl ν X₀ l y C q

/-- Use the original alignment tail. Only the error term carries the cap. -/
theorem native_shifted_family {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (ι : G → M) (p : X → Q) :
    nativeShiftedFamilyContract S G ι p := by
  intro hS hG hp a T μ k hc hd γ l y C q f w t ν X₀ hy hC ht hn hγ hf hw hm hal
    L hL cap ε
  obtain ⟨hε, hcost⟩ := native_profile_cost C L hC hL
  refine ⟨hε, ?_⟩
  filter_upwards [hal L hL] with i hi
  intro j hj b E'
  obtain ⟨hb, hdiff⟩ := hi j hj
  obtain ⟨B, hB, htest⟩ := hf i
  have h := native_offset_comparison S G ι p hS hG hp (t i) T (k (t i)) (hc _ (ht i)) hd
  dsimp only at h
  rw [show T - t i = q i from sub_sub_cancel T (q i)] at h
  have hr := (h γ l y j L (f i) B (w i) (hn i) hγ hy hj.1 hj.2 hb hB htest (hw i) (hm i)).2
  simp only [one_mul, zero_mul, add_zero] at hr
  have he : cap * (j * (j - ∫ x, X₀ i x ∂ν i b)) ≤ ε i := hcost i j _ hj hdiff
  refine ⟨hb, hr.1, he, ?_⟩
  intro Z N hZ hN hz hz' cost
  have hle : 2 * (∫ x, Z x ∂ν i b) + N * cap * (j * (j - ∫ x, X₀ i x ∂ν i b)) ≤ cost := by
    unfold cost
    rw [mul_assoc N]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hN)
  obtain ⟨h₁, h₂⟩ := hr.2 Z N hZ hN hz hz'
  exact ⟨h₁.trans hle, fun hs => (h₂ hs).trans hle⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_shifted_family))

end DifferentialGeometry.PDE.RicciFlow
end
