/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTrialCeiling
import OriginalSliceBudgetSources

/-! # Select one physical trial after the compact is fixed -/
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

/-- The same proper comparison clock gives the scalar square, both
gradient budgets and the potential price at every admissible pole. -/
def nativeSelectedTrialContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s T B : ℝ) (φ v : ℝ → Sc),
    a < s → s < T → 0 ≤ B → nativeAffinePotentialPath S a T φ v →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    let q := T - s
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    let n := (Module.finrank ℂ E : ℝ)
    let N := n + B * (T - a)
    let P := 2 * n + 1 + B * (T - a)
    IsFiniteMeasure μ → (∃ c : ℝ, 0 < c ∧ slabLogLaplacian S s c) →
    ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (A : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let F := normGradSqFun g (fun x => Real.log (ρ x))
    IsProbabilityMeasure ν → ν ≤ ENNReal.ofReal A • μ → Integrable F ν →
    q * (∫ x, F x ∂ν) ≤ (Module.finrank ℝ E : ℝ) / 2 + B * q →
    ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W) (ψ : M → ℝ),
      nativeTerminalMetricLimit S T W h →
      (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
      let Z := fun x => q * v s x + φ s x - ψ x + B * q ^ 2
      ∀ {X : Type*} [MetricSpace X] (ι : W → X),
        (∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
        ∀ (p z : X) (L : Set M), IsCompact L → L ⊆ (W : Set M) →
        ∀ K : ℝ, 0 < K → ∃ (Y θ τ : Sc) (β : ℝ), |β| ≤ 1 ∧
        (∀ x : W, x.val ∈ L →
          |Y x.val / Real.sqrt q - min (dist p (ι x) / Real.sqrt q)
            (dist p z / Real.sqrt q)| ≤ 1) ∧
        (∀ x, θ x ∈ Icc 0 1) ∧ (∀ x, τ x ∈ Icc 0 (2 * K)) ∧
        Integrable (fun x => 1 - θ x) ν ∧
        (Integrable (normGradSqFun g θ) ν ∧ Integrable (normGradSqFun g τ) ν ∧
          q * (∫ x, normGradSqFun g θ x ∂ν) ≤ 4 * N ∧
          q * (∫ x, normGradSqFun g τ x ∂ν) ≤ (2 * K) ^ 2 * (4 * N)) ∧
        (∀ (σ : ℝ → Measure M) (t : ℝ → M → ℝ), (∀ᵐ x ∂σ s, x ∈ (W : Set M)) →
          nativeJointTraceBound s T n B σ Z t →
          Integrable τ (σ s) ∧ (∫ x, τ x ∂σ s) ≤ P ∧
          (∫ x, 1 - θ x ∂σ s) ≤ P / (2 * K)) ∧
        ∀ x ∈ L, ∀ (V : Vec) (U H : ℝ), g.inner x (V x) (V x) ≤ 1 → |U| ≤ H →
          let J := nativeQuarterTurn V
          let m := g.inner x (V x) (V x)
          θ x * (mvfderiv II Y x (V x) - m) + U * nativeScaledAction V (Real.sqrt q) θ x ≤
            (1 - m) / 2 - θ x * (β * q * ricciBilinear g x (V x) (V x)) -
              q * (hessFun g τ x (V x) (V x) + hessFun g τ x (J x) (J x)) / 4 +
              3 * H ^ 2 / (4 * K)

/-- Choose a proper time in the common filter for the one smoothing.
The potentials at that time can be integrated against every eligible row. -/
theorem native_selected_trial {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSelectedTrialContract S := by
  intro hS a s T B φ v has hst hB hφ hR q g μ n N P hμ hlog k ρ A he hp hcut ν F
    hν hcap hi hF W h ψ hm hl Z X inst ι hι p z L hL hsub K hK
  obtain ⟨hd, hn, hP, hratio⟩ := native_trial_ceiling E a s T B has hst hB
  rw [hd] at hF
  obtain ⟨Y, hy, hlate⟩ := native_distance_square S hS a s T B φ v has hst hB hφ hR
    hμ hlog k ρ A he hp hcut hν hcap hi hF W h ψ hm hl ι hι p z L hL hsub 1 zero_lt_one
  obtain ⟨b, hb, hchoice⟩ := hlate.exists
  obtain ⟨θ, τ, hθ, ⟨hiθ, hiτ, h₁, h₂⟩, hcost, hs⟩ := hchoice K hK
  obtain ⟨hb', hβ⟩ := hratio b hb
  have h₃ : 4 * (n + B * q) ≤ 4 * N := mul_le_mul_of_nonneg_left hn (by norm_num)
  refine ⟨Y, θ, τ, (b - s) / q, hb', hy, fun x => (hθ x).2.2.1, fun x => (hθ x).2.2.2,
    ?_, ⟨hiθ, hiτ, h₁.trans h₃, h₂.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))⟩,
    ?_, ?_⟩
  · have hmeas : Measurable (fun x => 1 - θ x) :=
      measurable_const.sub θ.contMDiff.continuous.measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    obtain ⟨hh, hh'⟩ := (hθ x).2.2.1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hh')]
    exact sub_le_self _ hh
  · intro σ t hw ht
    obtain ⟨h₄, h₅, h₆⟩ := hcost σ t hw ht
    exact ⟨h₄, h₅.trans hP, h₆.trans (div_le_div_of_nonneg_right hP (by positivity))⟩
  intro x hx V U H hv hu J m
  have hric : S.ricciAt s x (vec2 (V x) (V x)) = ricciBilinear g x (V x) (V x) := by
    rw [SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor]
    rfl
  have ht := hs x hx (V x) U H hv hu
  rw [hric] at ht
  rw [hβ]
  exact ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_selected_trial))

end DifferentialGeometry.PDE.RicciFlow
end
