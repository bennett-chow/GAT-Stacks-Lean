/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSegmentBudget
import OriginalFiniteStepSources

/-! # Sharp distance on the chosen scored segments -/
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

/-- The map and curves are the ones giving the finite comparison.
The heat and score witnesses are supplied on these same curves. -/
def nativeSegmentIsometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (α a T B : ℝ) (φ v : ℝ → Sc) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (ψ : M → ℝ),
    let g := S.family.metric
    let μ := fun s => riemannianVolumeMeasure II M (g s)
    let n : ℝ := Module.finrank ℂ E
    α < a → a < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Ioo α T, ∀ x, -B ≤ S.scalar t x) →
    nativeUniformOpenLog S a T W → nativeTerminalMetricLimit S T W h →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    (∀ s ∈ Ioo a T, IsFiniteMeasure (μ s) ∧ ∃ c : ℝ, 0 < c ∧ slabLogLaplacian S s c) →
    ∀ {X : Type*} [MetricSpace X] (ι : W → X),
      (∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
      ∀ {Y : Type*} [MetricSpace Y] (p : X → Y) (G : Set X) (j : G → M)
          (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ s, X → Lp ℝ 2 (μ s))
          (ρ : X → ℝ → Sc) (f : X → M → ℝ) (D₀ : ℝ),
        let ν := fun z s => nativeRowMeasure (μ s) (k s z)
        (∀ x z, dist (p x) (p z) ≤ dist x z) →
        (∀ x, ∀ z : W, f x z = dist x (ι z)) →
        (∀ z, ∀ s ∈ Ioo a T,
          ⇑(ρ z s) =ᵐ[μ s] k s z ∧ (∀ x, 0 < ρ z s x) ∧ hasRowCutoffs (g s) (ρ z s) ∧
          (∃ C : ℝ, ν z s ≤ ENNReal.ofReal C • μ s) ∧
          IsProbabilityMeasure (ν z s) ∧ (∀ᵐ x ∂ν z s, x ∈ (W : Set M)) ∧
          ∃ t : ℝ → M → ℝ, nativeJointTraceBound s T n B (ν z)
            (fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2) t) →
        (∀ s ∈ Ioo a T, ∀ x z,
          let A := dist x z / Real.sqrt (T - s)
          let F := fun u => min (f x u / Real.sqrt (T - s)) A
          Measurable F ∧ (∀ u, F u ∈ Icc 0 A) ∧
          Integrable F (ν x s) ∧ Integrable (fun u => A - F u) (ν z s) ∧
          (∫ u, F u ∂ν x s) ≤ D₀ ∧ (∫ u, A - F u ∂ν z s) ≤ D₀) →
        (∀ x y : X, let l := dist (p x) (p y)
          ∃ γ : ℝ → X, LipschitzWith (Real.sqrt n).toNNReal γ ∧ γ 0 = x ∧ γ l = y ∧
            (∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (p (γ s)) (p (γ t)) = |s - t|) ∧
            (0 < l → nativeScoredWitnesses S G j a T B l γ ν P ρ)) →
        Isometry p

/-- On each lift use its own good parameters and its own scored pair.
No simultaneous almost-everywhere claim over all segments is made. -/
theorem native_segment_isometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSegmentIsometryContract S := by
  intro hS α a T B φ v W h ψ g μ n hα ha hB hφ hR ho hm hl hreg X inst ι hι
    Y inst' p G j P k ρ f D₀ ν hp hf hrow hcost hseg
  apply native_segment_budget p (Real.sqrt n).toNNReal hp
  intro x z l
  obtain ⟨γ, hγ, hx, hz, hiso, hwit⟩ := hseg x z
  refine ⟨γ, hγ, hx, hz, ?_⟩
  intro hpos
  obtain ⟨r, lam, base, F, u, _, _, _, hsrc, _, hu, hae⟩ := hwit hpos
  let w := fun i b => ∫ x, F i x ∂ν (γ b) (r i)
  filter_upwards [hae] with y hy
  obtain ⟨hy', C, d, _, _, _, _, _, _, hpair, _⟩ := hy
  have hprob (s) (hs : s ∈ Ioo a T) := (hrow (γ y) s hs).2.2.2.2.1
  obtain ⟨q, V, hiE, hE, _, _, hq, ht, _, _, _, hshift, _, hmass, _⟩ :=
    native_profile_vanishing S a T B l y C (fun b => ν (γ b)) (ρ (γ y)) r lam w u
      hprob (fun i => (hsrc i).1.1) hpair
  let t := fun i => T - q i
  have hy₀ : y ∈ Icc 0 l := ⟨hy'.1.le, hy'.2.le⟩
  refine native_sample_budget S hS α a T B φ v W h ψ hα ha hB hφ hR ho hm hl hreg ι hι
    γ l y (Real.sqrt n) D₀ hy₀ (Real.sqrt_nonneg _) ?_ k (ρ (γ y)) (f (γ y))
    (hf (γ y)) ?_ ?_ q (fun i => w i y) (fun i => u i (t i)) V C
    (tendsto_nhdsWithin_iff.mp hq).1 ?_ hE hshift ?_
  · intro b hb
    have hb' : b ∈ Icc 0 l := ⟨hy₀.1.trans hb.1, hb.2⟩
    have he := hiso y hy₀ b hb'
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb.1)] at he
    have hle := hγ.dist_le_mul y b
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hb.1)] at hle
    exact ⟨he ▸ hp (γ y) (γ b), hle⟩
  · intro s hs
    obtain ⟨he, hpos', hcut, hdom, _⟩ := hrow (γ y) s hs
    exact ⟨he, hpos', hcut, hdom⟩
  · intro b _ s hs
    obtain ⟨_, _, _, _, hprob', hw, htr⟩ := hrow (γ b) s hs
    exact ⟨hprob', hw, htr, hcost s hs (γ y) (γ b)⟩
  · intro i
    obtain ⟨hqi, hi, hF, _, _, _, hqF, _⟩ := ht i
    have hlam := (hsrc i).2.2.2.1
    exact ⟨lt_of_lt_of_le (by positivity) hqi.1, ⟨(hsrc i).1.1.trans hi.1.1, hi.1.2⟩,
      fun x => ((hu i).2.1 (t i) hi.1 x).2, hF, hqF, hiE i⟩
  · exact hmass.mono fun _ hi => hi.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_segment_isometry))

end DifferentialGeometry.PDE.RicciFlow
end
