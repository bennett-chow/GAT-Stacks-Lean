/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLateSmoothing
import OriginalSoftTruncationSources

/-! # Clipped distance and a smooth scalar test -/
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

/-- Smooth the clipped distance on the original compact support. Keep its
slope exact and all constants independent of the comparison time. -/
def nativeDistanceSquareContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s T B : ℝ) (φ v : ℝ → Sc),
    a < s → s < T → 0 ≤ B → nativeAffinePotentialPath S a T φ v →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    let q := T - s
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    let n := (Module.finrank ℂ E : ℝ)
    let N := n + B * q
    IsFiniteMeasure μ → (∃ c : ℝ, 0 < c ∧ slabLogLaplacian S s c) →
    ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (A : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let F := normGradSqFun g (fun x => Real.log (ρ x))
    IsProbabilityMeasure ν → ν ≤ ENNReal.ofReal A • μ → Integrable F ν →
    q * (∫ x, F x ∂ν) ≤ N →
    ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W) (ψ : M → ℝ),
      nativeTerminalMetricLimit S T W h →
      (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
      let P := nativePositiveTrial φ v s T B
      let Z := fun x => q * v s x + φ s x - ψ x + B * q ^ 2
      let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
      ∀ {X : Type*} [MetricSpace X] (ι : W → X),
        (∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
        ∀ p z : X, ∀ L : Set M, IsCompact L → L ⊆ (W : Set M) →
        ∀ δ : ℝ, 0 < δ → ∃ Y : Sc,
        (∀ x : W, x.val ∈ L →
          |Y x.val / Real.sqrt q - min (dist p (ι x) / Real.sqrt q)
            (dist p z / Real.sqrt q)| ≤ δ) ∧
        ∀ᶠ b in 𝓝[<] T, b ∈ Ioo s T ∧ ∀ K : ℝ, 0 < K → ∃ θ τ : Sc,
        (∀ x, θ x = Real.exp (-(P b x) / (2 * K)) ∧ τ x = 2 * K * (1 - θ x) ∧
          θ x ∈ Icc 0 1 ∧ τ x ∈ Icc 0 (2 * K)) ∧
        (Integrable (normGradSqFun g θ) ν ∧ Integrable (normGradSqFun g τ) ν ∧
          q * (∫ x, normGradSqFun g θ x ∂ν) ≤ 4 * N ∧
          q * (∫ x, normGradSqFun g τ x ∂ν) ≤ (2 * K) ^ 2 * (4 * N)) ∧
        (∀ (σ : ℝ → Measure M) (t : ℝ → M → ℝ), (∀ᵐ x ∂σ s, x ∈ (W : Set M)) →
          nativeJointTraceBound s T n B σ Z t →
          Integrable τ (σ s) ∧ (∫ x, τ x ∂σ s) ≤ 2 * n + 1 + B * q ∧
          (∫ x, 1 - θ x ∂σ s) ≤ (2 * n + 1 + B * q) / (2 * K)) ∧
        ∀ x ∈ L, ∀ u : TangentSpace II x, ∀ U H : ℝ, g.inner x u u ≤ 1 → |U| ≤ H →
          θ x * (mvfderiv II Y x u - g.inner x u u) +
            U * (Real.sqrt q * mvfderiv II θ x u) ≤
            (1 - g.inner x u u) / 2 - θ x * ((b - s) * S.ricciAt s x (vec2 u u)) -
            q * (hessFun g τ x u u + hessFun g τ x (J x u) (J x u)) / 4 +
            3 * H ^ 2 / (4 * K)

/-- Smooth the unscaled clipped distance and use the physical slope
before dividing the values by the square root of the lag. -/
theorem native_distance_square {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDistanceSquareContract S := by
  intro hS a s T B φ v has hst hB hφ hR q g μ n N hμ hLog k ρ A he hp hc ν F hν hcap hi hI
    W h ψ hm hl P Z J X inst ι hι p z L hL hw δ hδ
  let f := fun x : W => min (dist p (ι x)) (dist p z)
  have hf (x : W) : |f x| ≤ dist p z := by
    have h₀ : 0 ≤ f x := le_min dist_nonneg dist_nonneg
    rw [abs_of_nonneg h₀]
    exact min_le_right _ _
  have hd (x y : W) : edist (f x) (f y) ≤ riemannianEDistOf h x y := by
    refine le_trans ?_ (hι x y)
    rw [edist_dist, edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [sub_self, abs_zero]
    exact max_le (by rw [← Real.dist_eq]; exact dist_dist_dist_le_right _ _ _) dist_nonneg
  have hq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (sub_pos.mpr hst)
  obtain ⟨Y, hy, hdY⟩ := native_late_smoothing S T W h hm f (dist p z) dist_nonneg
    hf hd L hL hw (δ * Real.sqrt q) (mul_pos hδ hq)
  refine ⟨Y, ?_, ?_⟩
  · intro x hx
    rw [min_div_div_right hq.le, ← sub_div, abs_div, abs_of_pos hq]
    exact (div_le_iff₀ hq).mpr (hy x hx)
  filter_upwards [hdY, Ioo_mem_nhdsLT hst] with b hb hb'
  refine ⟨hb', ?_⟩
  intro K hK
  obtain ⟨θ, τ, hθ, hg, hcost, hsq⟩ := native_trial_square S hS a s T B φ v has hst
    hB hφ hR hμ hLog k ρ A he hp hc hν hcap hi hI W h ψ hm hl b hb' K hK
  refine ⟨θ, τ, hθ, hg, hcost, ?_⟩
  intro x hx u U H hu hU
  have ht := (le_abs_self _).trans (hb x hx u)
  have hh := hsq x u (mvfderiv II Y x u) 0 U H hu hU le_rfl
    (by rw [add_zero]; exact ht)
  rw [add_zero] at hh
  exact hh

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_distance_square))

end DifferentialGeometry.PDE.RicciFlow
end
