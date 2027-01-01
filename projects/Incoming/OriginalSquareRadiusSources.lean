/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareRadius
import OriginalSquareSupportSources

/-! # Uniform support powers from a single physical moment -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The test potential and its construction may depend on each
compact smooth test of positive square integral. The constants
are shared by all metrics and spaces with these estimates. -/
def nativeSquareSmallContract : Prop :=
  ∀ n γ D A : ℝ, 0 < n → 0 < γ → 0 ≤ D → 0 ≤ A →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M),
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    (∀ (z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), HasCompactSupport z →
      let X := ∫ x, z x ^ 2 ∂μ
      0 < X → ∃ Y : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, 1 ≤ Y x) ∧
        Integrable (fun x => Y x ^ (2 * n)) μ ∧ (∫ x, Y x ^ (2 * n) ∂μ) ≤ A ∧
        ∀ x ∈ tsupport z, γ * (z x ^ 2 / X) ^ (1 / n) ≤ -ΔG g Y x + D) →
    nativeSupportSmall g (1 / (2 * n)) a C ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 / (2 * n) →
        nativeSupportAll g σ (max C ((min 1 a) ^ (-σ)))

/-- The homogeneous estimate follows by canceling the trace gain.
With the same constants the existing extension covers all finite
support masses, including zero. -/
theorem native_square_small : nativeSquareSmallContract := by
  intro n γ D A hn hγ hD hA
  obtain ⟨a, C, ha, hC, hr⟩ := native_square_radius n γ D A hn hγ hD hA
  refine ⟨a, C, ha, hC, ?_⟩
  intro E _ _ _ M _ _ _ _ _ g _ _ μ hpot
  have hsmall : nativeSupportSmall g (1 / (2 * n)) a C := by
    intro V z hV hz hc hs hb
    have hE : 0 ≤ ∫ x, normGradSqFun g z x ∂μ :=
      integral_nonneg (normGradSqFun_nonneg g z)
    have hb₀ : 0 < μ.real V := hb.1
    rcases le_or_gt (∫ x, z x ^ 2 ∂μ) 0 with hx | hx
    · exact hx.trans (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hb₀.le _)) hE)
    obtain ⟨Y, hY, hi, hm, hg⟩ := hpot ⟨z, hz⟩ hc hx
    obtain ⟨r, hpos, hd, hcost, he⟩ := hr _ hb
    have ht := native_square_picone g n γ D A r V Y ⟨z, hz⟩ hn hγ hD hA hpos hV
      hb₀ hx hc hs hY hi hm hd hcost hg
    rw [he, mul_assoc (γ / 2) C, mul_assoc (γ / 2)] at ht
    exact le_of_mul_le_mul_left ht (by positivity : 0 < γ / 2)
  exact ⟨hsmall, fun σ hσ hσγ => native_support_all g _ _ _ σ ha hC hσ hσγ hsmall⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_square_small))

end DifferentialGeometry.PDE.RicciFlow
end
