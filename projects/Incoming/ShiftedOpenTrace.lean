/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted proof of the uniform trace in the prescribed normalization.
-/
import PositiveConcavity
import RegularUniform
import AffineTraceShift

/-! # Uniform trace after a change of the final representative

The scalar equation and its comparison poles give concavity in the
original normalization. The local means apply to the potential with
the endpoint correction subtracted. Both potentials have the same
prescribed trace, and the final estimate holds for the original one.
-/

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]
    [T2Space S] [SigmaCompactSpace S]

private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := S)

variable {T : ℝ} {A χ : Form E S 2} {μ : Measure S}
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), S; ℝ⟯} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) S}

/-- Uniform convergence at all regular centers. The measure ν tests
the trace and dominates the local averages. The fixed measure μ in
the scalar volume identity may be different. -/
theorem shifted_open_trace (hT : 0 < T) (sol : PositiveSolution T A χ μ φ g)
    (poles : ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, S; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, JJ x u]
        0 ≤ A x e + r * χ x e + manifoldDdc JJ L L.contMDiff x e)
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {ν : Measure S} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (q : S → M) (hq : Continuous q) {U : M → ℝ} (hU : Continuous U)
    (trace : TendstoInMeasure ν (fun t x => φ t x) (𝓝[>] 0) (U ∘ q))
    (b : S → ℝ) (cb : Continuous b) {C : ℝ} (hb : ∀ x, |b x| ≤ C)
    (means : HasCorrectedMeans (𝓝[>] 0) q ν (fun t _ x => φ t x - t / T * b x)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t x - U (q x)| ≤ ε t := by
  let F : ℝ → S → ℝ := fun t x => φ t x
  have hc := positive_concavity hT sol poles
  have cF (t : ℝ) (_ht : t ∈ Ioo 0 T) : Continuous (fun x => F t x - t / T * b x) :=
    (φ t).contMDiff.continuous.sub (continuous_const.mul cb)
  apply affine_uniform_unshift (F := F) (T := T) (U := U ∘ q) hb
  exact regular_uniform (F := fun t x => F t x - t / T * b x)
    (μ := ν) (d := (Module.finrank ℝ E : ℝ)) hT q hq hU cF
    (affine_slab_shift (F := F) hT hb sol.2.1)
    (affine_concavity_shift (F := F) b hc)
    ((affine_trace_shift (F := F) (T := T) hb).mp trace) means

end MMPCheck
end
