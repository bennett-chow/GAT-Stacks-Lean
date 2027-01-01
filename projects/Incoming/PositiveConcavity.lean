/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the proper affine solution with its trace.
-/
import PositiveTranslate
import GivenSpeed
import OriginalDiscClockConcavitySources
import ResolutionUniform

/-! # From the positive volume equation to the resolution trace

At any proper reference time read the prescribed density from the measure
identity. Only the spatial comparison functions on proper classes enter
the concavity argument. The trace is used after this step.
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

variable {T : ℝ} {A χ : Form E S 2} {μ : Measure S}
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), S; ℝ⟯} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) S}

/-- The corrected potential is concave in the original time. The pole
may depend on the positive class and has no uniform size requirement. -/
theorem positive_concavity (hT : 0 < T) (sol : PositiveSolution T A χ μ φ g)
    (poles : ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, S; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ A x e + r * χ x e + manifoldDdc J L L.contMDiff x e) :
    ∀ x : S, ConcaveOn ℝ (Ioo 0 T)
      (fun t => φ t x - (Module.finrank ℝ E : ℝ) * t * Real.log t) := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_between hT
  have ht : τ ∈ Ioo 0 T := ⟨hτ, hτ'⟩
  obtain ⟨R, _, hp, _, hd⟩ :=
    (pointwise_volume_iff ht g μ (fun t => φ t) sol.1).mpr sol.2.2.2
  have path : nativeDiscAffineClockPath (g τ) φ g R A χ T :=
    ⟨sol.1.continuousOn, hp, hd, sol.2.2.1, sol.2.1, poles⟩
  exact fun x => (native_disc_affine_concavity (g τ) φ g R A χ T path x).1

/-- The original L¹ normalization gives the common time modulus for
the proper scalar solution on the resolution open. -/
theorem positive_uniform (hT : 0 < T) (sol : PositiveSolution T A χ μ φ g)
    (poles : ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, S; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ A x e + r * χ x e + manifoldDdc J L L.contMDiff x e)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {ν : Measure M} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (j : S → M) (hj : DenseRange j) {F : ℝ → M → ℝ} {U : M → ℝ}
    (hU : Continuous U) (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (he : ∀ t ∈ Ioo 0 T, ∀ x, φ t x = F t (j x))
    (trace : Tendsto (fun t => eLpNorm (F t - U) 1 ν) (𝓝[>] 0) (𝓝 0))
    (means : HasCorrectedMeans (𝓝[>] 0) id ν (fun t _ => F t)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t x - U (j x)| ≤ ε t := by
  have hc : ∀ y ∈ range j, ConcaveOn ℝ (Ioo 0 T)
      (fun t => F t y - (Module.finrank ℝ E : ℝ) * t * Real.log t) := by
    rintro _ ⟨x, rfl⟩
    apply (positive_concavity hT sol poles x).congr
    intro t ht
    simp only [he t ht x]
  obtain ⟨ε, hε, hb⟩ := resolution_uniform hT hj hU hF hc trace means
  refine ⟨ε, hε, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hT, hb] with t ht h
  intro x
  rw [he t ht x]
  exact h (j x)

end MMPCheck
end
