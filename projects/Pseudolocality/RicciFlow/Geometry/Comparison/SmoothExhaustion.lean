/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ClosedSlabSmoothExhaustion
import RicciFlow.Geometry.Metric.Exhaustion.SectionalCurvature
import RicciFlow.Geometry.Operator.UniformProperCutoffFamily

/-! # Complete smooth exhaustion and the full closed-slab cutoff contract

The static bounded-sectional-curvature producer is
`RicciFlow.Geometry.Metric.exists_complete_smooth_distance_exhaustion_of_sectional_bound`.
The theorem below retains one constructed exhaustion for every time and every
fixed smooth profile, with all real radii at least one.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Comparison
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The full smooth-exhaustion contract: one smooth proper distance exhaustion
with uniform two-sided derivative bounds on the closed slab, and every fixed
smooth cutoff profile gives compact cutoffs with uniform inverse-radius bounds.
No injectivity radius, noncollapse, heat kernel, or additional time collar is assumed. -/
theorem exists_complete_smooth_exhaustion_and_cutoffs
    {g : ℝ → SmoothRiemannianMetric I M} {a b B R : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a < b)
    (hcomplete : RiemannianMetricComplete (g a)) (hR : 0 ≤ R)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M, normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ B)
    (hNR : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (normSq0S (g t) x 3 (metricNablaRic (g t) x)) ≤ R)
    (p : M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 + (riemannianEDistOf (g a) p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf (g a) p x).toReal) ∧
      (∀ t ∈ Icc a b, ∀ x : M,
        Real.sqrt ((g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x)) ≤ C ∧
        (∀ v : TangentSpace I x, |hessFun (g t) ρ x v v| ≤ C * (g t).inner x v v) ∧
        |laplacian (LeviCivita (g t)) (g t) ρ x| ≤ C) ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
        (∀ s, 0 ≤ s → η s ∈ Icc (0 : ℝ) 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, η s = 1) → (∀ s, 2 ≤ s → η s = 0) →
        ∃ D : ℝ, 0 ≤ D ∧
          let χ := fun A : ℝ => fun x : M => η (ρ x / A)
          (∀ A, 1 ≤ A → ContMDiff I 𝓘(ℝ) ∞ (χ A) ∧ HasCompactSupport (χ A) ∧
            (∀ x, χ A x ∈ Icc (0 : ℝ) 1) ∧
            tsupport (χ A) ⊆ ρ ⁻¹' Icc (1 : ℝ) (2 * A) ∧
            ∀ t ∈ Icc a b, ∀ x : M,
              Real.sqrt ((g t).inner x (gradientFun (g t) (χ A) x)
                (gradientFun (g t) (χ A) x)) +
              |laplacian (LeviCivita (g t)) (g t) (χ A) x| ≤ D / A) ∧
          (∀ K : Set M, IsCompact K → ∀ᶠ A in atTop, EqOn (χ A) (fun _ => 1) K) ∧
          (∀ x, Tendsto (fun A => χ A x) atTop (𝓝 1)) := by
  obtain ⟨C, hC, ρ, hρ, hproper, hdist, hb⟩ :=
    hg.exists_smooth_exhaustion_on_closed_slab hab hcomplete hR hRm hNR p
  refine ⟨C, hC, ρ, hρ, hproper, hdist, hb, ?_⟩
  intro η hη hη₀₁ hη₁ hη₀
  apply uniform_proper_smooth_cutoff_family g (Icc a b) hρ hproper
    (fun x => (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hdist x).1)
    (zero_le_one.trans hC) (fun t ht x => ⟨(hb t ht x).1, (hb t ht x).2.2⟩)
    hη hη₀₁ hη₁ hη₀

end RicciFlow.Geometry.Comparison
