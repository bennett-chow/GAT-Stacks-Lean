/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularDomain.CompactSublevel
import DifferentialGeometry.Analysis.Integration.Measure.SublevelVolume
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl

/-! # The same ambient test is an actual smooth Dirichlet test -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Manifold
variable {m : ℕ} {H M : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Restriction to the chosen regular sublevel preserves support strictly in
its manifold interior, rather than merely giving a boundary value of zero. -/
theorem sublevel_test_interior_support (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (ψ : M → ℝ) (hs : tsupport ψ ⊆ {x | f x < a}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    tsupport (fun x : SublevelSpace f a => ψ x.val) ⊆
      (modelWithCornersEuclideanHalfSpace (m + 1)).interior (SublevelSpace f a) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  have hsupport : tsupport (fun x : SublevelSpace f a => ψ x.val) ⊆
      (Subtype.val : SublevelSpace f a → M) ⁻¹' tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).preimage continuous_subtype_val)
    intro x hx
    exact subset_tsupport ψ hx
  intro x hx
  exact (manifoldSublevelEuclidean_isInteriorPoint_iff I f a hf hr x).mpr
    (hs (hsupport hx))

/-- The Dirichlet test is exactly the restriction of the original smooth function. -/
def regularSublevelDirichletTest (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (hc : IsCompact {x | f x ≤ a})
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hs : tsupport ψ ⊆ {x | f x < a}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hc
    SmoothScalarDirichlet (sublevelMetric I g f a hf hr) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hc
  exact { toFun := fun x => ψ x.val
          smooth := hψ.comp (contMDiff_manifoldSublevelEuclideanInclusion I f a hf hr)
          interior_support := sublevel_test_interior_support I f a hf hr ψ hs }

/-- A compactly supported smooth test determines a compact regular domain and
an actual Dirichlet test with the same point values. -/
theorem exists_regular_sublevel_dirichlet_test (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ U) :
    ∃ (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
      (hc : IsCompact {x | f x ≤ a}),
      {x | f x ≤ a} ⊆ U ∧ tsupport ψ ⊆ {x | f x < a} ∧
      letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
      letI := manifoldSublevelEuclidean_isManifold I f a hf hr
      letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hc
      ∃ v : SmoothScalarDirichlet (sublevelMetric I g f a hf hr),
        ∀ x, v.toFun x = ψ x.val := by
  obtain ⟨f, a, hf, _, _, hs, hc, hU', hr⟩ :=
    exists_compact_regular_sublevel (I := I) hcψ hU hsψ
  refine ⟨f, a, hf, hr, hc, hU', hs, regularSublevelDirichletTest I g f a hf hr hc ψ hψ hs, ?_⟩
  intro x
  rfl
end RicciFlow.Geometry.Manifold
