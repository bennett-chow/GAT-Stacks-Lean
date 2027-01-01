/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.AllPrefixScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalTriangularSingularScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination

/-!
# Triangular invariance of the geometric singular scale

Positive lower triangular coordinate changes multiply the norm of each
differential prefix by its positive leading principal determinant. The
Laplacian variation and its weight acquire precisely the same factor.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A constant row combination of a smooth harmonic map stays smooth harmonic
on the same neighborhood, including for rectangular or singular row changes. -/
theorem IsSmoothHarmonicMapNear.matrix_rows {K : Set M} (hu : IsSmoothHarmonicMapNear g u K)
    {l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ) :
    IsSmoothHarmonicMapNear g (fun a y => ∑ b, A a b * u b y) K := by
  obtain ⟨U, hU, hK, hs, hΔ⟩ := hu
  have ht (a : Fin l) := contMDiffOn_harmonic_combination g u hU hs hΔ (A a)
  exact ⟨U, hU, hK, fun a => (ht a).1, fun a => (ht a).2⟩

variable [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual positive-degree singular scale of a smooth harmonic tuple is invariant
under a positive lower triangular transformation at fixed metric, center and cap. -/
theorem harmonicMapSingularScale_matrix_rows (x : M) (δ R : ℝ)
    (hc : IsCompact (closure (riemannianBallOf g x R)))
    (hu : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R)))
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsLowerTriangular) (hpos : ∀ a, 0 < A a a) :
    harmonicMapSingularScale g (fun a y => ∑ b, A a b * u b y) x δ R hc (hu.matrix_rows A) =
      harmonicMapSingularScale g u x δ R hc hu := by
  let ball := riemannianBallOf g x
  let v := fun a y => ∑ b, A a b * u b y
  have hU (r : ℝ) : IsOpen (ball r) := isOpen_lt (continuous_riemannianEDist _ _) continuous_const
  have hv : IsSmoothHarmonicMapNear g v (closure (ball R)) := hu.matrix_rows A
  have hσ (ℓ : Fin (k + 1)) := hu.exists_prefixLaplacian (hU R) hc ℓ
  have hτ (ℓ : Fin (k + 1)) := hv.exists_prefixLaplacian (hU R) hc ℓ
  let σ ℓ := (hσ ℓ).choose
  let τ ℓ := (hτ ℓ).choose
  have hd (a : Fin k) : MDifferentiableOn I 𝓘(ℝ, ℝ) (u a) (ball R) := by
    obtain ⟨U, _, hsub, hsm, _⟩ := hu
    exact ((hsm a).mdifferentiableOn (by simp)).mono (subset_closure.trans hsub)
  rw [harmonicMapSingularScale_eq_of_all_prefix_tests g v x δ R hc hv τ
    (fun ℓ => (hτ ℓ).choose_spec.test),
    harmonicMapSingularScale_eq_of_all_prefix_tests g u x δ R hc hu σ
      (fun ℓ => (hσ ℓ).choose_spec.test)]
  apply variationSingularScale_original_prefixes_eq_of_positive_lowerTriangular
    g u A hA hpos (hU R) hd σ τ (fun ℓ => (hσ ℓ).choose_spec.test)
    (fun ℓ => (hτ ℓ).choose_spec.test) ball δ R
  intro r _ hr
  exact ⟨(hU r).measurableSet, riemannianBallOf_mono g x hr.le⟩

end DifferentialGeometry
