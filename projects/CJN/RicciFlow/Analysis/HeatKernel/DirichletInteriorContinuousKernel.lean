/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.DirichletInteriorRepresentation
import RicciFlow.Analysis.InnerProductSpace.CompactRangeContinuity
import RicciFlow.Analysis.Parabolic.SpectralSemigroupSymmetry
import RicciFlow.Analysis.Parabolic.DirichletHeatCompactness

/-!
# Continuous interior Dirichlet heat kernels

Splitting positive time and using compactness upgrades the weakly continuous
Riesz vectors to norm-continuous vectors. Their Gram kernel is jointly continuous
and symmetric. Its L² rows give the original heat-semigroup integral formula.
The diagonal is nonnegative; positivity away from the diagonal, spatial and
time smoothness, and complete-manifold exhaustion remain separate obligations.
-/

noncomputable section
open Set Filter Topology

open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)
attribute [local instance] Measure.Subtype.measureSpace
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

/-- Interior heat-evaluation vectors vary continuously in L² norm. Their uniform
bound and exact realization follow from splitting time and compact heat evolution. -/
theorem exists_dirichletHeatInteriorContinuousRiesz (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    ∃ k : V → L2, Continuous k ∧
      (∀ u : L2, (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => inner ℝ (k z) u) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖k z‖ ≤ C := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s + s = t := add_halves t
  obtain ⟨p, hpw, hpr, C, hC, hpC⟩ := exists_dirichletHeatInteriorRiesz
    g α hΩ hΩc hΩs hV hVΩ hs
  let S := dirichletHeatSemigroup g s
  let k : V → L2 := fun z => S (p z)
  have hsym (u v : L2) : inner ℝ (S u) v = inner ℝ u (S v) :=
    abstractSpectralSemigroup_inner (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) s u v
  have hcompact : IsCompactOperator S.toLinearMap :=
    dirichletHeatSemigroup_isCompactOperator g hs
  obtain ⟨K, hK, hSK⟩ := hcompact.image_closedBall_subset_compact C
  have hkK (z : V) : k z ∈ K :=
    hSK ⟨p z, by simpa using hpC z, rfl⟩
  have hkw (u : L2) : Continuous (fun z => inner ℝ (k z) u) := by
    simp_rw [show ∀ z, inner ℝ (k z) u = inner ℝ (p z) (S u) from fun z => hsym (p z) u]
    exact hpw (S u)
  refine ⟨k, InnerProductSpace.continuous_of_compact_range_inner k hK hkK hkw, ?_, C, hC, ?_⟩
  · intro u
    have hsem : dirichletHeatSemigroup g t u = S (S u) := by
      rw [← hst, (dirichletHeatSemigroup g).apply_add s s hs.le hs.le]
      rfl
    rw [hsem]
    simpa only [k, hsym] using hpr (S u)
  · intro z
    exact ((dirichletHeatSemigroup g).norm_apply_le hs.le (p z)).trans (hpC z)

/-- A positive-time Dirichlet heat operator has a jointly continuous symmetric
kernel on each precompact interior chart region. The global L² row vectors
represent the same semigroup and restrict almost everywhere to these local rows. -/
theorem exists_dirichletHeatInteriorContinuousKernel (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    ∃ (K : V × V → ℝ) (q : V → L2), Continuous K ∧ Continuous q ∧
      (∀ z w, K (z, w) = K (w, z)) ∧
      (∀ z, 0 ≤ K (z, z)) ∧
      (∀ z, (fun w : V => q z
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm w))) =ᵐ[volume]
          fun w => K (z, w)) ∧
      (∀ u : L2, (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => ∫ y, q z y * u y ∂(riemannianVolumeMeasure I_hs M g)) := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s + s = t := add_halves t
  obtain ⟨p, hpc, hpr, _⟩ := exists_dirichletHeatInteriorContinuousRiesz
    g α hΩ hΩc hΩs hV hVΩ hs
  let S := dirichletHeatSemigroup g s
  let K : V × V → ℝ := fun zw => inner ℝ (p zw.1) (p zw.2)
  let q : V → L2 := fun z => S (p z)
  have hsym (u v : L2) : inner ℝ (S u) v = inner ℝ u (S v) :=
    abstractSpectralSemigroup_inner (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) s u v
  refine ⟨K, q, (hpc.comp continuous_fst).inner (hpc.comp continuous_snd),
    S.continuous.comp hpc, ?_, ?_, ?_, ?_⟩
  · intro z w
    exact real_inner_comm _ _
  · intro z
    exact real_inner_self_nonneg
  · intro z
    simpa only [K, real_inner_comm] using hpr (p z)
  · intro u
    have hsem : dirichletHeatSemigroup g t u = S (S u) := by
      rw [← hst, (dirichletHeatSemigroup g).apply_add s s hs.le hs.le]
      rfl
    rw [hsem]
    have hpair : (fun z : V => S (S u)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => inner ℝ (q z) u := by
      simpa only [q, hsym] using hpr (S u)
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hpair

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
