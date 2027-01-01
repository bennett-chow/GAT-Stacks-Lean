/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MetricConnectionTimeContinuity
import DifferentialGeometry.Geometry.Connection.Subbundle
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Subbundle

/-! Initial-time closure of covariant invariance for a fixed actual tangent
subspace family. No completeness assumption enters this local connection argument. -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A time-independent tangent subspace family covariantly invariant for every
positive time remains invariant at the initial time of the same smooth metric flow. -/
theorem nativeWorldline_covariantlyInvariant_at_initial_of_fixed_submodules
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T) (K : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (hK : ∀ t ∈ Ioo a b, IsCovariantlyInvariantSubmoduleFamily (LeviCivita (g t)) K) :
    IsCovariantlyInvariantSubmoduleFamily (LeviCivita (g a)) K := by
  intro σ U hU hσ x hx v
  let : NeBot (𝓝[Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
  have hcont := nativeWorldline_LeviCivita_section_continuousOn hg hab hsub σ x v
  have ht := (hcont a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self
  apply (K x).closed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Ioo a b)] with t ht
  exact hK t ht σ U hU hσ x hx v

/-- A fixed smooth rank-one tangent subbundle parallel through positive times
is parallel at the initial time once its positive-time covariant invariance is known. -/
theorem nativeWorldline_parallel_line_at_initial_of_fixed_subbundle
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T)
    (L : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I) (n := ∞))
    (hLrank : L.rank = 1)
    (hL : ∀ t ∈ Ioo a b,
      IsCovariantlyInvariantSubmoduleFamily (LeviCivita (g t)) L.fiber) :
    IsParallelSubmoduleFamily (g a) L.fiber :=
  L.isParallelSubmoduleFamily_of_rank_eq_one (g a) hLrank
    (nativeWorldline_covariantlyInvariant_at_initial_of_fixed_submodules hg hab hsub L.fiber hL)

end RicciFlow.VolumeDichotomy
