/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorContinuity
import RicciFlow.Geometry.Manifold.FiniteScalarObservation
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity

/-! # Continuity of the actual Laplacian on intrinsic C2 inputs -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection FiniteCovariantComponents
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Evaluation is jointly continuous for the original finite intrinsic norm
and the original manifold topology. -/
theorem continuous_intrinsic_scalar_eval (q : SmoothRiemannianMetric I M) (m : ℕ) :
    Continuous (fun p : IntrinsicScalarSpace q m × M => p.1 p.2) := by
  obtain ⟨S, K, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  apply continuous_uncurry_of_finiteChartObservation K hc m
    (fun f : IntrinsicScalarSpace q m => (f : M → ℝ))
    (IntrinsicScalarSpace.contMDiff q m)
  exact (finiteObservationCLM q m K hc).continuous.congr
    (fun f => finiteObservationCLM_apply q m K hc f)

/-- The actual canonical Laplacian is jointly continuous in a C2 input
with its intrinsic C2 norm and in the original spatial point. -/
theorem continuous_intrinsic_laplacian_eval (q : SmoothRiemannianMetric I M) :
    Continuous (fun p : IntrinsicScalarSpace q 2 × M =>
      laplacian (LeviCivita q) q p.1 p.2) := by
  obtain ⟨S, K, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  let P := IntrinsicScalarSpace q 2
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, q.inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    q.contMDiff.comp contMDiff_snd
  have hφ (f : P) : ContMDiff I 𝓘(ℝ, ℝ) (0 + 2 : ℕ) (f : M → ℝ) :=
    IntrinsicScalarSpace.contMDiff q 2 f
  have hobs : Continuous (fun f : P => finiteChartJetObservation K (0 + 2) f (hφ f)) := by
    exact (finiteObservationCLM q 2 K hc).continuous.congr
      (fun f => finiteObservationCLM_apply q 2 K hc f)
  obtain ⟨hA, hAc⟩ := continuousOn_scalarGenerator_observation (fun _ : ℝ => q)
    (fun _ _ => 0) (J := {0}) isCompact_singleton (convex_singleton 0)
    hg.contMDiffOn contMDiffOn_const K 0 univ (fun f : P => (f : M → ℝ)) hφ hobs.continuousOn
  have he (f : P) : laplacianSubPotential q (fun _ => 0) f =
      laplacian (LeviCivita q) q f := by
    funext x
    simp only [laplacianSubPotential, zero_mul, sub_zero]
  have hA' (f : P) : ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (laplacian (LeviCivita q) q f) := by
    exact (hA f 0 (mem_singleton 0)).congr (fun x => congrFun (he f).symm x)
  have hAc' : Continuous (fun f : P =>
      finiteChartJetObservation K 0 (laplacian (LeviCivita q) q f) (hA' f)) := by
    have hh := hAc.comp_continuous
      ((continuous_const (y := (0 : ℝ))).prodMk (continuous_id (X := P)))
      (fun f => ⟨mem_singleton 0, mem_univ f⟩)
    apply hh.congr
    intro f
    dsimp only [Function.comp_apply, id_eq]
    rw [finiteChartJetFamily_eq K 0 {0} _ (hA f) (mem_singleton 0)
      (hA f 0 (mem_singleton 0))]
    exact finiteChartJetObservation_congr K 0 _ (hA' f) (he f)
  exact continuous_uncurry_of_finiteChartObservation K hc 0
    (fun f : P => laplacian (LeviCivita q) q f) hA' hAc'

end RicciFlow.Geometry.Operator
