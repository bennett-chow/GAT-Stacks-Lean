/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelCorePullback

/-! # Fixed observation cores in a retained closed-kernel sequence -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- Every fixed relatively compact observation core has exact restrictions of
all sufficiently late retained core maps. Kernels and metrics are unchanged,
and both directions of the restricted point map are exposed. -/
theorem eventually_restrict_closed_kernel_cores
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ K : Set M, IsCompact K → ∃ n, ∀ i ≥ n, K ⊆ interior (L i))
    (S : TopologicalSpace.Opens M) (hScompact : IsCompact (closure (S : Set M))) :
    ∃ n, ∀ i ≥ n, ∃ hS : S ≤ (A i).source,
      ∃ (Y : TopologicalSpace.Opens (A i).N) (hY : Y ≤ (A i).target),
        (Y : Set (A i).N) = Subtype.val ''
          ((A i).core '' (Subtype.val ⁻¹' (S : Set M))) ∧
        ∃ d : Diffeomorph I J S Y ∞,
          (∀ x : S, (d x : (A i).N) = ((A i).core ⟨x.val, hS x.property⟩ : (A i).N)) ∧
          (∀ y : Y, (d.symm y : M) =
            ((A i).core.symm ⟨y.val, hY y.property⟩ : M)) ∧
          (∀ t, Diffeomorph.pullbackMetricCross (((A i).metric t).restrictOpen Y) d =
            (g t).restrictOpen S) ∧
          ∀ (x y : S) (s t : ℝ),
            (A i).pullbackKernel x.val t y.val s = (A i).kernel (d x).val t (d y).val s := by
  obtain ⟨n, hn⟩ := hcover (closure (S : Set M)) hScompact
  refine ⟨n, ?_⟩
  intro i hi
  have hS : S ≤ (A i).source := fun x hx =>
    (A i).contains (interior_subset (hn i hi (subset_closure hx)))
  obtain ⟨Y, hY, hYe, d, hd, hinv, hmetric⟩ :=
    RicciFlow.Geometry.Metric.exists_restrict_metric_core g (A i).metric univ
      (A i).source S (A i).target hS (A i).core (fun t _ => (A i).pullback t)
  exact ⟨hS, Y, hY, hYe, d, hd, hinv, fun t => hmetric t (mem_univ t),
    fun x y s t => (A i).pullbackKernel_eq_restricted S Y hS d hd x y s t⟩

end RicciFlow.Analysis.Heat.Evolving
