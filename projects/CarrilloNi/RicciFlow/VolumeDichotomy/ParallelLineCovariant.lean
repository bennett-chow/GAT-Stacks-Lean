/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Subbundle

/-! Parallel rank-one tangent subbundles are covariantly invariant. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The transport definition of a parallel line implies the native local
covariant-invariance definition, on the original manifold and without a global orientation. -/
theorem parallel_rankOne_covariantlyInvariant
    (g : SmoothRiemannianMetric I M)
    (L : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I) (n := ∞))
    (hLrank : L.rank = 1) (hL : IsParallelSubmoduleFamily g L.fiber) :
    IsCovariantlyInvariantSubmoduleFamily (LeviCivita g) L.fiber := by
  intro σ U hU hσ x hx v
  obtain ⟨V,e,hV,hxV,he_mem,he_unit,he_parallel⟩ :=
    L.exists_local_parallel_unit_section_of_rank_eq_one g hLrank hL x
  let f : M → ℝ := fun y => g.inner y (e y) (σ y)
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt g
      e.contMDiff.contMDiffAt σ.contMDiff.contMDiffAt le_rfl).mdifferentiableAt (by simp)
  have heq : (fun y => σ y) =ᶠ[𝓝 x] fun y => f y • e y := by
    filter_upwards [hU.mem_nhds hx,hV.mem_nhds hxV] with y hyU hyV
    have hne : e y ≠ 0 := by
      intro hz
      have hh := he_unit y hyV
      simp [hz] at hh
    have hdim : Module.finrank ℝ (L.fiber y) = 1 := by rw [L.finrank_fiber,hLrank]
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim (he_mem y hyV) hne
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hσ y hyU)
    have hfc : f y = c := by
      dsimp only [f]
      rw [← hc,map_smul,smul_eq_mul,he_unit y hyV,mul_one]
    rw [hfc,hc]
  have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    σ.mdifferentiableAt (hf.smul_section e.mdifferentiableAt) univ_mem heq
  have hleib := (LeviCivita g).isCovariantDerivativeOnUniv.leibniz
    (σ := fun y => e y) (g := f) e.mdifferentiableAt hf
  have heval := congrArg (fun D => D v) hcov
  rw [heval,hleib]
  simpa only [add_apply,smul_apply,he_parallel x hxV v,smul_zero,zero_add,
    ContinuousLinearMap.smulRight_apply] using (L.fiber x).smul_mem
      (mvfderiv I f x v) (he_mem x hxV)

end RicciFlow.VolumeDichotomy
