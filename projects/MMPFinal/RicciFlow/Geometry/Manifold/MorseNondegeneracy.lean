/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Morse.Naturality

/-! # Morse nondegeneracy from an actual Hessian in a fixed chart

The chart may be centered away from the point under consideration. Its actual
second derivative and actual scalar criticality imply the existing intrinsic
Morse nondegeneracy predicate. The supplied Hessian is neither an arbitrary
bilinear form nor a conclusion about a normal form.
-/

open Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I 2 M]

/-- Exact adapter from the actual Hessian in any fixed chart to Morse nondegeneracy. -/
theorem isNondegenerateCriticalPointAt_of_fixed_chart_hessian_injective {f : M → ℝ} {p x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hx : x ∈ (extChartAt I p).source)
    (hcrit : mfderiv I 𝓘(ℝ, ℝ) f x = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm))
      (extChartAt I p x))) :
    IsNondegenerateCriticalPointAt I f x := by
  let : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hxt := (extChartAt I p).map_source hx
  have hs : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I p).symm (extChartAt I p x) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hxt)
  have hf' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f ((extChartAt I p).symm (extChartAt I p x)) := by
    simpa only [(extChartAt I p).left_inv hx] using hf
  have hF : ContDiffAt ℝ 2 (f ∘ (extChartAt I p).symm) (extChartAt I p x) :=
    contMDiffAt_iff_contDiffAt.mp (hf'.comp _ hs)
  have hc := (isCriticalPointAt_iff_fixed_chart
    (hf.mdifferentiableAt (by norm_num)) hx).mp hcrit
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ (extChartAt I p).symm)
    (extChartAt I p x) = 0 at hc
  rw [mfderiv_eq_fderiv] at hc
  have hc' : fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p x) = 0 := by
    ext v
    have hv := congrArg (fun A =>
      NormedSpace.fromTangentSpace ((f ∘ (extChartAt I p).symm) (extChartAt I p x))
        (A ((NormedSpace.fromTangentSpace (extChartAt I p x)).symm v))) hc
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, zero_apply, map_zero] using hv
  apply (isNondegenerateCriticalPointAt_iff_fixed_chart hf hx).mpr
  apply (isNondegenerateCriticalPointAt_model_iff hF).mpr
  exact ⟨hc', hinj⟩

end DifferentialGeometry.Topology.Morse
