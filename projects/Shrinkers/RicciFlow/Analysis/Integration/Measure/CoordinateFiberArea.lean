/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberAreaContinuous

/-! # Weighted coordinate-fiber area on a compact regular support

The smooth-weight API follows from the general continuous-weight area formula.
That shared proof constructs a finite partition and derives integrability before
exchanging finite sums and integrals. This proves the corrected global weighted area step in
Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`, after `eq_nab_w_bound`
and in `Cl_m_12`, retaining the actual gradient-Gram Jacobian.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  MeasureTheory Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral of the full-fiber sum of a signed smooth compactly supported
weight equals its Jacobian-weighted full-preimage integral, provided the actual
coordinate map is a local diffeomorphism on the weight's closed support. -/
theorem integral_finsum_coordinate_fiber_eq_of_isLocalDiffeomorphOn
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hwc : HasCompactSupport w)
    (hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) (tsupport w))
    {B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hB : MeasurableSet B) :
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, w q) ∂volume) =
      ∫ q in Y ⁻¹' B, w q * Real.sqrt (G q).det
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  exact integral_finsum_coordinate_fiber_eq_of_continuous g y hy w hw.continuous hwc hloc hB

end DifferentialGeometry.Integral.Measure
