import DifferentialGeometry.Geometry.Metric.BundleAlternating
/-!
# Alternating-model instances (Route Z compatibility shim)

Pro-owned. This module supplies the three instances that Ayush's DG dependency repair
`scripts/dependency_repairs/alternating-metric-model-instances.patch` (Ayush commit 31f72a6dd) would add to
`DifferentialGeometry.Geometry.Metric.BundleAlternating`, so that his three modules
`IndexTheory.Geometry.MetricFormPairingParameter`, `IndexTheory.Analysis.TimeDependentFormL2` and
`IndexTheory.Analysis.TwoFormHeatKernelSpectral` compile against the pristine DG pin
(Route Z, chosen by Bennett Chow on 2026-10-23).

* `alternatingModelFiniteDimensional` is Prop-valued (`FiniteDimensional`), proved from Mathlib's
  elementary covector basis; it adds no data.
* `alternatingModelDualNorm` and `alternatingModelDualSpace` are `inferInstance` shortcuts to Mathlib's
  own norm instances on the dual space.

Removal condition: delete this module, together with the import bundles
`IndexTheory.Compat.MetricFormPairingWithModelInstances` and
`IndexTheory.Compat.TwoFormHeatKernelWithModelInstances` (and restore the two rewritten import lines),
once Ayush's modules declare these instances themselves or DG upstream provides them.
-/
noncomputable section
namespace IndexTheory.Compat
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
instance alternatingModelFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ F)).finiteDimensional_of_finite
instance alternatingModelDualNorm (k : ℕ) :
    NormedAddCommGroup ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance
instance alternatingModelDualSpace (k : ℕ) :
    NormedSpace ℝ ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance
end IndexTheory.Compat
end
