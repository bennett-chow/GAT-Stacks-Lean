/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyYoung
import OriginalEntropyFluxSources

/-! # The compact spatial transfer on the actual row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The transfer needed in the time bisection, with explicit
remainder independent of the trial, scale and good clocks. -/
def nativeEntropySpatialTransferContract (g : SmoothRiemannianMetric II M) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (k : Lp ℝ 2 μ) (ρ χ v : Sc) (q : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) →
    (∀ x, v x = q * Real.log (ρ x)) → HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
    let ν := nativeRowMeasure μ k
    let H := fun x => χ x * nativeEntropyCost g v q x
    let K := nativeEntropyRemainder g ρ χ v q
    Integrable H ν → Integrable K μ →
    ∀ u : Sc,
      let Z := nativeEntropyCost g u q
      let Y := nativeEntropyGradientCost g ρ u q
      Integrable Z ν → Integrable Y ν → ∀ r : ℝ, 0 < r →
        r * (2 * (∫ x, H x ∂ν)) ≤ 2 * r * (∫ x, Z x ∂ν) +
          (∫ x, Y x ∂ν) + r ^ 2 * (∫ x, K x ∂μ)

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

omit [T2Space M] [SigmaCompactSpace M] in
private lemma integrate_transfer (μ : Measure M) (a b c f k : M → ℝ) (r : ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hf : Integrable f μ) (hk : Integrable k μ) (hz : (∫ x, f x ∂μ) = 0)
    (ht : ∀ x, r * (2 * a x) + 4 * r * f x ≤ 2 * r * b x + c x + r ^ 2 * k x) :
    r * (2 * (∫ x, a x ∂μ)) ≤ 2 * r * (∫ x, b x ∂μ) +
      (∫ x, c x ∂μ) + r ^ 2 * (∫ x, k x ∂μ) := by
  have l := (ha.const_mul 2).const_mul r
  have d := hf.const_mul (4 * r)
  have w := hb.const_mul (2 * r)
  have j := hk.const_mul (r ^ 2)
  have h := integral_mono (l.add d) ((w.add hc).add j) ht
  rw [integral_add' l d, integral_add' (w.add hc) j, integral_add' w hc] at h
  simpa only [integral_const_mul, hz, mul_zero, add_zero] using h

/-- Integrate first in physical volume so that the correction
consumes one copy of the weighted discrepancy. -/
theorem native_entropy_spatial_transfer (g : SmoothRiemannianMetric II M) :
    nativeEntropySpatialTransferContract g := by
  unfold nativeEntropySpatialTransferContract
  intro μ k ρ χ v q he hp hv hc hb ν H K hH hK u Z Y hZ hY r hr
  obtain ⟨hf, hz⟩ := native_compact_entropy_flux g ρ χ v (u - v) q hc
  have hw := fisher_reweight μ k he hp
  unfold ν
  rw [(hw H).2, (hw Z).2, (hw Y).2]
  exact integrate_transfer μ _ _ _ _ K r ((hw H).1.mp hH) ((hw Z).1.mp hZ)
    ((hw Y).1.mp hY) hf hK hz (fun x => native_entropy_young g ρ χ v u q hp hv x (hb x) r hr)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_entropy_spatial_transfer))

end DifferentialGeometry.PDE.RicciFlow
end
