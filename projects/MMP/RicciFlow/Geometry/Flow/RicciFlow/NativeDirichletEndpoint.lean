/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugatePrefix

/-! # Stability of a terminal square estimate -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [MeasurableSpace X]

/-- Strong convergence of the first path and bounded continuity of the second
suffice to pass an interior squared distance estimate to the endpoint. -/
def nativeSquareEndpointContract (μ : Measure X) : Prop :=
  IsFiniteMeasure μ → ∀ (s c B δ : ℝ) (U V : ℝ → X → ℝ) (z : Lp ℝ 2 μ), s < c →
    (∀ t ∈ Ioo s c, Measurable (U t) ∧ ∀ x, |U t x| ≤ B) →
    (∀ t ∈ Icc s c, Measurable (V t) ∧ ∀ x, |V t x| ≤ B) →
    (∀ x, ContinuousOn (fun t => V t x) (Icc s c)) →
    Tendsto (fun t => ∫ x, (U t x - z x) ^ 2 ∂μ) (𝓝[<] c) (𝓝 0) →
    (∀ t ∈ Ioo s c, (∫ x, (U t x - V t x) ^ 2 ∂μ) ≤ δ) →
    (∫ x, (z x - V c x) ^ 2 ∂μ) ≤ δ


open private path_distance path_continuity from
  RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit

/-- Both limits take place in the same Hilbert space.
The interior estimate survives with its original constant. -/
theorem native_square_endpoint (μ : Measure X) : nativeSquareEndpointContract μ := by
  intro hμ s c B δ U V z hs hU hV hc hz hδ
  have rep (f : X → ℝ) (hf : Measurable f ∧ ∀ x, |f x| ≤ B) :
      ∃ v : Lp ℝ 2 μ, (v : X → ℝ) =ᵐ[μ] f := by
    have h : MemLp f 2 μ := MemLp.of_bound hf.1.aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf.2 x)
    exact ⟨h.toLp f, h.coeFn_toLp⟩
  choose! u hu using fun t ht => rep _ (hU t ht)
  choose! v hv using fun t ht => rep _ (hV t ht)
  have ht : Tendsto u (𝓝[<] c) (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hz
    rw [Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT hs] with t htc
    change Real.sqrt (∫ x, (U t x - z x) ^ 2 ∂μ) = _
    rw [← path_distance (hu t htc) (show (z : X → ℝ) =ᵐ[μ] z from EventuallyEq.rfl),
      Real.sqrt_sq dist_nonneg]
  have hc' := right_mem_Icc.mpr hs.le
  have ht' : Tendsto v (𝓝[<] c) (𝓝 (v c)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hs]
    exact (path_continuity hV hv hc c hc').mono Ioo_subset_Icc_self
  rw [← path_distance (show (z : X → ℝ) =ᵐ[μ] z from EventuallyEq.rfl) (hv c hc')]
  apply le_of_tendsto ((ht.dist ht').pow 2)
  filter_upwards [Ioo_mem_nhdsLT hs] with t htc
  rw [path_distance (hu t htc) (hv t (Ioo_subset_Icc_self htc))]
  exact hδ t htc

end DifferentialGeometry.PDE.RicciFlow
end
