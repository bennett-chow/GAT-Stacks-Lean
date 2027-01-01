/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceWindow

/-! # Pointed estimates at the physical rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Transfer a proper normalized variance estimate to the same completed
family. The three tests are bounded continuous at this stage. -/
def nativePointedLimitContract (μ : Measure U) {G X : Type*} [MetricSpace X] (i : G → X) : Prop :=
  DenseRange i → ∀ (s T K : ℝ) (F : G → (U →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ),
    s < T → nativeHeatRowFamily μ i K (T - s) F k →
    ∀ P : ℝ → G → (U →ᵇ ℝ) → ℝ,
      (∀ x f, Tendsto (fun b => P b x f) (𝓝[<] T) (𝓝 (F x f))) →
      ∀ h w : U →ᵇ ℝ, (∀ b ∈ Ioo s T, ∀ x,
        (P b x (h * h) - P b x h ^ 2) / (2 * (b - s)) ≤ P b x w) →
        ∀ z, let ν := nativeRowMeasure μ (k z)
             ((∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2) / (2 * (T - s)) ≤ ∫ x, w x ∂ν

omit [BorelSpace U] in
/-- Only after taking the fixed-source limit is density of regular
vertices used. All three evaluations are continuous in the pole. -/
theorem native_pointed_limit (μ : Measure U) [IsFiniteMeasure μ] {G X : Type*}
    [MetricSpace X] (i : G → X) : nativePointedLimitContract μ i := by
  intro hi s T K F k hs hk P ht h w hb
  have hq : Tendsto (fun b => 2 * (b - s)) (𝓝[<] T) (𝓝 (2 * (T - s))) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const s).const_mul 2
  have hp := mul_pos two_pos (sub_pos.mpr hs)
  have he (z : X) (a : U →ᵇ ℝ) :
      (∫ x, a x ∂nativeRowMeasure μ (k z)) = nativeRowEval μ k a z :=
    (native_row_measure μ i K (T - s) F k hk z).2.2.2.1 a
  have hm (a : U →ᵇ ℝ) (x : G) : nativeRowEval μ k a (i x) = F x a := (hk.2.1 a).2.1 x
  have hc (a : U →ᵇ ℝ) : Continuous (nativeRowEval μ k a) := (hk.2.1 a).1
  intro z
  dsimp only
  have hsquare : (∫ x, h x ^ 2 ∂nativeRowMeasure μ (k z)) = nativeRowEval μ k (h * h) z := by
    simp_rw [sq]
    exact he z (h * h)
  rw [hsquare, he, he]
  refine hi.induction_on z ?_ ?_
  · exact isClosed_le (((hc (h * h)).sub ((hc h).pow 2)).div_const _) (hc w)
  intro x
  rw [hm, hm, show nativeRowEval μ k ((h : U → ℝ) * h) (i x) = _ from hm (h * h) x]
  apply le_of_tendsto_of_tendsto (((ht x (h * h)).sub ((ht x h).pow 2)).div hq hp.ne') (ht x w)
  filter_upwards [Ioo_mem_nhdsLT hs] with b had
  exact hb b had x

end DifferentialGeometry.PDE.RicciFlow
end
