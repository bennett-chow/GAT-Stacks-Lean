/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorRestart

/-! # Sharp slope test at a regular source time -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

/-- The original smooth function is the local approximant. The log
cutoff removes the support restriction with zero limiting cost. -/
def nativeSmoothSlopeContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ s b : ℝ, s < b → slabLogLaplacian S s (b - s) →
    let g := S.family.metric s
    IsFiniteMeasure (riemannianVolumeMeasure I M g) →
    ∀ (f : C^∞⟮I, M; ℝ⟯) (B : ℝ), 0 ≤ B →
      (∀ x, |f x| ≤ B ∧ normGradSqFun g f x ≤ 1) →
      nativeSlopeCore g f (normGradSqFun g f)

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation

/-- Use the original smooth test at each approximation step. The gradient
cost of the log cutoff tends to zero already at the initial slice. -/
theorem native_smooth_slope {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSmoothSlopeContract S := by
  rintro s b hs ⟨L, K, hL, hk, hl⟩ g hμ f B hB hf
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := hμ
  let χ := logCut L
  have hc := logCut_support L hk
  have hb (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have h0 := hl 0 ⟨le_rfl, sub_nonneg.mpr hs.le⟩
  rw [add_zero] at h0
  have hn (x) := normGradSqFun_nonneg g f x
  refine ⟨?_, ae_of_all _ hn, χ, fun j => ⟨hc j, hb j⟩,
    ae_of_all _ (fun x => tendsto_cutoff (-L x)), ?_, ?_⟩
  · refine (integrable_const (1 : ℝ)).mono'
      (normGradSqFun_contMDiff g f.contMDiff).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact (hf x).2
  · have ht : Tendsto (fun j : ℕ => 2 * K / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => integral_nonneg (normGradSqFun_nonneg g (χ j))) ?_
    intro j
    obtain ⟨hi, hu⟩ := lap_cost g L j (hc j) K h0
    exact ((gradient_cost g (χ j) (hc j) (hb j) hi).2).trans hu
  intro ε he
  refine ⟨B, fun _ => f, hB, ae_of_all _ (fun _ => tendsto_const_nhds), ?_⟩
  intro j
  filter_upwards [] with x
  intro _
  exact ⟨(hf x).1, le_mul_of_one_le_left (hn x) (one_le_pow₀ (le_add_of_nonneg_right he.1.le))⟩

end DifferentialGeometry.PDE.RicciFlow
end
