/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProfileIntegral

/-! # Simultaneous mass and energy cutoffs at a proper row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

/-- At a fixed time and finite row cap, make the mass loss and scaled
cutoff energy small together. The support lies inside the actual open locus. -/
def nativeSpatialCutoffContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens M), nativeUniformOpenLog S a T W →
    ∀ s ∈ Ioo a T,
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    ∀ (ν : Measure M) (K : ℝ), IsProbabilityMeasure ν →
      (∀ᵐ x ∂ν, x ∈ (W : Set M)) → ν ≤ ENNReal.ofReal K • μ →
      ∀ δ : ℝ, 0 < δ → ∃ χ : Sc,
        HasCompactSupport χ ∧ tsupport (χ : M → ℝ) ⊆ (W : Set M) ∧
        (∀ x, χ x ∈ Icc 0 1) ∧
        (∀ x ∉ tsupport (χ : M → ℝ), χ x = 0 ∧ mvfderiv II χ x = 0) ∧
        Integrable (fun x => 1 - χ x) ν ∧ (∫ x, 1 - χ x ∂ν) ≤ δ ∧
        Integrable (normGradSqFun g χ) ν ∧ (T - s) * (∫ x, normGradSqFun g χ x ∂ν) ≤ δ

open private energy_under_cap from RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance

/-- Take both limits with the time and the row fixed. The row cap only
affects how far along the exhaustion the selected index must be. -/
theorem native_spatial_cutoff {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSpatialCutoffContract S := by
  intro a T W ho s hs g μ ν K hν hW hcap δ hδ
  have hl : nativeOpenLogSlab S W s 0 := by
    obtain ⟨L, J, hL, hcomp, hΔ⟩ := ho
    refine ⟨L, J, hL, hcomp, ?_⟩
    intro t ht
    have hz := le_antisymm ht.2 ht.1
    rw [hz, sub_zero, add_zero]
    exact hΔ s hs
  obtain ⟨χ, A, _, ha, hx, hχ⟩ := native_open_cut_sequence S W s 0 hl
  let R := (ENNReal.ofReal K).toReal
  have hcost : Tendsto (fun j => (T - s) * (R * A j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ha.const_mul R).const_mul (T - s)
  have hmeas (j) : AEStronglyMeasurable (fun x => 1 - χ j x) ν :=
    (continuous_const.sub (χ j).contMDiff.continuous).aestronglyMeasurable
  have hb (j) : ∀ᵐ x ∂ν, ‖1 - χ j x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    have h := (hχ j).2.2.1 x
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
    exact sub_le_self _ h.1
  have hi : Integrable (fun _ : M => (1 : ℝ)) ν := integrable_const _
  have hm : Tendsto (fun j => ∫ x, 1 - χ j x ∂ν) atTop (𝓝 (∫ _ : M, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence _ hmeas hi hb ?_
    filter_upwards [hW] with x h
    simpa only [sub_self] using (hx x h).const_sub (1 : ℝ)
  rw [integral_zero] at hm
  obtain ⟨j, hj, hk⟩ := ((hm.eventually_lt_const hδ).and (hcost.eventually_lt_const hδ)).exists
  obtain ⟨hc, ht, hu, hg⟩ := hχ j
  obtain ⟨hI, hE⟩ := energy_under_cap g ν hcap (χ j) hc
  refine ⟨χ j, hc, ht, hu, ?_, hi.mono' (hmeas j) (hb j), hj.le, hI, ?_⟩
  · intro x h
    have hz := notMem_tsupport_iff_eventuallyEq.mp h
    refine ⟨hz.self_of_nhds, ?_⟩
    ext v
    change mfderiv II 𝓘(ℝ, ℝ) (χ j) x v = 0
    rw [← inner_gradFun g, gradFun_eq_zero_of_eventuallyEq_zero g hz, map_zero]
    rfl
  · have hgrad := (hg 0 ⟨le_rfl, le_rfl⟩).2.2.2
    rw [sub_zero, add_zero] at hgrad
    exact (mul_le_mul_of_nonneg_left (hE.trans
      (mul_le_mul_of_nonneg_left hgrad ENNReal.toReal_nonneg))
      (sub_nonneg.mpr hs.2.le)).trans hk.le

end DifferentialGeometry.PDE.RicciFlow
end
