/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallRescaledSource
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartMass
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall

/-! # Applying the closed-flow curvature estimate at the required pole and scale

Bamler III, arXiv:2009.03243v2, Theorem 2.28 (Thm_int_curv_bounds_RF_intro).
Only the backward curvature integral for 0 < ε < 1 in dimension four is used.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual spatial slice of the transport ball on the history [-2R²,0].
The definition gives the empty set if the supplied density fails to be a kernel on this slab. -/
def closedMomentParabolicSlice [CompactSpace M]
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (R : ℝ≥0) (p : M) (s : ℝ) : Set M :=
  {x | ∃ hK : IsEvolvingHeatKernel G (-2*(R:ℝ)^2) 0 K,
    (x,s) ∈ kernelParabolicBall hK (p,0) R}

/-- The exact past-half specialization of the published compact-flow estimate.
The uniform constant precedes the flow, true kernel, positive radius, and pole. -/
def BamlerPastCurvatureMomentStatement (E M : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M] : Prop :=
  ∀ [CompactSpace M], Module.finrank ℝ E = 4 → ∀ Y ε : ℝ, 0 ≤ Y → 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M),
      ∀ R : ℝ≥0, 0 < R → IsRicciFlowOn G (Icc (-2*(R:ℝ)^2) 0) →
      IsEvolvingHeatKernel G (-2*(R:ℝ)^2) 0 K → ∀ x : M,
        -Y ≤ pointedNashEntropy G K (-(R:ℝ)^2) 0 x →
      (∫⁻ s in Icc (-(R:ℝ)^2) 0,
        comparisonSetCurvatureMass (G s) (closedMomentParabolicSlice G K R x s) ε) ≤
        ENNReal.ofReal (C*(R:ℝ)^(2+2*ε))

namespace ClosedBlowupSource

/-- On the very same rescaled closed metrics and kernels, Theorem 2.28 supplies the
q^(1+ε) bound for every sufficiently late source row, at every pole. -/
theorem eventual_rescaled_parabolic_ball_moment
    (B : ClosedBlowupSource (E := E) (N := M)) (hB : BamlerPastCurvatureMomentStatement E M)
    {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε < 1) :
    let _ : CompactSpace M := ⟨B.closed⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 ≤ q → ∀ᶠ i in atTop, ∀ p : M,
      let G := rescaledMetricFamily B.flow.family.metric (B.scale i) (B.scale_pos i) (B.time i)
      let K := rescaledKernel (Module.finrank ℝ E) B.interiorKernel (B.scale i) (B.time i)
      let R := Real.toNNReal (L*Real.sqrt q)
      (∫⁻ s in Icc (1-q) 0, comparisonSetCurvatureMass (G s)
        (closedMomentParabolicSlice G K R p s) ε) ≤ ENNReal.ofReal (C*q^(1+ε)) := by
  let _ : CompactSpace M := ⟨B.closed⟩
  obtain ⟨Y,hY,hrows⟩ := B.eventual_rescaled_moving_ball_data
  obtain ⟨C,hC,hbound⟩ := hB B.dimension Y ε hY hε hε1
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  refine ⟨C*L^(2+2*ε),by positivity,?_⟩
  intro q hq
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let R := Real.toNNReal (L*Real.sqrt q)
  have hRcoe : (R:ℝ) = L*Real.sqrt q := Real.coe_toNNReal _ (by positivity)
  have hR : 0 < (R:ℝ) := hRcoe ▸ mul_pos hLpos (Real.sqrt_pos.mpr hqpos)
  filter_upwards [hrows R hR] with i hi
  intro p G K
  have hb := hbound G K R hR hi.1 hi.2.1 p (hi.2.2 p)
  have hsub : Icc (1-q) 0 ⊆ Icc (-(R:ℝ)^2) 0 := by
    apply Icc_subset_Icc _ le_rfl
    rw [hRcoe,mul_pow,Real.sq_sqrt hqpos.le]
    have hl : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
    nlinarith only [mul_le_mul_of_nonneg_right hl hqpos.le]
  apply (lintegral_mono_set hsub).trans (hb.trans _)
  have hp : (R:ℝ)^(2+2*ε) = L^(2+2*ε)*q^(1+ε) := by
    rw [hRcoe,Real.mul_rpow hLpos.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
      ← Real.rpow_mul hqpos.le]
    congr 2; ring
  rw [hp,mul_assoc]

end ClosedBlowupSource
end RicciFlow.VolumeDichotomy
