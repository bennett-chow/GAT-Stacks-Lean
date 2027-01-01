/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallParabolicMeasurable
import RicciFlow.VolumeDichotomy.ClosedMovingBallSourceRegions

/-! # The fixed-slice moment from Bamler III and capture on a closed approximating flow -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- The genuine parabolic ball at the image of the chosen minimum, using the same charts
and closed kernels as the curvature integral. -/
def closedComparisonMomentRegion
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (p : M)
    (n j : ℕ) (R : ℝ≥0) (s : ℝ) : Set N :=
  let _ : CompactSpace N := ⟨W.source.closed⟩
  let i := (W.tail n).offset + j
  let K := rescaledKernel (Module.finrank ℝ E) W.source.interiorKernel
    (W.source.scale i) (W.source.time i)
  closedMomentParabolicSlice (W.closedComparisonMetric n j) K R (W.commonMaps i p) s

/-- Capture at one radius factor, chosen before all scales and times. Each interior
point of each ordinary model ball must eventually enter the actual source transport ball. -/
def ClosedMomentParabolicCaptureStatement
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (p : M) (L : ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q →
    let n := backwardMovingBallSourceDepth (max 1 (2*L^2)) q
    ∀ s ∈ Icc (1-q) 0, ∀ x ∈ riemannianBallOf (scalarCanonicalMetric hn s) p (Real.sqrt q),
      ∀ᶠ j in atTop, W.commonMaps ((W.tail n).offset + j) x ∈
        W.closedComparisonMomentRegion p n j (Real.toNNReal (L*Real.sqrt q)) s

/-- The original single-slice curvature moment, with only the published compact-flow
estimate and geometric capture as inputs beyond the classical witness and its minimum. -/
theorem liWangBallMoment_of_closed_parabolic_capture
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hBamler : BamlerPastCurvatureMomentStatement E N)
    {L : ℝ} (hL : 1 ≤ L) (hcap : W.ClosedMomentParabolicCaptureStatement p L) :
    LiWangBallMomentStatement g f := by
  classical
  let _ : CompactSpace N := ⟨W.source.closed⟩
  apply liWangBallMoment_of_backward_integral_bound hn W.source.dimension p hp
  intro ε hε hε1
  obtain ⟨C,hC,hest⟩ := W.source.eventual_rescaled_parabolic_ball_moment hBamler hL hε hε1
  obtain ⟨_,_,hdata⟩ := W.source.eventual_rescaled_moving_ball_data
  refine ⟨C,?_⟩
  intro q hq
  let B := max 1 (2*L^2)
  let n := backwardMovingBallSourceDepth B q
  let i (j : ℕ) := (W.tail n).offset + j
  let G := W.closedComparisonMetric n
  let R := Real.toNNReal (L*Real.sqrt q)
  let P := fun j => W.closedComparisonMomentRegion p n j R
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hR : (R:ℝ) = L*Real.sqrt q := Real.coe_toNNReal _ (by positivity)
  have hRpos : 0 < (R:ℝ) := hR ▸ mul_pos hLpos (Real.sqrt_pos.mpr hqpos)
  have hsub : Icc (1-q) 0 ⊆ Icc (-(R:ℝ)^2) 0 := by
    apply Icc_subset_Icc _ le_rfl
    rw [hR,mul_pow,Real.sq_sqrt hqpos.le]
    have hl : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
    nlinarith only [mul_le_mul_of_nonneg_right hl hqpos.le]
  have hi : Tendsto i atTop atTop := by
    simpa only [i,Nat.add_comm] using tendsto_add_atTop_nat (W.tail n).offset
  have hflow : ∀ᶠ j in atTop, IsRicciFlowOn (G j) (Icc (-2*(R:ℝ)^2) 0) := by
    filter_upwards [hi.eventually (hdata R hRpos)] with j hj using hj.1
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hflow
  let U (j : ℕ) (s : ℝ) := if j₀ ≤ j then P j s else ∅
  have hU (j : ℕ) (s : ℝ) : MeasurableSet (U j s) := by
    by_cases hj : j₀ ≤ j
    · simpa only [U,ite_eq_left hj,P,closedComparisonMomentRegion] using
        measurableSet_closedMomentParabolicSlice (G j) _ R (W.commonMaps (i j) p) s
    · simp only [U,ite_eq_right hj,MeasurableSet.empty]
  apply W.backwardMovingBall_integral_le_of_closed_source_regions W.source.dimension p hp hε hε1
    (le_max_left 1 (2*L^2)) hq (D := C*q^(1+ε)) (by positivity) U hU
  · intro s hs x hx
    filter_upwards [hcap q hq s hs x hx,eventually_ge_atTop j₀] with j hj hk
    simpa only [U,ite_eq_left hk] using hj
  · intro j
    by_cases hj : j₀ ≤ j
    · simp only [U,ite_eq_left hj]
      exact (aemeasurable_closedMomentParabolicMass (G j) _ R (W.commonMaps (i j) p)
        (show ε ≤ 2 by linarith) (hj₀ j hj)).mono_measure (Measure.restrict_mono hsub le_rfl)
    · simp only [U,ite_eq_right hj,comparisonSetCurvatureMass,Measure.restrict_empty,
        lintegral_zero_measure]
      exact aemeasurable_const
  · apply Filter.Eventually.frequently
    filter_upwards [hi.eventually (hest q hq),eventually_ge_atTop j₀] with j hj hk
    have heq : W.closedComparisonMetric n j =
        rescaledMetricFamily W.source.flow.family.metric (W.source.scale (i j))
          (W.source.scale_pos (i j)) (W.source.time (i j)) := by funext t; rfl
    have hnative := hj (W.commonMaps (i j) p)
    rw [← heq] at hnative
    simpa only [U,ite_eq_left hk,P,closedComparisonMomentRegion] using hnative

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
