/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallMomentConclusion
import RicciFlow.VolumeDichotomy.ClosedMovingBallInteriorPoint
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportDyadic

/-! # From the local dyadic Ricci estimates to the original fixed-slice moment -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [ConnectedSpace N] in
/-- Uniform normalized strip bounds on the true source metrics, with the spatial ball
taken at the later endpoint. A common late chart works for all strips at each fixed scale. -/
def ClosedMomentDyadicRicciStatement
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (p : M) (α K₀ : ℝ) : Prop :=
  ∀ B q : ℝ, 2 ≤ B → 1 ≤ q →
    let n := backwardMovingBallSourceDepth B q
    ∀ᶠ j in atTop, ∀ k : ℕ, (2:ℝ)^k ≤ q →
      ∀ s ∈ Icc (closedMovingBallStripTime (k+1)) (closedMovingBallStripTime k), ∀ y : N,
      y ∈ riemannianBallOf (W.closedComparisonMetric n j (closedMovingBallStripTime k))
        (W.commonMaps ((W.tail n).offset+j) p) (α*closedMovingBallStripRadius k) →
      let G := W.closedComparisonMetric n j s
      Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ K₀/(closedMovingBallStripRadius k)^2

/-- Same witness, chart indices, kernel and comparison radius throughout. The
radius factor depends only on the two constants in the local Ricci estimate. -/
theorem closedMomentParabolicCapture_of_dyadic_ricci
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (p : M)
    {α K₀ : ℝ} (hα : 0 < α) (hK : 0 ≤ K₀) (hRic : W.ClosedMomentDyadicRicciStatement p α K₀) :
    ∃ L : ℝ, 2 ≤ L ∧ W.ClosedMomentParabolicCaptureStatement p L := by
  let _ : CompactSpace N := ⟨W.source.closed⟩
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let L := max 2 (8*localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1+2)
  have hL : 2 ≤ L := le_max_left _ _
  have hm : 8*localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1+1 < L := by
    linarith only [show 8*localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1+2 ≤ L from
      le_max_right _ _]
  refine ⟨L,hL,?_⟩
  intro q hq n s hs x hx
  let B := max 1 (2*L^2)
  have hB : 2 ≤ B := (show 2 ≤ 2*L^2 by nlinarith [sq_nonneg (L-2)]).trans (le_max_right _ _)
  let i (j : ℕ) := (W.tail n).offset+j
  let R := Real.toNNReal (L*Real.sqrt q)
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hLpos : 0 < L := by linarith
  have hR : (R:ℝ) = L*Real.sqrt q := Real.coe_toNNReal _ (by positivity)
  have hRp : 0 < (R:ℝ) := hR ▸ mul_pos hLpos (Real.sqrt_pos.mpr hqpos)
  have hR2 : (R:ℝ)^2 = L^2*q := by rw [hR,mul_pow,Real.sq_sqrt hqpos.le]
  have hs' := backwardMovingBall_estimate_window_subset (le_max_left 1 (2*L^2)) hqpos.le hs
  have hclock (t : ℝ) (ht : t ∈ Icc (-2*(R:ℝ)^2) 0) : t ∈ Icc (-B*q) 0 := by
    apply backwardMovingBall_nash_window_subset (le_max_right 1 (2*L^2)) hqpos.le
    rw [hR2] at ht
    exact ⟨by linarith only [ht.1],ht.2⟩
  have hi : Tendsto i atTop atTop := by
    simpa only [i,Nat.add_comm] using tendsto_add_atTop_nat (W.tail n).offset
  obtain ⟨_,_,hdata⟩ := W.source.eventual_rescaled_moving_ball_data
  filter_upwards [W.eventually_mem_closedComparison_ordinary_ball hs' hx,
    hRic B q hB hq,hi.eventually (hdata R hRp)] with j hball hj hjdata
  let S := parabolicSolution W.source.flow (W.source.time (i j)) (W.source.scale (i j))
    (W.source.scale_pos (i j)) (W.source.time_mem (i j))
  let K := rescaledKernel (Module.finrank ℝ E) W.source.interiorKernel
    (W.source.scale (i j)) (W.source.time (i j))
  have hreg (t : ℝ) (ht : t ∈ Icc (-2*(R:ℝ)^2) 0) :=
    W.backwardMovingBall_source_time_regular (le_max_left 1 (2*L^2)) hqpos j (hclock t ht)
  have hK' : IsEvolvingHeatKernel S.base.metric (-2*(R:ℝ)^2) 0 K := hjdata.2.1
  have ha : -2*(R:ℝ)^2 ≤ 0 := by nlinarith only [sq_nonneg (R:ℝ)]
  have hsm := hjdata.1.locallySmooth _ ⟨le_rfl,ha⟩ _ ⟨ha,le_rfl⟩ ha
  refine ⟨hK',?_⟩
  have hin := closedMovingBall_mem_kernelParabolicBall_of_dyadic_ricci S
    (parabolicSolution_isSolutionOn W.source.flow W.source.isSolution _ _ _ _) hq hα hK hL hm
    (a := -2*(R:ℝ)^2) (b := 0)
    (fun t ht => ⟨(hreg t ht).1.le,(hreg t ht).2⟩)
    (fun t ht => hreg t ⟨ht.1.le,ht.2.le⟩) hsm K hK'
    (by nlinarith only [hR2,sq_nonneg (R:ℝ)]) le_rfl
    (W.commonMaps (i j) p) (W.commonMaps (i j) x) hj hs hball
  have heq : (⟨L*Real.sqrt q,mul_nonneg hLpos.le (Real.sqrt_nonneg _)⟩ : ℝ≥0) = R :=
    NNReal.eq hR.symm
  dsimp only at hin
  rw [heq] at hin
  exact hin

/-- At a potential minimum the geometric strip bounds and Bamler III, Theorem 2.28
supply the original Li–Wang single-slice moment with its exact quantifiers. -/
theorem liWangBallMoment_of_closed_dyadic_ricci
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (p : M)
    (hp : IsMinOn (f : M → ℝ) univ p) (hBamler : BamlerPastCurvatureMomentStatement E N)
    {α K₀ : ℝ} (hα : 0 < α) (hK : 0 ≤ K₀) (hRic : W.ClosedMomentDyadicRicciStatement p α K₀) :
    LiWangBallMomentStatement g f := by
  obtain ⟨L,hL,hcap⟩ := W.closedMomentParabolicCapture_of_dyadic_ricci p hα hK hRic
  exact W.liWangBallMoment_of_closed_parabolic_capture p hp hBamler (by linarith : 1 ≤ L) hcap

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
