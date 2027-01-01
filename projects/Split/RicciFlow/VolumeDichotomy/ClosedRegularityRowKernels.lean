/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallRescaledSource
import RicciFlow.VolumeDichotomy.TangentClosedRescaling

/-! # Closed solutions and their kernels on a rebased regularity window -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace ClosedBlowupSource

/-- The same entropy floor works at every reference time and scale. On each
late row, every normalized observation at or after the left endpoint whose
old time is nonpositive is regular, including positive normalized times. -/
theorem eventually_rebased_regular_kernel (B : ClosedBlowupSource (E := E) (N := N)) :
    let _ : CompactSpace N := ⟨B.closed⟩
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a c l : ℝ, a ≤ 0 → ∀ hc : 0 < c, l ≤ -1 → ∀ᶠ i in atTop,
      let scale := c * B.scale i
      let b := B.time i + a / B.scale i
      let G := rescaledMetricFamily B.flow.family.metric scale (mul_pos hc (B.scale_pos i)) b
      let K := rescaledKernel (Module.finrank ℝ E) B.interiorKernel scale b
      ∃ (J : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J),
        S.base.metric = G ∧ IsSolutionOn S ∧ J.carrier.OrdConnected ∧
        interior J.carrier ⊆ J.regular ∧
        (∀ s : ℝ, l ≤ s → a+s/c ≤ 0 → s ∈ J.regular) ∧
        IsEvolvingHeatKernel G l 0 K ∧ ∀ x : N, -A ≤ pointedNashEntropy G K (-1) 0 x := by
  let _ : CompactSpace N := ⟨B.closed⟩
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  let _ : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  have hmid : B.T/2 ∈ Ioo 0 B.T := ⟨half_pos B.T_pos,half_lt_self B.T_pos⟩
  obtain ⟨L,hL⟩ := B.interiorKernel_nash_lower hmid
  refine ⟨max 0 (-L),le_max_left _ _,?_⟩
  intro a c l ha hc hl
  filter_upwards [B.eventually_scalar_ball_past hmid.2 (a+l/c) 0] with i hi
  intro scale b G K
  have hscale_pos : 0 < scale := mul_pos hc (B.scale_pos i)
  let t := fun s : ℝ => b + s/scale
  have ht (s : ℝ) : t s = B.time i + (a+s/c)/B.scale i := by dsimp [t,b,scale]; ring
  have ht₀ : t 0 = b := by simp [t]
  have htime {s : ℝ} (hs : l ≤ s) (hs' : a+s/c ≤ 0) : t s ∈ Ioo 0 B.T := by
    rw [ht]
    refine ⟨hmid.1.trans_le ?_,lt_of_le_of_lt ?_ (B.time_mem i).2⟩
    · simp only [zero_div,sub_zero] at hi
      exact hi.trans (add_le_add_right (div_le_div_of_nonneg_right
        (add_le_add_right (div_le_div_of_nonneg_right hs hc.le) _) (B.scale_pos i).le) _)
    · linarith only [div_nonpos_of_nonpos_of_nonneg hs' (B.scale_pos i).le]
  have hb : b ∈ Ioo 0 B.T := ht₀ ▸ htime (by linarith) (by simpa only [zero_div,add_zero] using ha)
  have hl₀ : l < 0 := by linarith
  have hearly := htime (s := l) le_rfl (add_nonpos ha (div_nonpos_of_nonpos_of_nonneg hl₀.le hc.le))
  have htl : t l < b := by dsimp only [t]; linarith [div_neg_of_neg_of_pos hl₀ hscale_pos]
  have hk := B.interiorKernel_spec _ hearly b hb htl.le
  have hslab : Icc (t l) b ⊆ Ioo 0 B.T := fun _ hs => ⟨hearly.1.trans_le hs.1,hs.2.trans_lt hb.2⟩
  have hg := nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution hslab
  have hsm := hg.locallySmooth _ ⟨le_rfl,htl.le⟩ _ ⟨htl.le,le_rfl⟩ htl.le
  have hscale (s : ℝ) : scale * (t s-b) = s := by dsimp [t]; field_simp [hscale_pos.ne']; ring
  have hbase : b ∈ (RealTimeInterval.closedOpen 0 B.T B.T_pos).carrier := ⟨hb.1.le,hb.2⟩
  let S := parabolicSolution B.flow b scale hscale_pos hbase
  refine ⟨_,S,rfl,parabolicSolution_isSolutionOn B.flow B.isSolution b scale hscale_pos hbase,
    ?_,?_,?_,?_,?_⟩
  · rw [parabolicInterval_closedOpen_carrier B.T_pos hscale_pos hbase]; exact ordConnected_Ico
  · rw [parabolicInterval_closedOpen_carrier B.T_pos hscale_pos hbase,interior_Ico,
      parabolicInterval_closedOpen_regular B.T_pos hscale_pos hbase]
  · intro s hs htime'
    exact htime hs htime'
  · have he := hk.rescaled htl hsm hscale_pos b
    rwa [hscale,sub_self,mul_zero] at he
  · intro x
    have htl₁ : t l ≤ t (-1) := add_le_add_right (div_le_div_of_nonneg_right hl hscale_pos.le) _
    have ht₁ : t (-1) < b := by
      dsimp only [t]
      linarith [div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hscale_pos]
    have hm := pointedNashEntropy_parabolic_rescale hk htl₁ ht₁ le_rfl scale hscale_pos b x
    rw [hscale,sub_self,mul_zero] at hm
    rw [hm]
    apply (show -max 0 (-L) ≤ L by linarith only [le_max_right (0:ℝ) (-L)]).trans
    apply hL _ _ _ ht₁ hb.2
    apply le_trans _ htl₁
    simpa only [ht,zero_div,sub_zero] using hi

end ClosedBlowupSource
end RicciFlow.VolumeDichotomy
