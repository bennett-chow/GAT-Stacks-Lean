/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallEntropy
import RicciFlow.VolumeDichotomy.TangentClosedRescaling

/-! # The closed Ricci equation, kernel and Nash floor at the exact rescaled moment scale -/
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

/-- On every sufficiently late row the original closed kernel gives a genuine
rescaled kernel on the complete history, with one entropy floor at scale R² for every pole. -/
theorem eventual_rescaled_moving_ball_data (B : ClosedBlowupSource (E := E) (N := N)) :
    let _ : CompactSpace N := ⟨B.closed⟩
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      let G := rescaledMetricFamily B.flow.family.metric (B.scale i) (B.scale_pos i) (B.time i)
      let K := rescaledKernel (Module.finrank ℝ E) B.interiorKernel (B.scale i) (B.time i)
      IsRicciFlowOn G (Icc (-2*R^2) 0) ∧ IsEvolvingHeatKernel G (-2*R^2) 0 K ∧
        ∀ x : N, -Y ≤ pointedNashEntropy G K (-R^2) 0 x := by
  let _ : CompactSpace N := ⟨B.closed⟩
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  obtain ⟨Y,hY,hphys⟩ := B.eventual_backward_moving_ball_entropy
  refine ⟨Y,hY,?_⟩
  intro R hR
  filter_upwards [hphys R hR] with i hi
  let c := B.scale i
  let b := B.time i
  let r := R / Real.sqrt c
  have hc : 0 < c := B.scale_pos i
  have hr : 0 < r := hi.1
  have hr2 : r^2 = R^2/c := by dsimp only [r]; rw [div_pow,Real.sq_sqrt hc.le]
  let a := b-2*r^2
  let t := b-r^2
  have hab : a < b := by dsimp only [a]; nlinarith [sq_pos_of_pos hr]
  have hat : a ≤ t := by dsimp only [a,t]; nlinarith [sq_nonneg r]
  have htb : t < b := by dsimp only [t]; nlinarith [sq_pos_of_pos hr]
  have hslab : Icc a b ⊆ Ioo 0 B.T := hi.2.1
  have hK := B.interiorKernel_spec a (hslab ⟨le_rfl,hab.le⟩) b (hslab ⟨hab.le,le_rfl⟩) hab.le
  have hg := nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution hslab
  have hg' := hg.locallySmooth a ⟨le_rfl,hab.le⟩ b ⟨hab.le,le_rfl⟩ hab.le
  have hA : c*(a-b) = -2*R^2 := by dsimp only [a]; rw [hr2]; field_simp; ring
  have hT : c*(t-b) = -R^2 := by dsimp only [t]; rw [hr2]; field_simp; ring
  have hk' := hK.rescaled hab hg' hc b
  rw [hA,sub_self,mul_zero] at hk'
  refine ⟨(tangent_isRicciFlowOn_parabolic hg c hc b).mono ?_,hk',?_⟩
  · intro s hs
    change a ≤ b+s/c ∧ b+s/c ≤ b
    constructor
    · have hh := (div_le_div_of_nonneg_right hs.1 hc.le)
      dsimp only [a]; rw [hr2]
      calc
        b - 2*(R^2/c) = b+(-2*R^2/c) := by ring
        _ ≤ _ := by linarith only [hh]
    · linarith only [div_nonpos_of_nonpos_of_nonneg hs.2 hc.le]
  · intro x
    have he := pointedNashEntropy_parabolic_rescale hK hat htb le_rfl c hc b x
    rw [hT,sub_self,mul_zero] at he
    exact he.symm ▸ hi.2.2 x

end ClosedBlowupSource
end RicciFlow.VolumeDichotomy
