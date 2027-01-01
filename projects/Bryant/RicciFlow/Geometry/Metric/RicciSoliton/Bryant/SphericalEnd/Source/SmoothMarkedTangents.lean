/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterSteadyBands
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandDiagonal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalLagTangents
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCoveredSlice

/-! # Marked spatial convergence of the actual heat centers from measured round blowdowns -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 950000 in
-- The two subsequence choices remain synchronized with the original lag sequence.
include H hB he in
/-- When all measured blowdowns at one pole have round representatives, one
physical family of locally overlapping heat centers has smooth whole-cylinder
limits along a subsequence of every prescribed sequence of diverging lags. -/
theorem overlapping_marked_limits_of_round_blowdowns
    (b : Iio (0 : ℝ)) (x : M)
    (hr : ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)),
      P.IsTangentFlowAtInfinity ⟨b, hdom b.2⟩ (e b x) Q →
        ∃ V, IsRoundShrinkingCylinder V ∧ Nonempty (Q.AEIsometry V)) :
    Nonempty (OverlappingMarkedCenterLimits g) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  obtain ⟨t,p,l,hl₀,hl,hc⟩ := hB.2
  let := hl₀
  obtain ⟨z,hz,hover,hA⟩ := H.exists_physical_heat_center_family hB hdom e he t p l hl hc b x
  let C := Real.sqrt (64 * (bamlerHn 4 : ℝ))
  let Z := physicalBackwardCenter e b z
  have hmarked : MarkedCenterLimits g Z centerBackwardScale 4 := by
    refine ⟨by norm_num,?_⟩
    intro a ha
    obtain ⟨σ,hσ,F,μ,htan,hfuture,hH,hround⟩ := S.exists_round_subsequence_of_lags hB hdom
      he exists_smooth_source_cutoff ⟨b, hdom b.2⟩ (e b x) hr a ha
    let d n := centerLength (a (σ n))
    have hd (n : ℕ) : 0 < (d n : ℝ) := centerLength_pos _
    let : ∀ n, NeZero (d n) := fun n => ⟨NNReal.coe_ne_zero.mp (hd n).ne'⟩
    let V := ofConjugateHeatFlowSupport μ
    have htan' : P.IsTangentFlowAlong ⟨b, hdom b.2⟩ (e b x) V d := htan
    let T (n : ℕ) : ℝ := (n : ℝ) + 1
    let ε (n : ℕ) : ℝ := 1 / (((n + 1 : ℕ) : ℝ) + 1)
    have hT : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hε : Tendsto ε atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hz₀ : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) :=
      tendsto_centerLength.comp (ha.comp hσ.tendsto_atTop)
    have hε' (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 := by
      dsimp [ε]
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]
        exact lt_add_of_pos_left 1 (by positivity)
    choose A hmajor using fun n : ℕ => hA (a (σ n)) (T n) (ε n)
      (by dsimp [T]; positivity) (hε' n) n
    let R := AnchoredBlowdownStage.physicalSequence A htan' hT hε hz₀
    obtain ⟨B⟩ := R.nonempty_physicalSourceSlabs
    obtain ⟨v⟩ := V.nonempty_slice ⟨0,mem_Iic.mpr le_rfl⟩
    obtain ⟨D⟩ := B.nonempty_radiusAtlas hH hfuture v
    obtain ⟨hm,e₀,he₀,ι,i,hn,hk,hcov⟩ := D.exists_covered_round_slice hround
      (show (-1 : ℝ) < 0 by norm_num)
    let K j := D.chart (i j)
    let : ∀ j, Nonempty (K j).lim.Carrier := hn
    let q : RoundLink := ⟨EuclideanSpace.single 0 (1 : ℝ),by simp⟩
    obtain ⟨b₀,_,W₀,hW₀,hbands⟩ := AnchoredBlowdownStage.exists_bounded_marked_steady_bands
      A htan' hT hε hz₀ B D.strictMono D.setting tendsto_id (by norm_num) hm K hk e₀ he₀ hcov q
      (show 0 ≤ 2 * C + 1 by dsimp [C]; positivity) hmajor
    let k := B.index ∘ D.index
    have hk' : StrictMono k := B.strictMono.comp D.strictMono
    obtain ⟨κ,hκ,hst⟩ := exists_markedBandStages_of_bands g (fun n => Z (a (σ (k n))))
      (fun n => (d (k n) : ℝ)) (fun n => hd (k n)) ⟨-1,by norm_num⟩ q hW₀ hbands
    obtain ⟨C',hlink,hfix,hsc,hgram⟩ := marked_round_convergence_of_stages g
      (fun n => Z (a (σ (k (κ n))))) (fun n => (d (k (κ n)) : ℝ)) (fun n => hd _)
      (hz₀.comp (hk'.comp hκ).tendsto_atTop) ⟨-1,by norm_num⟩ q (fun n => (hst n).some)
    exact ⟨σ ∘ k ∘ κ,hσ.comp (hk'.comp hκ),C',by simpa using hlink,hfix,hsc,hgram⟩
  exact ⟨{
    center := Z
    scale := centerBackwardScale
    linkScale := 4
    convergence := hmarked
    continuous_scale := continuous_centerBackwardScale
    overlap := ⟨C,.of_forall hover⟩ }⟩

end BryantBlueprint.SmoothCylindricalModel
