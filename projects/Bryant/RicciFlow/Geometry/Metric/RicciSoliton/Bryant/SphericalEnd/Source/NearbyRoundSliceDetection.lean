/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SynchronizedNearbyTangents
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientRaySphericalEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedSynchronizedRow

/-! # Detection of a whole round reference slice from the original singularity model -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u


namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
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


private local instance (s : ℝ) : NeZero (centerLength s) :=
  ⟨NNReal.coe_ne_zero.mp (centerLength_pos s).ne'⟩

include H hB he in
/-- Measured proximity to the round shrinking model forces at least one actual
normalized round slice in every converging sequence of supported tangents. -/
theorem detectsRoundTangentSlice_of_closed_source : DetectsRoundTangentSlice P hdom e := by
  classical
  intro b x F μ Q hQ hf hH hr Y ν U hU hfU hHU hlim
  obtain ⟨t,p,l,hl₀,hl,hc⟩ := hB.2
  let := hl₀
  let T (n : ℕ) : ℝ := (n : ℝ)+1
  let ε (n : ℕ) : ℝ := 1 / (((n+1 : ℕ) : ℝ)+1)
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hε' (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 := by
    dsimp [ε]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_left 1 (by positivity)
  let α : RoundLink := Classical.arbitrary _
  have rows := H.exists_synchronized_spherical_rows hB hdom e he t p l hl hc b x U hU
    hlim hQ hf hH hr α T ε id (fun _ => ∅) (fun n => by dsimp [T]; positivity) hε'
    (fun _ => isCompact_empty)
  obtain ⟨i,v,a,c,hv,htan,L,hindex,A,hm,htrack,hflat⟩ := rows.exists
  refine ⟨i,?_⟩
  exact AnchoredBlowdownStage.roundSliceMarking_of_synchronized_row A htan hT hε
    (tendsto_centerLength.comp hv) H c hflat (hHU i) (hfU i) (by norm_num)
    (.of_forall hm) tendsto_id (fun _ => ∅) htrack α L hindex

end BryantBlueprint.SmoothCylindricalModel
