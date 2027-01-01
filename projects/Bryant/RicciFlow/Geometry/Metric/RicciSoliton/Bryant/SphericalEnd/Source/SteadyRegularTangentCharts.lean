/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalLocalSteadyLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalCoveredRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSliceMass

/-! # Spatially smooth blowdown charts of the measured smooth steady soliton -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric
open Metric DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "Q" => MetricFlowPair.ofConjugateHeatFlowSupport μ

include H hB he in
/-- Along a specified measured blowdown to a future-continuous H-concentrated supported
representative, one subsequence of the stated scales gives actual smooth spatial charts
of the original steady four-manifold near every intrinsic four-dimensional regular point
of a prescribed negative-time slice. The charts send each marked limit coordinate to
the specified point of the measured tangent. -/
theorem exists_smooth_steady_charts_at_regular_tangent_points
    (b : P.times) (q : P.flow.Slice b) (d : ℕ → ℝ≥0) [∀ n, NeZero (d n)]
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0)) (htan : P.IsTangentFlowAlong b q (Q) d)
    (hH : (Q).flow.IsHConcentrated (bamlerHn 4)) (hfc : (Q).flow.IsFutureContinuous)
    {u : ℝ} (hu : u < 0) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ (x : (Q).flow.Slice ⟨u, hu.le⟩),
      (Q).flow.HasLocalDimension ⟨⟨u, hu.le⟩, x⟩ 4 →
      ∃ φ : (Q).flow.RegularChart, ∃ h : u ∈ interior φ.times, ∃ y : φ.Carrier,
        φ.slice ⟨u, interior_subset h⟩ y = x ∧ ∃ U : TopologicalSpace.Opens φ.Carrier, y ∈ U ∧
        ∃ N : ℕ, ∃ Ψ : ℕ → U → M, ∃ hΨ : ∀ n, IsLocalDiffeomorph (𝓡 φ.dim) I₄ ∞ (Ψ n),
          (∀ n, Function.Injective (Ψ n)) ∧ MetricCInfConvergenceOnCompacts
            (fun n => localPullMetric (scaleMetric ((d (κ (n + N)) : ℝ) ^ 2)
              (sq_pos_of_pos (show 0 < (d (κ (n + N)) : ℝ) by exact_mod_cast NeZero.pos _)) g)
              (Ψ n) (hΨ n)) ((φ.metric u).restrictOpen U) ((φ.metric u).restrictOpen U) := by
  classical
  obtain ⟨t,p,l,hl,hl',hc⟩ := hB.2
  let := hl
  let T (n : ℕ) : ℝ := n+1
  let ε (n : ℕ) : ℝ := (1 / ((n : ℝ)+1))/2
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono (fun n =>
    (show (n : ℝ) ≤ T n by dsimp [T]; linarith)) tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hε' (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 := by
    dsimp [ε]
    have hn : 0 ≤ (n : ℝ) := by positivity
    constructor
    · positivity
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr
      linarith
  have hpos (n : ℕ) : 0 < (d n : ℝ) := by exact_mod_cast NeZero.pos (d n)
  let x₀ := (e ⟨b,P.subset b.2⟩).symm q
  let A (n : ℕ) := (H.nonempty_anchoredBlowdownStage hB hdom e he t p l hl' hc x₀ b q (d n)
    (hpos n) u (T n) (ε n) hu (by dsimp [T]; positivity) (hε' n) n).some
  let Seq := AnchoredBlowdownStage.physicalSequence A htan hT hε hd
  obtain ⟨B⟩ := Seq.nonempty_physicalSourceSlabs
  obtain ⟨q₀⟩ := (Q).nonempty_slice ⟨0,mem_Iic.mpr le_rfl⟩
  obtain ⟨D⟩ := B.nonempty_radiusAtlas hH hfc q₀
  have hfull := PhysicalSourceSlabs.RadiusAtlas.ae_kernel_null_outside_charts B D hH
    (B.hasLocalFourthPowerMass hH)
  refine ⟨B.index ∘ D.index,B.strictMono.comp D.strictMono,?_⟩
  intro x hx
  obtain ⟨i,h,y,hy,hchart⟩ := AnchoredBlowdownStage.exists_steady_embeddings_at_regular_four
    A htan hT hε hd B tendsto_id D hfull hu x hx
  exact ⟨(D.chart i).lim,h,y,hy,hchart⟩

end BryantBlueprint.SmoothCylindricalModel
