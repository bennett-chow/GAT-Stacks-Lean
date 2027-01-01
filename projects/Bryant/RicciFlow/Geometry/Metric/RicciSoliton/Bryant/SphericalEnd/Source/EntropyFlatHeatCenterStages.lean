/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ObservedFirstScaleSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicHeatCenterFamily
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSequence

/-! # Simultaneous entropy-flat and geometrically marked physical approximations

The original pole sequence is fixed before any second dilation. Each finite marked
observation persists on a tail before a single physical stage is selected.
-/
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
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
private local instance (v : ℝ) : NeZero (centerLength v) :=
  ⟨NNReal.coe_ne_zero.mp (centerLength_pos v).ne'⟩

include H hB he in
/-- A single original entropy value works for every heat center and every realization
of a tangent by diverging lags. The flatness at index n, the parabolic tracking, and
the strict majority all hold in the identical original closed Ricci flow. -/
theorem exists_entropy_flat_heat_center_stages
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (hc : FConvergesOnCompactIntervals (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : Iio (0 : ℝ)) (x : M) :
    let G := P.flow.restrict hdom
    let bb : P.times := ⟨b,hdom b.2⟩
    let C₀ := 2*Real.sqrt (64*(bamlerHn 4 : ℝ))+1
    ∃ L : ℝ, ∀ (z : ∀ s, G.Slice (pastSliceTime b s)),
      (∀ s, G.IsHCenter (bamlerHn 4) (pastSliceTime b s) b s.property.le (e b x) (z s)) →
      ∀ v : ℕ → ℝ, Tendsto v atTop atTop → ∀ (T ε : ℕ → ℝ) (order : ℕ → ℕ) (K : ℕ → Set M),
      (∀ n, 0 < T n) → (∀ n, ε n ∈ Ioo (0 : ℝ) 1) → (∀ n, IsCompact (K n)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n,
        ∃ A : AnchoredBlowdownStage (g := g) hdom t p l
          (physicalBackwardCenter e b z (v (σ n))) bb (e b x)
          (centerLength (v (σ n))) (centerLength_pos _) (-1) (T n) (ε n) (order n),
          A.HasMajority hdom C₀ ∧ A.TracksPhysicalCurvature H hdom (K n) ∧
          S.HasMarkedFlatWindow (A.slab.terminal A.stage) (A.slab.physicalPole A.stage)
            (l A.index) (centerLength (v (σ n))) n L := by
  intro G bb C₀
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  have hconc := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  have hcont := S.isTimeContinuous_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  obtain ⟨_,⟨U⟩,_⟩ := exists_firstScaleNashProfile_and_common_tangents S hc hconc bb (e b x)
  obtain ⟨U,L,hflat⟩ := U.exists_reindexed_flat_windows
  refine ⟨L,?_⟩
  intro z hz v hv T ε order K hT hε hK
  let d (n : ℕ) := centerLength (v n)
  let : ∀ n, NeZero (d n) := fun n => inferInstanceAs (NeZero (centerLength (v n)))
  have hd := tendsto_centerLength.comp hv
  choose N hN using fun m => eventually_atTop.mp (hflat d hd m)
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun n k => max (k+1) (N (n+1)))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (σ n)).trans_le (le_max_left _ _)
  have hσN (m : ℕ) : N m ≤ σ m := by
    cases m with
    | zero => exact le_rfl
    | succ n => exact le_max_right ..
  refine ⟨σ,hσ,?_⟩
  intro n
  let O := fun w y c => S.HasMarkedFlatWindow w y c (d (σ n)) n L
  have hsupply (a : ℝ) (ha : a < (b : ℝ)) :
      HasObservedParabolicSlab hdom t p l bb (e b x) a O :=
    U.exists_observed_radiusAtlas hc hconc hcont hdom ha O (hN n (σ n) (hσN n))
  have hH : 0 < bamlerHn 4 := by
    change 0 < (bamlerHn 4 : ℝ)
    rw [coe_bamlerHn (by norm_num : 1 ≤ 4)]
    positivity
  have h := H.exists_observed_stage_at_heat_center hB hdom e he t p l hl b x
    (d (σ n)) (centerLength_pos _) (centerLength_le_one _) hH (T n) (ε n)
    (hT n) (hε n) (order n) (K n) (hK n) O hsupply
  let st : Iio (b : ℝ) := ⟨(b : ℝ) - 1/(d (σ n) : ℝ)^2,
    sub_lt_self _ (div_pos zero_lt_one (sq_pos_of_pos (centerLength_pos _)))⟩
  have heq : st = centerBackwardTime b (v (σ n)) :=
    Subtype.ext (congrArg ((b : ℝ) - ·) (lag_of_centerLength _))
  have hh := h (z st) (hz st)
  change ∃ A : AnchoredBlowdownStage (g := g) hdom t p l ((e (pastSliceTime b st)).symm (z st))
      bb (e b x) (d (σ n)) (centerLength_pos _) (-1) (T n) (ε n) (order n),
    A.HasMajority hdom C₀ ∧ A.TracksPhysicalCurvature H hdom (K n) ∧
      O (A.slab.terminal A.stage) (A.slab.physicalPole A.stage) (l A.index) at hh
  rw [heq] at hh
  exact hh

end BryantBlueprint.SmoothCylindricalModel
