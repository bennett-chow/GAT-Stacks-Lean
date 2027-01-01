/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterAnchoredStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalBlowdownCompactness

/-! # One physical heat-center family for all prescribed sequences of backward lags -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u
namespace BryantBlueprint.SphericalEnd

/-- Positive parabolic dilation whose time minus one is exactly the requested lag. -/
def centerLength (v : ℝ) : ℝ≥0 :=
  ⟨centerBackwardScale v,(inv_pos.mpr (Real.sqrt_pos.mpr
    (zero_lt_one.trans_le (le_max_left 1 v)))).le⟩

theorem centerLength_pos (v : ℝ) : 0 < (centerLength v : ℝ) :=
  inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left 1 v)))

theorem centerLength_le_one (v : ℝ) : (centerLength v : ℝ) ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_max_left 1 v))

theorem tendsto_centerLength : Tendsto (fun u => (centerLength u : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun v => le_max_right 1 v) tendsto_id))

theorem lag_of_centerLength (v : ℝ) : 1 / (centerLength v : ℝ)^2 = max 1 v := by
  change 1 / (Real.sqrt (max 1 v))⁻¹ ^ 2 = _
  rw [inv_pow, one_div,inv_inv,Real.sq_sqrt ((zero_le_one' ℝ).trans (le_max_left 1 v))]

end BryantBlueprint.SphericalEnd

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

include H hB he in
/-- Choose the H-centers once for all lags. They have locally overlapping physical
balls, and every prescribed lag, order, and tolerance is realized by an actual closed
stage carrying a strict majority in one universal rescaled radius about the mark. -/
theorem exists_physical_heat_center_family
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (hc : FConvergesOnCompactIntervals (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : Iio (0 : ℝ)) (x : M) :
    let G := P.flow.restrict hdom
    let H₀ := bamlerHn 4
    let C := Real.sqrt (64*(H₀ : ℝ))
    ∃ z : ∀ s, G.Slice (pastSliceTime b s),
      (∀ s, G.IsHCenter H₀ (pastSliceTime b s) b s.property.le (e b x) (z s)) ∧
      (∀ i : ℝ, ∀ᶠ j in 𝓝 i,
        (riemannianBallOf g (physicalBackwardCenter e b z i) (C / centerBackwardScale i) ∩
          riemannianBallOf g (physicalBackwardCenter e b z j)
            (C / centerBackwardScale j)).Nonempty) ∧
      ∀ v T ε : ℝ, 0 < T → ε ∈ Ioo (0 : ℝ) 1 → ∀ order : ℕ,
      ∃ A : AnchoredBlowdownStage (g := g) hdom t p l (physicalBackwardCenter e b z v)
          ⟨b,hdom b.2⟩ (e b x) (centerLength v) (centerLength_pos v) (-1) T ε order,
        A.HasMajority hdom (2*C+1) := by
  intro G H₀ C
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  have hF := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  have hG := hF.restrict P.flow hdom
  have hH : 0 < H₀ := by
    change 0 < (bamlerHn 4 : ℝ)
    rw [coe_bamlerHn (by norm_num : 1 ≤ 4)]
    positivity
  choose z hz using fun s : Iio (b : ℝ) =>
    G.exists_isHCenter hG (pastSliceTime b s) b s.property.le (e b x)
  refine ⟨z,hz,physical_backward_center_overlap he b x hH z hz,?_⟩
  intro v T ε hT hε order
  have h := H.exists_anchored_stage_at_heat_center hB hdom e he t p l hl hc b x
    (centerLength v) (centerLength_pos v) (centerLength_le_one v) hH T ε hT hε order
  let st : Iio (b : ℝ) :=
    ⟨(b : ℝ) - 1/(centerLength v : ℝ)^2,
      sub_lt_self _ (div_pos zero_lt_one (sq_pos_of_pos (centerLength_pos v)))⟩
  have hst : st = centerBackwardTime b v := Subtype.ext (congrArg ((b : ℝ) - ·)
    (lag_of_centerLength v))
  have hh := h (z st) (hz st)
  change ∃ A : AnchoredBlowdownStage (g := g) hdom t p l ((e (pastSliceTime b st)).symm (z st))
      ⟨b,hdom b.2⟩ (e b x) (centerLength v) (centerLength_pos v) (-1) T ε order,
    A.HasMajority hdom (2*C+1) at hh
  rw [hst] at hh
  exact hh

end BryantBlueprint.SmoothCylindricalModel
