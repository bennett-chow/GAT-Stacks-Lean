/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownStage

/-! # Measured comparison and regular time windows for an anchored blowdown stage -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩



namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : M} {b : P.times} {q : P.flow.Slice b}
  {d : ℝ≥0} {hd : 0 < (d : ℝ)} {u T ε : ℝ} {order : ℕ}
  (A : AnchoredBlowdownStage (g := g) hdom t p l x₀ b q d hd u T ε order)

/-- Index in the original closed sequence. -/
abbrev index : ℕ := A.slab.index A.stage

/-- The original finite-time blowup with precisely this index. -/
abbrev firstPair := S.flow.rescaledPointedPair (t A.index) (p A.index) (l A.index)

/-- The time of the physical second pole is an actual time of the first source. -/
theorem actual : (b : ℝ) ∈ A.firstPair.times :=
  A.slab.actual A.stage (right_mem_Icc.mpr A.slab.lower_lt.le)

/-- Pointed past at the actual second pole. -/
abbrev past := A.firstPair.pointedPast ⟨b,A.actual⟩ (A.slab.pole A.stage)

theorem preWindow {L : ℝ} (hL : L ≤ T) :
    Icc ((b : ℝ) - L/(d : ℝ)^2) (b : ℝ) ⊆ Ioc A.lower (b : ℝ) := by
  intro r hr
  exact ⟨A.window.trans_le ((sub_le_sub_left
    (div_le_div_of_nonneg_right hL (sq_nonneg _)) (b : ℝ)).trans hr.1),hr.2⟩

/-- The entire prescribed second window lies in the smooth original time domain. -/
theorem original_regular {r : ℝ} (hr : r ∈ Icc (-T) 0) :
    (t A.index : ℝ) + (b : ℝ)/(l A.index : ℝ)^2 + r/((d : ℝ)*(l A.index : ℝ))^2
      ∈ Ioo 0 S.endTime := by
  have hp : (b : ℝ) + r/(d : ℝ)^2 ∈ Icc ((b : ℝ)-T/(d : ℝ)^2) (b : ℝ) := by
    constructor
    · have hh := div_le_div_of_nonneg_right hr.1 (sq_nonneg (d : ℝ))
      rw [neg_div] at hh
      linarith
    · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hr.2 (sq_nonneg _))
  have hx := A.slab.regular A.stage _ (Ioc_subset_Icc_self (A.preWindow le_rfl hp))
  convert hx using 1
  ring

/-- The actual twice-rescaled closed stage on a fixed depth lies within its chosen
geometric tolerance plus the intrinsic tangent distance of the physical steady flow. -/
theorem distance_to_tangent [NeZero d] (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    {L : ℝ} (hL : L ≤ T) :
    ∃ h : Icc (-L) 0 ⊆ Bamler.MetricFlow.parabolicTimes _ d (-((d : ℝ)^2 * b)),
      fDistance ((A.past.shiftRescale b d).restrict h) (Q.restrict fun _ h => h.2) ∅ ≤
        ENNReal.ofReal ε + (P.pointedPast b q).pastTangentDistance b Q d L := by
  let R := A.firstPair
  let hW := A.preWindow hL
  have h₁ : Ioc A.lower (b : ℝ) ⊆ _ := A.slab.slabInclusion A.stage
  have h₂ : Ioc A.lower (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
  let j₁ := R.closedPointedPastIsometry ⟨b,A.actual⟩ (A.slab.pole A.stage) h₁ A.slab.greatest
  let j₂ := P.closedPointedPastIsometry b q h₂ A.slab.greatest
  let W := Icc ((b : ℝ) - L/(d : ℝ)^2) (b : ℝ)
  have hR := fun (r : ℝ) (hr : r ∈ W) => And.intro (R.subset (h₁ (hW hr))) (hW hr).2
  have hP := fun (r : ℝ) (hr : r ∈ W) => And.intro (P.subset (h₂ (hW hr))) (hW hr).2
  refine ⟨Icc_subset_shiftTimes L hR,(fDistance_shiftRescale_restrict_le A.past
    (P.pointedPast b q) Q b d hR hP).trans (add_le_add ?_ le_rfl)⟩
  refine (mul_le_mul' le_rfl ?_).trans A.distance.le
  have hrest := fDistance_restrict_le_of_subset A.past (P.pointedPast b q)
    (fun r hr => ⟨R.subset (h₁ hr),hr.2⟩) (fun r hr => ⟨P.subset (h₂ hr),hr.2⟩)
    hW measurableSet_Icc ∅
  rw [empty_inter] at hrest
  exact hrest.trans_eq ((j₁.fDistance_eq_left (empty_subset _) _).trans
    (j₂.fDistance_eq_right (empty_subset _) _))

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
