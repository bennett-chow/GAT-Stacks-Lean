/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownDistance

/-! # An anchored smooth physical diagonal at the prescribed tangent scales -/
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
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))

include A htan hT hε

/-- All the linked measured stages converge in one correspondence to the same
prescribed tangent, while keeping the entire outer scale sequence. -/
theorem exists_diagonal_correspondence :
    ∃ C : Correspondence.{u,u} (fun o =>
        (rescaledPairFamily (fun n => (A n).past) b Q d o).flow) (Iic 0),
      (∀ s, CompleteSpace (C.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) ∧
      C.times none = Q.times ∧
      ConvergesWithinOnCompacts (rescaledPairFamily (fun n => (A n).past) b Q d) C ∅ := by
  let F := rescaledPairFamily (fun n => (A n).past) b Q d
  apply exists_convergesWithinOnCompacts F ordConnected_Iic ∅
  intro a c hac δ hδ
  let L := max 1 (-a)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hsub : Icc a c ⊆ Icc (-L) 0 := fun v hv =>
    ⟨(show -L ≤ a by simpa only [neg_neg] using neg_le_neg (le_max_right 1 (-a))).trans hv.1,hac hv⟩
  have hbound : Tendsto (fun n => ENNReal.ofReal (ε n) +
      (P.pointedPast b q).pastTangentDistance b Q (d n) L) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,add_zero] using
      (ENNReal.tendsto_ofReal hε).add (htan.2.1 L hL)
  filter_upwards [hT.eventually_ge_atTop L,hbound.eventually_lt_const hδ] with n hn hsmall
  obtain ⟨hW,hdist⟩ := (A n).distance_to_tangent Q hn
  refine ⟨hsub.trans hW,?_⟩
  exact (fDistance_restrict_le_of_subset ((A n).past.shiftRescale b (d n)) Q hW
    (fun _ h => h.2) hsub measurableSet_Icc ∅).trans_lt (hdist.trans_lt hsmall)

/-- The measured twice-rescaled sequence used in original curvature compactness,
with the same stage indices and second scales as the actual spatial comparisons. -/
def physicalSequence (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0)) :
    PhysicalTangentSequence S Q := by
  classical
  let h := exists_diagonal_correspondence A htan hT hε
  exact {
    terminal := htan.1
    time := fun n => t (A n).index
    pole := fun n => p (A n).index
    scale := fun n => l (A n).index
    scale_ne := fun n => inferInstanceAs (NeZero (l (A n).index))
    secondTime := b
    actual n := (A n).actual
    secondPole n := (A n).slab.pole (A n).stage
    secondScale := d
    secondScale_ne := fun _ => inferInstance
    secondScale_zero := hzero
    product_diverges := tendsto_atTop_mono (fun n => (A n).product_large) hT
    regular K := (hT.eventually_ge_atTop K).mono fun n hn r hr =>
      (A n).original_regular ⟨(neg_le_neg hn).trans hr.1,hr.2⟩
    correspondence := h.choose
    complete := h.choose_spec.1
    separable := h.choose_spec.2.1
    times_eq := h.choose_spec.2.2.1
    converges := h.choose_spec.2.2.2 }

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
