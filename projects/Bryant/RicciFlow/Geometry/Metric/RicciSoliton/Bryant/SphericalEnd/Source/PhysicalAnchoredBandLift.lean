/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownCapture
import RicciFlow.Geometry.Metric.Convergence.CapturedPullback
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundPhysicalBand
import RicciFlow.Geometry.Metric.Convergence.EuclideanMarkedSheet
import RicciFlow.Geometry.Manifold.CompactCoreLocalization

/-! # Transport of polar sheets and their marks into the fixed stationary source -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v w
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


open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  (htan : P.IsTangentFlowAlong b q (ofConjugateHeatFlowSupport μ) d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

open Bamler.MetricFlow.SmoothConvergence
variable (B : PhysicalSourceSlabs (physicalSequence A htan hT hε hzero))
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {D J : Set ℝ}
    {H : ℝ≥0} {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) D}
    (hS : Setting (B.subsequencePairs ρ) C J H)

variable [T2Space M] (ho : Tendsto order atTop atTop)

attribute [local irreducible] physicalSequence

set_option maxHeartbeats 850000 in
-- The comparison is composed across the anchored and the supported moving-time stages.
include hρ hS ho in
/-- A smoothly covered round tangent slice supplies embeddings into the original
steady manifold of every whole bounded spherical band. The prescribed original
dilations pull back to the shrinking round metric with all intrinsic derivatives. -/
theorem lift_captured_polar_sheet
    (hu : u < 0)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, u ∈ interior (K i).lim.times)
    {a c : ℝ} (s : ℕ → Euc 4 → S.Space) {m : ℕ} (i : Fin m → ι)
    (L : ∀ j, Set (K (i j)).lim.Carrier) (hL : ∀ j, IsCompact (L j))
    (hs : ∀ᶠ n in atTop, let k := B.index (ρ n)
      IsLocalDiffeomorphOn I₄ I₄ ∞ (s n) (roundBandOpen a c) ∧
      InjOn (s n) (roundBandOpen a c) ∧ s n '' (roundBandOpen a c : Set (Euc 4)) ⊆
        ⋃ j, B.chartPointAt (K (i j)) n (sliceTime A k) '' L j)
    (hclosed : MapCInfConvergenceOnCompacts (roundBandOpen a c)
      (fun n => let k := B.index (ρ n)
        pullbackMetricCoefficients ((R).physicalMetricFamily k (sliceTime A k)) (s n))
      (pullbackMetricCoefficients (cylinderSliceMetric ⟨u, hu⟩) roundPolarDiffeomorph.symm)) :
    let k := B.index ∘ ρ
    let W := roundBandOpen a c
    ∃ (N : ℕ) (Φ : ℕ → W → M) (hf : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (Φ n)),
      (∀ n, Function.Injective (Φ n)) ∧
      MetricCInfConvergenceOnCompacts
        (fun n => localPullMetric (scaleMetric ((d (k (n + N)) : ℝ) ^ 2)
          (sq_pos_of_pos (hd (k (n + N)))) g) (Φ n) (hf n))
        (roundBandMetric ⟨u, hu⟩ a c) (roundBandMetric ⟨u, hu⟩ a c) ∧
      ∀ V : Set (Euc 4), V ⊆ W →
        (∀ᶠ n in atTop, (A (k n)).mark ∈ s n '' V) →
        ∀ᶠ n in atTop, ∃ y : W, y.val ∈ V ∧ Φ n y = x₀ (k (n + N)) := by
  intro k W
  let r (n : ℕ) := sliceTime A (k n)
  have hk := (B.strictMono.comp hρ).tendsto_atTop
  let G n := (R).physicalMetricFamily (k n) (r n)
  let trg n := scaleMetric ((d (k n) : ℝ) ^ 2) (sq_pos_of_pos (hd (k n))) g
  let Br n := riemannianClosedBallOf (M := S.Space) (G n) (A (k n)).mark
    ((A (k n)).radius + T (k n))
  let Ψ (n : ℕ) := (A (k n)).comparison
  have hctrl (n : ℕ) : Br n ⊆ (Ψ n).source ∧
      Nonempty (MapMetricApproximationOn (Br n) (ε (k n)) (order (k n)) (Ψ n) (G n) (trg n)) := by
    have hh : G n = _ := retainedTime_metric A htan hT hε hzero hu (k n)
    dsimp only [Br]
    rw [hh]
    exact (A (k n)).control
  have hcap (j : Fin m) : ∀ᶠ n in atTop, ∀ x ∈ L j,
      B.chartPointAt (K (i j)) n (r n) x ∈ Br n := by
    let : LocallyCompactSpace (K (i j)).lim.Carrier :=
      ChartedSpace.locallyCompactSpace (Euc (K (i j)).lim.dim) _
    let : LocallyPathConnectedSpace (K (i j)).lim.Carrier :=
      ChartedSpace.locallyPathConnectedSpace (Euc (K (i j)).lim.dim) _
    apply RicciFlow.Geometry.Manifold.eventually_on_compact_of_connected_cores _ (hL j)
    intro V inst hV D hD hne
    exact eventually_closed_chart_in_anchored_ball A htan hT hε hzero B hρ hS (K (i j))
      (hK _) V hV hD hne
  have all : ∀ᶠ n in atTop, IsLocalDiffeomorphOn I₄ I₄ ∞ (s n) W ∧ InjOn (s n) W ∧
      MapsTo (s n) W (Br n) := by
    filter_upwards [hs, Filter.eventually_all.mpr hcap] with n hn hcn
    refine ⟨hn.1, hn.2.1, ?_⟩
    intro z hz
    obtain ⟨j, x, hx, heq⟩ := mem_iUnion.mp (hn.2.2 (mem_image_of_mem _ hz))
    exact heq ▸ hcn j x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp all
  let j (n : ℕ) := n + N
  have hj (n : ℕ) := hN (j n) (Nat.le_add_left ..)
  let F₀ (n : ℕ) (z : W) := s (j n) z
  have hF (n : ℕ) : IsLocalDiffeomorph I₄ I₄ ∞ (F₀ n) :=
    isLocalDiffeomorph_restrict_open W (hj n).1
  have hFi (n : ℕ) : Function.Injective (F₀ n) := fun x y h =>
    Subtype.ext ((hj n).2.1 x.2 y.2 h)
  let Φ (n : ℕ) := Ψ (j n) ∘ F₀ n
  have hf (n : ℕ) : IsLocalDiffeomorph I₄ I₄ ∞ (Φ n) :=
    fun z => ((hF n) z).comp (K := I₄) (P := M) ((Ψ (j n)).isLocalDiffeomorphAt I₄ I₄ ∞
      ((hctrl _).1 ((hj n).2.2 z.2)))
  have hσ : StrictMono j := fun _ _ h => Nat.add_lt_add_right h N
  have Hclosed := intrinsic_convergence_of_marked_sheet W (fun n => G (j n))
    (cylinderSliceMetric ⟨u, hu⟩) (fun n => s (j n)) roundPolarDiffeomorph.symm
    (fun n => (hj n).1) (roundBandInverse_isLocalDiffeomorphOn a c) (hclosed.comp_subseq hσ)
  refine ⟨N, Φ, hf, fun n x y heq => hFi n ((Ψ (j n)).injOn
    ((hctrl _).1 ((hj n).2.2 x.2)) ((hctrl _).1 ((hj n).2.2 y.2)) heq), ?_, ?_⟩
  swap
  · intro V hVW hm
    filter_upwards [hσ.tendsto_atTop.eventually hm] with n hn
    obtain ⟨y,hy,he⟩ := hn
    exact ⟨⟨y,hVW hy⟩,hy,(congrArg (Ψ (j n)) he).trans (A (k (j n))).comparison_mark⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I₄ W.isOpen)
  apply MetricCInfConvergenceOnCompacts.of_stage_relative
    (B := fun n => localPullMetric (G (j n)) (F₀ n) (hF n)) Hclosed
  intro D _ p δ hδ
  filter_upwards [(ho.comp (hk.comp hσ.tendsto_atTop)).eventually_ge_atTop p,
    (hε.comp (hk.comp hσ.tendsto_atTop)).eventually_lt_const hδ] with n hn hδn z _ a ha
  obtain ⟨D⟩ := (hctrl (j n)).2
  exact (D.metricDerivNorm_comp_localPull (hctrl _).1 (F₀ n) (hF n) (hFi n)
    (fun z => (hj n).2.2 z.2) (hf n) a (ha.trans hn) z).trans hδn.le

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
