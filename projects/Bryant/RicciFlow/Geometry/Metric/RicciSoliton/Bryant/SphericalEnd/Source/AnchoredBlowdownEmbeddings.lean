/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownCapture
import RicciFlow.Geometry.Metric.Convergence.CapturedPullback
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! # Actual spatially smooth charts into the steady soliton at a regular tangent -/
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
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)

variable [T2Space M] (ho : Tendsto order atTop atTop)

set_option maxHeartbeats 850000 in
-- Three time-dependent chart maps must have the same point, time, and tangent-space indices.
include hρ hS ho in
/-- Any relatively compact open chart piece with closure in a relatively compact
connected region embeds smoothly in the actual steady soliton at the prescribed
second dilations. Its pullback metrics converge with all spatial derivatives
in the fixed intrinsic metric at the chosen limit time. -/
theorem exists_steady_embeddings_of_chart_core (ht : u ∈ interior K.lim.times)
    (U V : TopologicalSpace.Opens K.lim.Carrier) [SigmaCompactSpace U] [PathConnectedSpace V]
    (hU : (U : Set K.lim.Carrier).Nonempty) (hK : IsCompact (closure (U : Set K.lim.Carrier)))
    (hUV : closure (U : Set K.lim.Carrier) ⊆ V)
    (hV : IsCompact (closure (V : Set K.lim.Carrier))) :
    let k := B.index ∘ ρ
    let Φ n : U → M := fun z => (A (k n)).comparison (B.chartPointAt K n (sliceTime A (k n)) z)
    ∃ N : ℕ, ∃ Hloc : ∀ n, IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (Φ (n + N)),
      (∀ n, Function.Injective (Φ (n + N))) ∧
      MetricCInfConvergenceOnCompacts
        (fun n => localPullMetric (scaleMetric ((d (k (n + N)) : ℝ) ^ 2)
          (sq_pos_of_pos (hd (k (n+N)))) g) (Φ (n + N)) (Hloc n))
        ((K.lim.metric u).restrictOpen U) ((K.lim.metric u).restrictOpen U) := by
  intro k Φ
  let L : Set V := Subtype.val ⁻¹' closure (U : Set K.lim.Carrier)
  have hL : IsCompact L := Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (fun z hz => ⟨⟨z,hUV hz⟩,rfl⟩)
  have him : (Subtype.val '' L : Set K.lim.Carrier) = closure (U : Set K.lim.Carrier) :=
    image_preimage_eq_of_subset (fun z hz => ⟨⟨z,hUV hz⟩,rfl⟩)
  have hne : (interior (Subtype.val '' L : Set K.lim.Carrier)).Nonempty := by
    rw [him]
    exact hU.mono (U.isOpen.subset_interior_iff.mpr subset_closure)
  have hcap := eventually_closed_chart_in_anchored_ball A htan hT hε hzero B hρ hS K ht V hV hL hne
  have hk := (B.strictMono.comp hρ).tendsto_atTop
  let r n := sliceTime A (k n)
  let F n := B.chartPointAt K n (r n)
  let FU n := F n ∘ (Subtype.val : U → K.lim.Carrier)
  let G n := (R).physicalMetricFamily (k n) (r n)
  let Lg n := (K.pulledMetricAt n (r n)).restrictOpen U
  let Br n := riemannianClosedBallOf (M := S.Space) (G n) (A (k n)).mark
    ((A (k n)).radius + T (k n))
  have hr : Tendsto r atTop (𝓝 u) := (tendsto_sliceTime A hε).comp hk
  have hu : u < 0 := by
    have hs := interior_mono K.lim.times_subset ht
    change u ∈ interior (Iic (0 : ℝ)) at hs
    simpa only [interior_Iic,mem_Iio] using hs
  obtain ⟨x,hx⟩ := hU
  have hevent : ∀ᶠ n in atTop, (∀ z, FU n z ∈ Br n) ∧ Function.Injective (FU n) ∧
      ∃ h : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (FU n),
        localPullMetric (G n) (FU n) h = Lg n := by
    filter_upwards [hcap,B.eventually_chartPointAt_pullMetric K ht hr x] with n hn hf
    have hi := isLocalDiffeomorph_subtype_val (I := 𝓡 K.lim.dim) U
    obtain ⟨hinj,hf,hg⟩ := hf
    refine ⟨fun z => hn ⟨z.val,hUV (subset_closure z.2)⟩ (subset_closure z.2),
      hinj.comp Subtype.val_injective,fun z => IsLocalDiffeomorphAt.comp
        (K := I₄) (M := U) (N := K.lim.Carrier) (P := S.Space) (hi z) (hf _),?_⟩
    dsimp only [FU,Lg]
    refine (localPullMetric_comp (I := 𝓡 K.lim.dim) (J := 𝓡 K.lim.dim) (K := I₄)
      (G n) (F n) (Subtype.val : U → K.lim.Carrier) hf hi _).symm.trans ?_
    exact (congrArg (fun h => localPullMetric h (Subtype.val : U → K.lim.Carrier) hi) hg).trans
      (localPullMetric_subtype_val _ U)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  let i n := n+N
  have ht' (n : ℕ) := hN (i n) (Nat.le_add_left _ _)
  let trg n := scaleMetric ((d (k n) : ℝ)^2) (sq_pos_of_pos (hd (k n))) g
  have hctrl (n : ℕ) : Br n ⊆ (A (k n)).comparison.source ∧
      Nonempty (MapMetricApproximationOn (Br n) (ε (k n)) (order (k n))
        (A (k n)).comparison (G n) (trg n)) := by
    have hh : G n = _ := retainedTime_metric A htan hT hε hzero hu (k n)
    dsimp only [Br]
    rw [hh]
    exact (A (k n)).control
  have hl (n : ℕ) : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (Φ (i n)) :=
    fun z => IsLocalDiffeomorphAt.comp (K := I₄) (M := U) (N := S.Space) (P := M)
      ((ht' n).2.2.choose z) ((A (k (i n))).comparison.isLocalDiffeomorphAt I₄ I₄ ∞
        ((hctrl _).1 ((ht' n).1 z)))
  refine ⟨N,hl,fun n x y h => (ht' n).2.1 (by
    apply (A (k (i n))).comparison.injOn ((hctrl _).1 ((ht' n).1 x))
      ((hctrl _).1 ((ht' n).1 y)) h),?_⟩
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_right h N
  have hG := ((K.metricCInf_at_tendsto_time ht hr).restrictOpen U).comp_subseq hi
  apply MetricCInfConvergenceOnCompacts.of_stage_relative (B := fun n => Lg (i n)) hG
  intro L' _ p δ hδ
  filter_upwards [(ho.comp (hk.comp hi.tendsto_atTop)).eventually_ge_atTop p,
    (hε.comp (hk.comp hi.tendsto_atTop)).eventually_lt_const hδ] with n hn hsmall z _ j hj
  obtain ⟨D⟩ := (hctrl (i n)).2
  have hh := D.metricDerivNorm_comp_localPull (hctrl _).1 (FU (i n))
    (ht' n).2.2.choose (ht' n).2.1 (ht' n).1 (hl n) j (hj.trans hn) z
  dsimp only at hh
  rw [(ht' n).2.2.choose_spec] at hh
  exact hh.trans hsmall.le

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
