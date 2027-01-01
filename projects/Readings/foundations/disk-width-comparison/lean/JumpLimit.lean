/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ScalarComparison
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The lower limit at a jump of disk width

The comparison can be chosen separately for every tolerance and every late
incoming time. Only its degree and its distance estimate enter the comparison.
-/

open Filter Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ENNReal NNReal Manifold ContDiff
open DifferentialGeometry.PDE.RicciFlow.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

noncomputable section

namespace RicciFlow.Poincare.JumpLimit

variable {ι : Type*} {l : Filter ι} [l.NeBot]

-- BEGIN READER lower_bound
theorem lower_bound {w : ℝ} {v : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l, w ≤ (1 + ε) ^ 2 * v s) :
    ENNReal.ofReal w ≤ liminf (fun s => ENNReal.ofReal (v s)) l := by
  let m := fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2)
  have hm : Tendsto m (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous m :=
      ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).pow 2)
    simpa [m] using hc.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  let b := fun s => ENNReal.ofReal (v s)
  have ht := ENNReal.Tendsto.mul_const (b := liminf b l) hm (Or.inl one_ne_zero)
  rw [one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : ∀ᶠ s in l, ENNReal.ofReal w ≤ m ε * b s := by
    filter_upwards [h ε hε] with s hs
    exact (ENNReal.ofReal_le_ofReal hs).trans_eq (ENNReal.ofReal_mul (sq_nonneg _))
  have bound := Filter.le_liminf_of_le (f := l) (by isBoundedDefault) he
  rwa [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at bound
-- END READER lower_bound

-- BEGIN READER transfer
theorem transfer {w A B C : ℝ} {a b v : ι → ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hA : 0 < A)
    (hv : ∀ᶠ s in l, 0 ≤ v s)
    (hcost : ∀ᶠ s in l, a s * v s + b s ≤ C)
    (hjump : ENNReal.ofReal w ≤ liminf (fun s => ENNReal.ofReal (v s)) l) :
    A * w + B ≤ C := by
  let r := fun s => (C - b s) / a s
  have hr : Tendsto r l (𝓝 ((C - B) / A)) :=
    (tendsto_const_nhds.sub hb).div ha hA.ne'
  have hvr : ∀ᶠ s in l, v s ≤ r s := by
    filter_upwards [ha.eventually_const_lt hA, hcost] with s hs hc
    exact (le_div_iff₀ hs).mpr (by linarith)
  have hn : 0 ≤ (C - B) / A := ge_of_tendsto hr (hv.and hvr |>.mono fun _ h => h.1.trans h.2)
  have he : ENNReal.ofReal w ≤ ENNReal.ofReal ((C - B) / A) := by
    refine hjump.trans ?_
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp hr
    rw [← ht.liminf_eq]
    exact Filter.liminf_le_liminf (hvr.mono fun _ h => ENNReal.ofReal_le_ofReal h)
  have hw := (le_div_iff₀ hA).mp ((ENNReal.ofReal_le_ofReal_iff hn).mp he)
  linarith
-- END READER transfer

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families (scalarWeightedWidth)

-- BEGIN READER clock
theorem clock {W : ℝ → ℝ} {c τ C : ℝ} (ht : 0 < τ + c)
    (hW : ∀ᶠ s in 𝓝[<] τ, 0 ≤ W s)
    (hcost : ∀ᶠ s in 𝓝[<] τ, scalarWeightedWidth c W s ≤ C)
    (hjump : ENNReal.ofReal (W τ) ≤ liminf (fun s => ENNReal.ofReal (W s)) (𝓝[<] τ)) :
    scalarWeightedWidth c W τ ≤ C := by
  have powers (p : ℝ) : Tendsto (fun s => (s + c) ^ p) (𝓝[<] τ) (𝓝 ((τ + c) ^ p)) :=
    ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl ht.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  exact transfer (powers (-(3 / 4 : ℝ))) ((powers (1 / 4)).const_mul (8 * Real.pi))
    (Real.rpow_pos_of_pos ht _) hW hcost hjump
-- END READER clock


universe u
variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

-- BEGIN READER jump
theorem jump (o : TangentOrientationSection M) (o' : TangentOrientationSection N)
    (g : ι → SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l, ∃ f : C(M, N), orientedDegree o o' f = 1 ∧
      ∀ x y, riemannianEDistOf h (f x) (f y) ≤
        ENNReal.ofReal (1 + ε) * riemannianEDistOf (g s) x y) :
    ENNReal.ofReal (canonicalWidth h o') ≤
      liminf (fun s => ENNReal.ofReal (canonicalWidth (g s) o)) l := by
  apply lower_bound
  intro ε hε
  filter_upwards [near ε hε] with s hs
  obtain ⟨f, hd, hf⟩ := hs
  let L : ℝ≥0 := ⟨1 + ε, by positivity⟩
  have bound (x y) : riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (g s) x y := by
    rw [ENNReal.coe_nnreal_eq]
    exact hf x y
  have hw := rfs_width_lipschitz (g s) h f L bound (positiveFreeContractibleClass o)
  rw [positiveFreeContractibleClass_natural o o' f hd] at hw
  exact hw
-- END READER jump

-- BEGIN READER restart
theorem restart (o : TangentOrientationSection M) (o' : TangentOrientationSection N)
    (g : ι → SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l, ∃ f : C(M, N), orientedDegree o o' f = 1 ∧
      ∀ x y, riemannianEDistOf h (f x) (f y) ≤
        ENNReal.ofReal (1 + ε) * riemannianEDistOf (g s) x y)
    {a b : ι → ℝ} {A B C : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hA : 0 < A)
    (hcost : ∀ᶠ s in l, a s * canonicalWidth (g s) o + b s ≤ C) :
    A * canonicalWidth h o' + B ≤ C := by
  exact transfer ha hb hA (Eventually.of_forall fun s => canonicalWidth_nonneg (g s) o)
    hcost (jump o o' g h near)
-- END READER restart

-- BEGIN READER density
theorem density {ρ s : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hs : 0 ≤ s) (x y : ℝ) :
    ρ * s * Real.sqrt (x ^ 2 + ρ ^ 2 * y ^ 2) ≤ s * Real.sqrt (x ^ 2 + y ^ 2) := by
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg y)
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) hs
  · exact mul_le_of_le_one_left hs hρ'
  · apply Real.sqrt_le_sqrt
    linarith
-- END READER density

-- BEGIN READER left_limit
theorem left_limit {W : ℝ → ℝ} {c a τ : ℝ} (ha : a < τ) (hc : 0 < a + c)
    (hw : ∀ s ∈ Ioo a τ, 0 ≤ W s)
    (hm : AntitoneOn (scalarWeightedWidth c W) (Ioo a τ)) :
    ∃ L : ℝ, Tendsto W (𝓝[<] τ) (𝓝 L) := by
  let v := scalarWeightedWidth c W
  have hb : BddBelow (v '' Ioo a τ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have ht : 0 < s + c := by linarith [hs.1]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (hw _ hs))
      (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _))
  let m := sInf (v '' Ioo a τ)
  have hv : Tendsto v (𝓝[<] τ) (𝓝 m) :=
    hm.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr ha) hb
  have ht : 0 < τ + c := by linarith
  have powers (p : ℝ) : Tendsto (fun s => (s + c) ^ p) (𝓝[<] τ) (𝓝 ((τ + c) ^ p)) :=
    ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl ht.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  have h := (hv.sub ((powers (1 / 4)).const_mul (8 * Real.pi))).div
    (powers (-(3 / 4))) (Real.rpow_pos_of_pos ht _).ne'
  refine ⟨_, h.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  have hp : 0 < s + c := by linarith [hs.1]
  dsimp only [Pi.div_apply, v, scalarWeightedWidth]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hp _).ne']
-- END READER left_limit

-- BEGIN READER compare_limit
theorem compare_limit {v : ι → ℝ} {w L : ℝ}
    (hv : ∀ᶠ s in l, 0 ≤ v s) (hL : Tendsto v l (𝓝 L))
    (hj : ENNReal.ofReal w ≤ liminf (fun s => ENNReal.ofReal (v s)) l) :
    w ≤ L := by
  have hn : 0 ≤ L := ge_of_tendsto hL hv
  have ht : Tendsto (fun s => ENNReal.ofReal (v s)) l (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hL
  rw [ht.liminf_eq] at hj
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp hj
-- END READER compare_limit

-- BEGIN READER child
theorem child {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (z : ConnectedComponents (H.stage i.succ).Carrier) :
    ENNReal.ofReal (componentWidth (H.stage i.succ) (H.event i).outputMetric z
      (G.transition.child_simplyConnected z)) ≤
    liminf (fun s => ENNReal.ofReal
      (componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.base.metric s)
        (G.transition.childParent z) (hSC (G.transition.childParent z))))
        (𝓝[<] (H.time i.succ)) := by
  let := (H.stage i.castSucc).component_connected (G.transition.childParent z)
  let := (H.stage i.succ).component_connected z
  let := hSC (G.transition.childParent z)
  let := G.transition.child_simplyConnected z
  let g := fun s => (H.stage i.castSucc).componentMetric
    ((H.event i).incoming.flow.base.metric s) (G.transition.childParent z)
  let h := (H.stage i.succ).componentMetric (H.event i).outputMetric z
  apply jump (G.Parent z).orientation (G.Child z).orientation g h
  obtain ⟨f, _, hd, s₀, hs₀, ell, _, he, hdist⟩ := G.rfs_child_comparison hSC
  intro ε hε
  have hnear := he.eventually_le_const (show (1 : ℝ) < 1 + ε by linarith)
  filter_upwards [Ioo_mem_nhdsLT hs₀.2, hnear] with s hs hell
  refine ⟨f z, ?_, fun x y => (hdist z s hs x y).trans ?_⟩
  · apply (orientedDegree_eq_iff _ _ _ 1).mpr
    simpa only [one_smul] using hd z
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hell) _
-- END READER child

-- BEGIN READER interval
theorem interval {T e : ℝ} (hT : 0 ≤ T) (w : Icc (0 : ℝ) T → ℝ) (he : e ∈ Ioc (0 : ℝ) T) :
    liminf (fun s => ENNReal.ofReal (horizonExtend T hT w s)) (𝓝[<] e) =
      liminf (fun s => ENNReal.ofReal (w s))
        (𝓝[<] (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) T)) := by
  rw [← map_subtype_val_Iio he, ← liminf_comp]
  apply liminf_congr
  filter_upwards with s
  rw [Function.comp_apply, horizonExtend_apply hT w s.2]
-- END READER interval

variable (H : ObservedHistory.{u}) (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ z : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component z).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount)

include cutoff

-- BEGIN READER history
theorem history :
    ENNReal.ofReal (observedHistoryWidthValue H h0 terminal (H.time i.succ)) ≤
    liminf (fun s => ENNReal.ofReal (observedHistoryWidthValue H h0 terminal s))
      (𝓝[<] (H.time i.succ)) := by
  have he : H.time i.succ ∈ Ioc (0 : ℝ) H.horizon :=
    ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩
  unfold observedHistoryWidthValue
  rw [interval H.horizon_nonneg _ he, horizonExtend_apply H.horizon_nonneg _ ⟨he.1.le, he.2⟩]
  exact historyWidth_event_jump H parameters cutoff h0 terminal i
-- END READER history

-- BEGIN READER carry_history
theorem carry_history {c C : ℝ} (hc : 0 < c)
    (hcost : ∀ᶠ s in 𝓝[<] (H.time i.succ),
      scalarWeightedWidth c (observedHistoryWidthValue H h0 terminal) s ≤ C) :
    scalarWeightedWidth c (observedHistoryWidthValue H h0 terminal) (H.time i.succ) ≤ C := by
  have he : H.time i.succ ∈ Ioc (0 : ℝ) H.horizon :=
    ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩
  exact clock (add_pos he.1 hc)
    (Eventually.of_forall (observedHistoryWidthValue_nonneg H h0 terminal)) hcost
    (history H parameters cutoff h0 terminal i)
-- END READER carry_history

end RicciFlow.Poincare.JumpLimit
