/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalOffDiagonalActionOnOneChart
import RicciFlow.VolumeDichotomy.ClosedRegularCharacteristicKernelLower

/-! # Comparing two positive ages on a physical negative-gradient characteristic -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 750000 in
-- The scalar identity and the backward derivative use the same dependent tangent space.
/-- Along any segment with a calibrated coordinate representation, the two-point action is
monotone at positive ages for a fixed later pole in any prescribed comparison chart.
The conserved potential controls the cost uniformly across each chart change. -/
theorem tangent_fixed_pole_action_on_calibrated_segment
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (selfsim : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {l u : ℝ} (hu : u ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo l u) o).times = Ioo l u)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo l u) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo l u)).reindex
        (Option.map σ)) ∅) (pair : HeatKernelPairTendsto A B)
    (p : A.lim.Carrier) {T : ℝ} (ht : T ∈ A.lim.times)
    (U : Opens B.lim.Carrier) [SigmaCompactSpace U] (W : ℝ)
    (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) (γ : ℝ → U) {J : Set ℝ}
    (op : IsOpen J) (pre : IsPreconnected J) (inside : J ⊆ interior B.lim.times)
    (smooth : ∀ q ∈ J, MDifferentiableAt 𝓘(ℝ) (𝓡 B.lim.dim) γ q)
    {a b : ℝ} (pos : 0 < a) (ab : a < b) (band : Icc (T - b) (T - a) ⊆ J) :
    let R := restrictFamily P.poleRows (Ioo l u) none
    let n := (Module.finrank ℝ E : ℝ)
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun B.lim id (nonterminalDensity hI R.conjugate)
    let g (q : ℝ) := (B.lim.metric q).restrictOpen U
    let f (q : ℝ) (y : U) := -Real.log (v (q,y.val)) -
      n / 2 * Real.log (4 * Real.pi * (0 - q)) - W
    let source := A.lim.toSpaceTime (p,⟨T,ht⟩)
    let k (r : ℝ) (hr : T - r ∈ J) := R.flow.regularPartHeatKernel source
      (B.lim.toSpaceTime ((γ (T - r)).val,⟨T - r,interior_subset (inside hr)⟩))
    let ord := sub_le_sub_left ab.le T
    (∀ q ∈ J, mfderiv 𝓘(ℝ) (𝓡 B.lim.dim) γ q (1 : ℝ) = -gradientFun (g q) (f q) (γ q)) →
    ∀ (q : ℝ) (_ : q ∈ J) (C : ℝ), f q (γ q) / (0 - T) ≤ C →
      closedOrdinaryKernelActionWeight n C a (k a (band (right_mem_Icc.mpr ord))) ≤
        closedOrdinaryKernelActionWeight n C b (k b (band (left_mem_Icc.mpr ord))) := by
  intro R n hI v g f source k ord ode q hq C cap
  have negative : T < 0 := ((htimes none).le (A.lim.times_subset ht)).2.trans_le hu
  let θ (r : ℝ) := T - r
  let w (z : ℝ) := mfderiv 𝓘(ℝ) (𝓡 B.lim.dim) γ z (1 : ℝ)
  have time (r : ℝ) (hr : r ∈ Icc a b) : θ r ∈ J :=
    band ⟨sub_le_sub_left hr.2 T,sub_le_sub_left hr.1 T⟩
  have energy := P.tangent_regular_characteristic_curvature_speed_energy hε selfsim hu htimes
    σ hσ B U W anchor γ op pre inside smooth ode q hq
  have cont : ContinuousOn (γ ∘ θ) (Icc a b) := fun r hr =>
    ((smooth _ (time r hr)).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  apply P.original_window_off_diagonal_action_on_regular_segment hu htimes σ hσ A B pair p ht
    pos ab (band.trans inside) U (γ ∘ θ) cont (fun r => -w (θ r)) (V := C)
  · intro r hr
    have near := time r ⟨hr.1.le,hr.2.le⟩
    have clock := ((hasDerivAt_id r).const_sub T).hasFDerivAt.hasMFDerivAt
    apply ((smooth _ near).hasMFDerivAt.comp r clock).congr_mfderiv
    ext
    change mfderiv 𝓘(ℝ) (𝓡 B.lim.dim) γ (θ r) ((1 : ℝ) * (-1 : ℝ)) = (1 : ℝ) • (-w (θ r))
    rw [one_mul,one_smul]
    exact map_neg _ (1 : TangentSpace 𝓘(ℝ) (θ r))
  · intro r hr
    have near := time r ⟨hr.1.le,hr.2.le⟩
    have age := (energy _ near).2 (0 - T) (sub_pos.mpr negative)
      (by dsimp only [θ]; linarith only [pos,hr.1])
    have nn := P.tangent_regular_chart_scalar_nonnegative hε selfsim hu htimes σ hσ B U
      (inside near) (γ (θ r))
    dsimp only [Function.comp_apply]
    simp only [map_neg,neg_apply,neg_neg]
    exact ⟨by linarith only [nn,age,cap],age.trans cap⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
