/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicActionEnergy
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCurveKernelLower
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGrowth

/-! # A pointwise bound for the ordinary heat kernel along a calibrated trajectory -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 650000 in
-- The pullback comparison and the backward clock use dependent tangent spaces at both endpoints.
/-- On a compact subinterval of a calibrated trajectory, the actual ordinary two-point
kernel is bounded below by the action estimate in terms of the starting potential and age.
The original comparison maps supply the closed paths. -/
theorem tangent_regular_characteristic_kernel_lower {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (hpairs : HeatKernelPairTendsto K K) (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) (γ : ℝ → V)
    {l u s t : ℝ} (lt' : l < t) (ts : t < s) (su : s < u)
    (inside : Ioo l u ⊆ interior K.lim.times)
    (smooth : ∀ q ∈ Ioo l u, MDifferentiableAt 𝓘(ℝ) (𝓡 K.lim.dim) γ q) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (q : ℝ) := (K.lim.metric q).restrictOpen V
    let F (q : ℝ) (y : V) := -Real.log (v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    let later := K.lim.toSpaceTime ((γ s).val,
      ⟨s, interior_subset (inside ⟨lt'.trans ts,su⟩)⟩)
    let earlier := K.lim.toSpaceTime ((γ t).val,
      ⟨t, interior_subset (inside ⟨lt',ts.trans su⟩)⟩)
    (∀ q ∈ Ioo l u, mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ q (1 : ℝ) =
      -gradientFun (g q) (F q) (γ q)) →
    Real.exp (-(F s (γ s)/(0-s)*(s-t)/3) - (Module.finrank ℝ E : ℝ)/2 *
      Real.log (4*Real.pi*(s-t))) ≤ A.flow.regularPartHeatKernel later earlier := by
  intro A hI v g F later earlier ode
  have hs : s ∈ Ioo l u := ⟨lt'.trans ts,su⟩
  have past : s < 0 :=
    ((htimes none).le (K.lim.times_subset (interior_subset (inside hs)))).2.trans_le hb
  let c := (l+t)/2
  let d := (s+u)/2
  have lc : l < c := by dsimp only [c]; linarith
  have ct : c < t := by dsimp only [c]; linarith
  have sd : s < d := by dsimp only [d]; linarith
  have du : d < u := by dsimp only [d]; linarith
  let θ (r : ℝ) := min d (max c (s-r))
  have time_mem (r : ℝ) : θ r ∈ Ioo l u := by
    exact ⟨lt_min (lc.trans (ct.trans (ts.trans sd))) (lc.trans_le (le_max_left _ _)),
      (min_le_left _ _).trans_lt du⟩
  have clock_cont : Continuous θ := by unfold θ; fun_prop
  have inband {r : ℝ} (hr : r ∈ Icc 0 (s-t)) : s-r ∈ Icc t s :=
    ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
  have near {r : ℝ} (hr : r ∈ Icc 0 (s-t)) : θ =ᶠ[𝓝 r] fun z => s-z := by
    have open' : IsOpen {z : ℝ | s-z ∈ Ioo c d} :=
      isOpen_Ioo.preimage (continuous_const.sub continuous_id)
    filter_upwards [open'.mem_nhds ⟨ct.trans_le (inband hr).1,(inband hr).2.trans_lt sd⟩] with z hz
    exact (min_eq_right (show max c (s-z) ≤ d from max_le
      (ct.trans (ts.trans sd)).le hz.2.le)).trans (max_eq_right hz.1.le)
  let w (q : ℝ) := mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ q (1 : ℝ)
  have cont : Continuous (γ ∘ θ) := continuous_iff_continuousAt.mpr
    (fun r => (smooth _ (time_mem r)).continuousAt.comp (clock_cont.continuousAt))
  let B := F s (γ s)/(0-s)
  have cost := P.tangent_regular_characteristic_curvature_speed_energy hε hgood hb htimes σ hσ K V W
    anchor γ isOpen_Ioo isPreconnected_Ioo inside smooth ode s hs
  have bound := P.original_window_kernel_lower_along_regular_curve hb htimes σ hσ K hpairs V
    (B := B) (C := B) ts (fun q hq => inside ⟨lt'.trans_le hq.1,hq.2.trans_lt su⟩)
    (γ ∘ θ) cont (fun r => -w (θ r)) (by
      intro r hr
      have clock := (((hasDerivAt_id r).const_sub s).congr_of_eventuallyEq
        (near ⟨hr.1,hr.2.le⟩)).hasFDerivAt.hasMFDerivAt
      apply ((smooth _ (time_mem r)).hasMFDerivAt.comp r clock).congr_mfderiv
      ext
      change mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ (θ r) ((1 : ℝ) * (-1 : ℝ)) = (1 : ℝ) • (-w (θ r))
      rw [one_mul,one_smul]
      exact map_neg _ (1 : TangentSpace 𝓘(ℝ) (θ r))) (by
      intro r hr
      have eq : θ r = s-r := (near ⟨hr.1.le,hr.2.le⟩).eq_of_nhds
      obtain ⟨_,cap⟩ := cost (θ r) (time_mem r)
      have energy := cap (0-s) (sub_pos.mpr past)
        (by rw [eq]; linarith only [hr.1] : 0-s ≤ 0-θ r)
      have nn := P.tangent_regular_chart_scalar_nonnegative hε hgood hb htimes σ hσ K V
        (inside (time_mem r)) (γ (θ r))
      dsimp only [Function.comp_apply]
      rw [← eq]
      simp only [map_neg,neg_apply,neg_neg]
      exact ⟨by linarith only [nn,energy],energy⟩)
  have beg : θ 0 = s :=
    (near (left_mem_Icc.mpr (sub_nonneg.mpr ts.le))).eq_of_nhds.trans (sub_zero _)
  have last : θ (s-t) = t :=
    (near (right_mem_Icc.mpr (sub_nonneg.mpr ts.le))).eq_of_nhds.trans (by ring)
  simpa only [Function.comp_apply,beg,last] using bound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
