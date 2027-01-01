/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedPresentation
import RicciFlow.VolumeDichotomy.TangentRebasedPair

/-! # Native convergence of the closed rows at a new interior pole -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Reindex the entire original presentation, including its correspondence
and its entropy anchor, along the same increasing tail. -/
def ClosedNoncollapsedLimitPresentation.subsequence {h L₀ : ℝ} {hh : 0 ≤ h}
    {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q where
  depth := P.depth ∘ σ
  depth_tendsto := P.depth_tendsto.comp hσ
  metric i := P.metric (σ i)
  ricciFlow i := P.ricciFlow (σ i)
  pole i := P.pole (σ i)
  comparison := varyingReindex P.comparison σ
  converges := P.converges.varyingSubsequence hσ
  entropy := hσ.eventually P.entropy

/-- One specified pole in a concentrated closed-source limit gives actual
approximating poles, with a native convergent based family at each fixed
length scale. The pole-time endpoint is missing from both strict pasts. -/
theorem exists_rebasedClosed_convergent_poles
    {h L₀ : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (b : Q.times) (z : Q.flow.Slice b)
    (hmem : ∀ i, (b : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier) :
    let A := fun i => closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
    ∃ xs : ∀ i, (A i).flow.Slice ⟨b,hmem i⟩, ∀ (c : ℝ≥0) [NeZero c],
      let X := fun i => (A i).flow.rescaledPointedPair ⟨b,hmem i⟩ (xs i) c
      let T := normalizedPastPair Q b z c
      ∃ C : Correspondence.{u,u} (fun o => (varyingFamily X T o).flow) (Iic 0),
        ConvergesWithinOnCompacts (varyingFamily X T) C ∅ := by
  intro A
  let S := varyingFamily A Q
  have hall (o : Option ℕ) : (S o).flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := by
    cases o with
    | none => exact hH
    | some i =>
      let H : IsGreatest (closedPoleSlab (P.depth i) h hh).carrier h :=
        isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) (P.depth i); linarith)
      exact (superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth ordConnected_Icc
        (P.ricciFlow i).locallySmooth ((P.ricciFlow i).isSuperRicciFlowOn.mono interior_subset)
        H (P.pole i) (singleton_subset_iff.mpr H.1) zero_le_one
        (b := fun _ => 1) (fun _ _ => le_rfl)).1.concentrated
  let times : ∀ o, (b : ℝ) ∈ (S o).times := fun o => by cases o with
    | none => exact b.property
    | some i => exact hmem i
  obtain ⟨xs,hxs,_,D,_,_,_,hD⟩ := exists_fixedBasedPastFamily_convergence S P.comparison
    P.converges rfl hall times z
  refine ⟨fun i => xs (some i),?_⟩
  intro c hc X T
  let B := fixedBasedPastFamily S times xs
  let sh := -((c:ℝ)^2*(b : ℝ))
  obtain ⟨C,_,_,_,hC⟩ := exists_fixed_parabolic_rescaled_convergence B D hD
    (ordConnected_Iic.inter ordConnected_Iic) c sh
  let U := fun o => (B o).parabolicRescale c sh
  have hi := normalizedPastDomain_subset Q b c
  obtain ⟨C',_,_,_,hC'⟩ := exists_convergesWithinOnCompacts (varyingFamily X T) ordConnected_Iic ∅
    (by
      intro a d had ε hε
      have H := hC a d (had.trans hi)
      filter_upwards [H.2.1,H.2.2.eventually_lt_const hε] with i hdom hd
      have hsmall := (fDistance_restrict_le_fDistanceWithin (J := ∅) U C i hdom.1
        (had.trans hi) H.1).trans_lt hd
      refine ⟨hdom.1,?_⟩
      simp only [empty_inter] at hsmall ⊢
      let P₀ := (Q.pointedPast b z).shiftRescale b c
      let iso := restrictRestrictIsometry P₀ hi had
      have he : (T.restrict had).IsAEIsometricOn (P₀.restrict (had.trans hi)) ∅ :=
        ⟨iso,empty_subset _⟩
      change ((X i).restrict hdom.1).fDistance (T.restrict had) ∅ < ε
      rw [he.fDistance_eq_right]
      simpa only [U,B,fixedBasedPastFamily,hxs] using! hsmall)
  exact ⟨C',hC'⟩

/-- Every fixed normalized past of the prescribed concentrated limit has
a genuine integer-depth presentation on the same closed manifold and the
same all-poles entropy floor L. The scale can be chosen after L. -/
theorem ClosedNoncollapsedLimitPresentation.normalizedPast_presentation
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (b : Q.times) (hb : (b : ℝ) < h) (z : Q.flow.Slice b) (c : ℝ≥0) [NeZero c] :
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (normalizedPastPair Q b z c)) := by
  have hd := (tendsto_natCast_atTop_atTop.comp P.depth_tendsto :
    Tendsto (fun i => (P.depth i : ℝ)) atTop atTop)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop (-(b : ℝ))))
  let σ := fun i : ℕ => i+j
  have hσ : StrictMono σ := fun _ _ H => Nat.add_lt_add_right H j
  let P' := P.subsequence σ hσ.tendsto_atTop
  have hmem (i) : (b : ℝ) ∈ (closedPoleSlab (P'.depth i) h hh).carrier := by
    refine ⟨?_,hb.le⟩
    have H := hj (i+j) (Nat.le_add_left j i)
    change -((P.depth (i+j):ℝ)+1) ≤ (b : ℝ)
    change -(b : ℝ) < (P.depth (i+j) : ℝ) at H
    linarith
  obtain ⟨xs,H⟩ := exists_rebasedClosed_convergent_poles P' hH b z hmem
  obtain ⟨C,hC⟩ := H c
  exact exists_rebasedClosedPresentation_of_native_convergence P' (hσ.tendsto_atTop.eventually hN)
    hb hmem xs c _ C hC

end RicciFlow.VolumeDichotomy
