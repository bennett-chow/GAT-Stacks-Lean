/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensityLaw
import RicciFlow.VolumeDichotomy.ClosedOriginalOuterCutoffSequence
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasCompactCutoff
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasInnerCutoffCost
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasKernelCutoffPlateau
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasKernelCutoff

/-! # Signed density comparison on the original closed-limit atlas

The physical inner shell contributes a square-root error. For each fixed
outer window it vanishes first. The outer and compact exhaustion costs
then vanish against the mass of the actual transition measures.
-/
noncomputable section
open Set Function Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.SmoothKernel Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Along every signed pole interval satisfying the intrinsic kernel
transport equation, the actual earlier density has constant law. All three
cutoff estimates use the same stable selected atlas. -/
theorem original_density_law_of_signed_kernel_transport
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full conc (σ ∘ κ) = P.originalSelectedSmoothLocus full conc σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
      ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_,interior_subset ht⟩) = z)
    (terminal : Q.flow.Slice ⟨h,full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h)
    (w : (closedLimitStrictPast Q full).Slice s) :
    let F := (P.originalOpenPairs none).flow
    let τ : (P.originalOpenPairs none).times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let V := P.originalAtlasSliceDomain σ K s 4
    let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
    let g := (SliceManifold.metric F s 4).restrictOpen V
    ∀ (u : V → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u → (∀ x, normGradSqFun g u x = 1) →
      (∀ x, laplacian (LeviCivita g) g u x = 0) → ∀ (p : ℝ → F.SpaceTime)
      (before : ∀ q, (s : ℝ) < (p q).time) (J : Set ℝ), IsOpen J → ∀ a b : ℝ, a ≤ b →
      Icc a b ⊆ J →
      let k (q : ℝ) (x : V) := F.regularPartHeatKernel (p q) (x.val : F.regularPart)
      let ν (q : ℝ) := (F.kernel τ (p q).time (before q).le (p q).point).comap e
      ClosedLineKernelTransport g u J k → (ν a).map (k a) = (ν b).map (k b) := by
  classical
  intro F τ V e g u su unit harm p before J hJ a b hab segment k ν transport
  have ord := (P.original_strict_past_setting full conc).ordConnected_times none
  have many := P.originalOpenPairs_nontrivial full none
  have earlier (t : ℝ) (ht : t ∈ (P.originalOpenPairs none).times) :
      ∃ t' ∈ (P.originalOpenPairs none).times, t' < t :=
    ⟨t-1,(P.originalOpenPairs_times full none).ge ((sub_lt_self t one_pos).trans ht.1),
      sub_lt_self t one_pos⟩
  let : SigmaCompactSpace (SliceManifold F s 4) := SliceManifold.sigmaCompactSpace ord many
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 4) V.isOpen)
  let r (j : ℕ) := ((j : ℝ≥0)+1)⁻¹
  have pos (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have shrink : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0) := by
    simpa [r,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let hH : Q.flow.IsHConcentrated (bamlerHn 4) := dim ▸ conc
  obtain ⟨χ,sχ,uχ,grad,level,_⟩ := P.original_kernel_integral_of_spatial_atlas_cutoffs dim
    full pole hH h17 hthree σ hσ K s (fun j => (r j : ℝ)) (fun j => (pos j : 0 < r j)) shrink
  obtain ⟨β,A,O,smallO,posO,sβ,uβ,oneβ,window,dβ⟩ :=
    P.original_outer_cutoffs_with_vanishing_signed_derivative full conc terminal s w 4 V
  let D := 12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hD : 0 < D := mul_pos (by norm_num)
    (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  choose B hB l hl cost using fun R => P.original_selected_atlas_inner_cutoff_cost
    full conc dim pole h17 hthree σ hσ stable K terminal s (A R)
  let S (R j : ℕ) := B R * D * Real.sqrt (r j)
  have small (R : ℕ) : Tendsto (S R) atTop (𝓝 0) := by
    simpa [S] using (Real.continuous_sqrt.continuousAt.tendsto.comp shrink).const_mul (B R * D)
  have oneχ := P.original_spatial_radius_cutoffs_eventually_one_ae dim full pole hH h17 hthree
    σ hσ K s _ shrink χ (fun i y ht x eq j => (level i y ht x eq j).2)
  have fullχ (q : ℝ) :
      ∀ᵐ x ∂(@Measure.comap V _ (borel V) _ e
        (F.kernel τ (p q).time (before q).le (p q).point)), ∀ᶠ j in atTop, χ j x = 1 := by
    let μ := F.kernel τ (p q).time (before q).le (p q).point
    have transfer (m : MeasurableSpace V) (eqn : m = borel V)
        (hc : ∀ᵐ x ∂(@Measure.comap V _ m _ e μ), ∀ᶠ j in atTop, χ j x = 1) :
        ∀ᵐ x ∂(@Measure.comap V _ (borel V) _ e μ), ∀ᶠ j in atTop, χ j x = 1 := by
      subst m
      exact hc
    exact transfer _ borel_comap.symm (oneχ ⟨(p q).time,(p q).time.2.2⟩ (before q) (p q).point)
  apply closedRegularSlice_density_law_of_cutoff_transport ord many earlier τ p before 4 V u su
    hJ hab segment χ β sχ sβ uχ uβ S small O smallO posO harm transport
    (fun _ _ => .of_forall oneβ) (fun q _ => fullχ q)
    (dβ u unit)
  · intro R j C hc T ht
    exact P.original_compact_cutoff_with_small_signed_derivative full conc pole σ hσ stable K
      cover τ dim (r j) (pos j) (χ j) (β R) u (uχ j) (uβ R) unit
      (fun i z hz x eq => (level i z hz x eq j).1) C hc T ht
  · intro R
    have near := shrink.eventually (Iio_mem_nhds (show (0 : ℝ) < (l R : ℝ) from hl R))
    filter_upwards [near] with j hj
    intro ψ W Y cψ rangeψ cW nonneg bound
    have packed := cost R (r j) (pos j) hj s u (χ j) ψ (β R) W Y D su unit (sχ j) (uχ j)
      (grad j) (fun i y ht x eq => by
        simpa only [ENNReal.ofReal_coe_nnreal,← NNReal.coe_ofNat,← NNReal.coe_mul] using
          level i y ht x eq j) cψ
      (fun x => (abs_of_nonneg (rangeψ x).1).trans_le (rangeψ x).2) (sβ R).continuous
      (fun x => (abs_of_nonneg (uβ R x).1).trans_le (uβ R x).2)
      (fun x hx => by
        have eq := congrArg (fun z : F.SpaceTime =>
          (⟨⟨z.time,z.time.2.1⟩,z.point⟩ : (closedLimitStrictPast Q full).SpaceTime))
            (SliceManifold.mk_toSlice τ.2 x.val)
        exact (congrArg (· ∈ closedPastPoleCoverWindow Q full terminal s (A R)) eq).mp
          (window R x hx)) cW nonneg bound hD.le
    exact ⟨packed.1,packed.2.trans_eq (by dsimp [S]; ring)⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
