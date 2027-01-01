/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPhysicalMetric
import RicciFlow.VolumeDichotomy.ClosedSliceTransitionPullback
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterVolume

/-! # The changes of charts on the actual approximating closed slices

On each overlap, both chart maps take values in the same original closed row.
Their transition is an isometry of the two pulled metrics. The transition
points approach the prescribed limiting transition on the comparison ball.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Function RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The transition on a genuine overlap carries the pulled metric of one
stage chart to that of the other. Its spatial approximation uses the balls
and the subsequence of the native atlas. -/
theorem original_window_isometric_transitions {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (hAB : TransitionsTendstoId A B) {t : ℝ} (hA : t ∈ A.lim.times) (hB : t ∈ B.lim.times)
    (p : A.lim.Carrier) (q : B.lim.Carrier)
    (hpq : A.lim.toSpaceTime (p, ⟨t, hA⟩) = B.lim.toSpaceTime (q, ⟨t, hB⟩)) :
    ∀ η > 0, ∃ r > 0,
      let U : Opens A.lim.Carrier := ⟨riemannianBallOf (A.lim.metric t) p r,
        isOpen_riemannianBallOf _ _ _⟩
      let V : Opens B.lim.Carrier := ⊤
      ∀ᶠ i in atTop, ∃ h₁ : t ∈ (A.chart i).times, ∃ h₂ : t ∈ (B.chart i).times,
        let e₁ (y : U) : N := ((A.chart i).slice ⟨t, h₁⟩ (A.toCarrier i y.val)).val
        let e₂ (y : V) : N := ((B.chart i).slice ⟨t, h₂⟩ (B.toCarrier i y.val)).val
        ∃ ha : IsLocalDiffeomorph (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ e₁,
        ∃ hb' : IsLocalDiffeomorph (𝓡 B.lim.dim) 𝓘(ℝ, E) ∞ e₂,
        ∃ φ : U → V, ∃ hφ : IsLocalDiffeomorph (𝓡 A.lim.dim) (𝓡 B.lim.dim) ∞ φ,
          e₂ ∘ φ = e₁ ∧
          localPullMetric (localPullMetric (P.metric (σ i) t) e₂ hb') φ hφ =
            localPullMetric (P.metric (σ i) t) e₁ ha ∧
          ∀ y : U, ∃ z : B.lim.Carrier,
            A.lim.toSpaceTime (y.val, ⟨t, hA⟩) = B.lim.toSpaceTime (z, ⟨t, hB⟩) ∧
            riemannianEDistOf (B.lim.metric t) (φ y).val z < ENNReal.ofReal η := by
  intro η hη
  obtain ⟨r, hr, htra⟩ := hAB p q t hA hB hpq η hη
  refine ⟨r, hr, ?_⟩
  intro U V
  let : Nonempty U := ⟨⟨p, by
    change riemannianEDistOf (A.lim.metric t) p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr⟩⟩
  let : Nonempty V := ⟨⟨q, mem_univ _⟩⟩
  filter_upwards [P.original_window_physical_pullback_metric hbh htimes σ hσ A,
    P.original_window_physical_pullback_metric hbh htimes σ hσ B, htra] with i hrow₁ hrow₂ hi
  obtain ⟨h₁, he₁⟩ := hrow₁.choose_spec t hA
  obtain ⟨h₂, he₂⟩ := hrow₂.choose_spec t hB
  refine ⟨h₁, h₂, ?_⟩
  intro e₁ e₂
  obtain ⟨ha, _, _⟩ := he₁ U
  obtain ⟨hb', hinj, _⟩ := he₂ V
  have rep (y : U) : ∃ (v : V) (z : B.lim.Carrier), e₁ y = e₂ v ∧
      A.lim.toSpaceTime (y.val, ⟨t, hA⟩) = B.lim.toSpaceTime (z, ⟨t, hB⟩) ∧
      riemannianEDistOf (B.lim.metric t) v.val z < ENNReal.ofReal η := by
    obtain ⟨v, z, _, _, hs, hlim, hdist⟩ := hi y.val y.property
    refine ⟨⟨v, mem_univ _⟩, z, ?_, hlim, hdist⟩
    exact congrArg (fun z : (restrictFamily P.poleRows (Ioo a b) (some (σ i))).flow.SpaceTime =>
      z.point.val) hs
  have hsub : range e₁ ⊆ range e₂ := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨v, _, eq, _, _⟩ := rep y
    exact ⟨v, eq.symm⟩
  obtain ⟨φ, hφ, hcomm, _, hg⟩ := closedSlice_exists_isometric_transition e₁ e₂ ha hb' hinj hsub
  refine ⟨ha, hb', φ, hφ, hcomm, hg _, ?_⟩
  intro y
  obtain ⟨v, z, hv, hlim, hdist⟩ := rep y
  have he : φ y = v := hinj ((congrFun hcomm y).trans hv)
  exact ⟨z, hlim, he.symm ▸ hdist⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
