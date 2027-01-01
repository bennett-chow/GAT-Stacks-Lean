/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalVaryingOpenRows
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowAtlas

/-! # A single original comparison atlas over the entire strict past

Remove both endpoints of each finite approximating slab and only the pole
time from the ancient limit. Every compact time band is eventually present,
so the native smooth-convergence atlas theorem applies directly to these
rows. Its subsequence and mutual heat kernels work across different bands.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Strict interiors of the actual source time domains, with the full ancient
strict past on the limiting row. -/
def originalOpenTimes (o : Option ℕ) : Set ℝ :=
  o.elim (Iio h) (fun i => Ioo (-((P.depth i : ℝ) + 1)) h)

theorem originalOpenTimes_subset (o : Option ℕ) :
    P.originalOpenTimes o ⊆
      o.elim (Iic h) (fun n => (closedPoleSlab (P.depth n) h hh).carrier) := by
  cases o with
  | none => exact Iio_subset_Iic_self
  | some i => exact Ioo_subset_Icc_self

/-- The prescribed ancient family restricted to its respective open domains. -/
abbrev originalOpenPairs (o : Option ℕ) :=
  (P.poleRows o).restrict (P.originalOpenTimes_subset o)

/-- The ambient spaces and embeddings of the original comparison at strict
past times, kept on each row as soon as that row exists there. -/
abbrev originalOpenComparison :=
  originalRestrictedRowCorrespondence P.poleRows P.comparison P.originalOpenTimes_subset
    (show P.originalOpenTimes none ⊆ Iic h from Iio_subset_Iic_self)

theorem originalOpenPairs_times (full : Q.times = Iic h) (o : Option ℕ) :
    (P.originalOpenPairs o).times = P.originalOpenTimes o := by
  apply inter_eq_left.mpr
  cases o with
  | none => change Iio h ⊆ Q.times; rw [full]; exact Iio_subset_Iic_self
  | some i => exact Ioo_subset_Icc_self

/-- All strict-past times of the limit belong to one native convergence
setting, with precisely the original convergent row sequence. -/
theorem original_strict_past_setting (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) :
    Setting P.originalOpenPairs P.originalOpenComparison ∅ (bamlerHn (Module.finrank ℝ E)) := by
  constructor
  · intro o
    cases o with
    | none => exact ordConnected_Iio
    | some _ => exact ordConnected_Ioo
  · intro o
    exact (P.originalOpenPairs_times full o).ge
  · intro i
    apply IsIntrinsic.isAlmostAlwaysIntrinsic
    intro t
    exact closedPoleHeatPair_intrinsic hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
      ⟨t, t.2.2⟩
  · intro o
    apply IsHConcentrated.restrict _ _ inter_subset_right
    cases o with
    | none => exact hH
    | some i => exact (P.row_concentrated_singleton i).1
  · rintro (_ | i) t ht
    · exact ⟨t - 1, by change t - 1 < h; change t < h at ht; linarith, by linarith⟩
    · obtain ⟨s, h₁, h₂⟩ := exists_between ht.1
      exact ⟨s, ⟨h₁, h₂.trans ht.2⟩, h₂⟩
  · rfl
  · apply originalVaryingRows_converge _ _ _ _ P.converges
    intro a b hab
    have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp P.depth_tendsto
    filter_upwards [hd.eventually (eventually_gt_atTop (-a))] with i hi
    intro t ht
    change -((P.depth i : ℝ) + 1) < t ∧ t < h
    exact ⟨by linarith [ht.1], hab ht⟩
  · intro t ht
    obtain ⟨s, hs, sh⟩ := exists_between (show t < h from ht.1)
    exact (hs.not_ge (ht.2 sh)).elim

/-- One countable physical atlas covers the strict-past smooth-convergence
locus. Its chart transitions and two-point heat-kernel convergence on every
pair of charts use the same strictly increasing map of original rows. -/
theorem exists_common_atlas_on_original_strict_past (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) :
    ∃ (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
      (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
      (hc : RegularPartsCompatible P.originalOpenPairs) (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅),
        (∀ w ∈ smoothSet P.originalOpenComparison ∅ hI hIn hc,
          ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (w.time : ℝ) ∈ interior (K i).lim.times,
            (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = w) ∧
        (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
        (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧ (∀ i, TimewiseTendsto (K i)) := by
  have hS := P.original_strict_past_setting full hH
  have hI := hS.ordConnected_times
  have hIn (o : Option ℕ) : (P.originalOpenPairs o).times.Nontrivial := by
    rw [P.originalOpenPairs_times full]
    cases o with
    | none => exact (Iio_infinite h).nontrivial
    | some i =>
      apply (Ioo_infinite _).nontrivial
      have := Nat.cast_nonneg (α := ℝ) (P.depth i)
      linarith
  let hc := hS.regularPartsCompatible'
  obtain ⟨σ, hσ, ι, hι, K, hcov, _, htrans, hkernel, htime, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hc id strictMono_id
  refine ⟨hI, hIn, hc, σ, hσ, ι, hι, K, ?_, htrans, hkernel, htime⟩
  intro w hw
  obtain ⟨s, hws, sh⟩ := exists_between (show (w.time : ℝ) < h from w.time.2.1)
  have inAtlas : w ∈ ⋃ i, range (K i).lim.toSpaceTime := by
    rw [hcov]
    exact ⟨hw, s, sh, hws⟩
  obtain ⟨i, ⟨⟨y, t⟩, he⟩⟩ := mem_iUnion.mp inAtlas
  have et : (t : ℝ) = w.time :=
    congrArg (fun z : (P.originalOpenPairs none).flow.SpaceTime => (z.time : ℝ)) he
  have member : (w.time : ℝ) ∈ (K i).lim.times := by rw [← et]; exact t.2
  refine ⟨i, y, (hopen i).interior_eq.symm ▸ member, ?_⟩
  exact (congrArg (fun v => (K i).lim.toSpaceTime (y, v))
    (show (⟨(w.time : ℝ), member⟩ : (K i).lim.times) = t from Subtype.ext et.symm)).trans he

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
