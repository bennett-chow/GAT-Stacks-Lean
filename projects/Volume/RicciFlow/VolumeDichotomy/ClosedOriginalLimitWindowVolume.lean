/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowParabolicVolume
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.Structure.PStarSliceVolumeLimit
import RicciFlow.Bamler.MetricFlow.Centers

/-! # Ordinary source volume transferred on an original comparison window

The original closed rows give the enlarged source P-star estimate at arbitrary
centers. Native compact packing transfer then bounds the part of the limit
rectangle lying in the actual smooth convergence locus. No identification of
that locus with the whole intrinsic regular part is asserted.
-/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- An actual H-center over a short earlier interval lies in the original
P-star ball. The center is constructed from concentration; its transport
cost is controlled by backward contraction of the actual kernels. -/
theorem exists_hCenter_mem_parabolicBall_of_short_time {I : Set ℝ} (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (x : F.SpaceTime)
    {r : ℝ≥0} (hr : 0 < r) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (s : I) (hbs : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s) (hst : s ≤ x.time)
    (hsmall : (H : ℝ) * ((x.time : ℝ) - s) < (r : ℝ) ^ 2) :
    ∃ z : F.Slice s, F.IsHCenter H s x.time hst x.point z ∧
      (⟨s, z⟩ : F.SpaceTime) ∈ F.parabolicBall x r hb := by
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF s x.time hst x.point
  refine ⟨z, hz,?_⟩
  refine ⟨hbs, ?_, ?_⟩
  · exact (show (s : ℝ) ≤ x.time from hst).trans
      (le_add_of_nonneg_right (r ^ 2).coe_nonneg)
  · let base : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0),hb⟩
    have hmono := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      base s x.time s hbs hst le_rfl x.point z
    have hself : F.kernelProbability s s le_rfl z = (Measure.dirac z).toProbabilityMeasure := by
      apply Subtype.ext
      change F.kernel s s le_rfl z = Measure.dirac z
      rw [F.kernel_refl]
      rfl
    rw [hself] at hmono
    have hcost := F.wassersteinOnePrimal_le_of_isHCenter s x.time hst hz
    rw [wassersteinOnePrimal_comm] at hcost
    have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
    have hroot := (Real.sqrt_lt' hrreal).2 hsmall
    have hlt : ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((x.time : ℝ) - s))) <
        (r : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using
        ((ENNReal.ofReal_lt_ofReal_iff hrreal).2 hroot)
    exact (hmono.trans hcost).trans_lt hlt

/-- A terminal ball contains an actual earlier H-center whose enlarged
backward base remains strictly after `h - 18 r²`. -/
theorem exists_earlier_hCenter_mem_terminal_parabolicBall {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) {r : ℝ≥0} (hr : 0 < r) :
    let T : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
    let X : Q.flow.SpaceTime := ⟨T, p⟩
    let hb : (X.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
      full.ge (mem_Iic.mpr (sub_le_self _ (r ^ 2).coe_nonneg))
    ∃ s : Q.times, ∃ hsh : (s : ℝ) < h, ∃ z : Q.flow.Slice s,
      h - 18 * (r : ℝ) ^ 2 < (s : ℝ) - ((4 * r) ^ 2 : ℝ≥0) ∧
      Q.flow.IsHCenter H s T hsh.le p z ∧
      (⟨s, z⟩ : Q.flow.SpaceTime) ∈ Q.flow.parabolicBall X r hb := by
  intro T X hb
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  let lag : ℝ := (r : ℝ) ^ 2 / (4 * ((H : ℝ) + 1))
  have hd : 0 < 4 * ((H : ℝ) + 1) := by positivity
  have hlag : 0 < lag := div_pos (sq_pos_of_pos hrreal) hd
  have hEq : 4 * ((H : ℝ) + 1) * lag = (r : ℝ) ^ 2 := by
    dsimp only [lag]
    field_simp
  have hHlag : 0 ≤ (H : ℝ) * lag := mul_nonneg H.coe_nonneg hlag.le
  have hsmallLag : lag < (r : ℝ) ^ 2 := by nlinarith
  have hsmallProd : (H : ℝ) * lag < (r : ℝ) ^ 2 := by nlinarith
  let s : Q.times := ⟨h - lag, full.ge (mem_Iic.mpr (sub_le_self _ hlag.le))⟩
  have hsh : (s : ℝ) < h := by change h - lag < h; linarith
  have hbs : (X.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s := by
    change h - (r ^ 2 : ℝ≥0) ≤ h - lag
    push_cast
    linarith
  have hbudget : (H : ℝ) * ((X.time : ℝ) - s) < (r : ℝ) ^ 2 := by
    change (H : ℝ) * (h - (h - lag)) < (r : ℝ) ^ 2
    simpa only [sub_sub_cancel] using hsmallProd
  obtain ⟨z, hz, hm⟩ := exists_hCenter_mem_parabolicBall_of_short_time Q.flow hH X hr hb s hbs
    hsh.le hbudget
  refine ⟨s, hsh, z, ?_, hz, hm⟩
  change h - 18 * (r : ℝ) ^ 2 < h - lag - ((4 * r) ^ 2 : ℝ≥0)
  push_cast
  nlinarith

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On the original restricted correspondence, an arbitrary smooth subset
of a smaller rectangle has the ordinary closed-flow fourth-power bound.
The larger backward base is required to remain inside the same open window. -/
theorem original_window_smooth_sliceVolume_le
    (hdim : Module.finrank ℝ E = 4) {a b : ℝ} (hab : a < b) (hbh : b ≤ h)
    (hS : Setting (restrictFamily P.poleRows (Ioo a b))
      (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅
      (bamlerHn (Module.finrank ℝ E)))
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (q : (restrictFamily P.poleRows (Ioo a b) none).flow.SpaceTime)
    (t : Ioo a b) {r : ℝ≥0} (hr : 0 < r)
    (hb₀ : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈
      (restrictFamily P.poleRows (Ioo a b) none).times)
    (hb₁ : (q.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈
      (restrictFamily P.poleRows (Ioo a b) none).times) :
    let pairs := restrictFamily P.poleRows (Ioo a b)
    let C := restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)
    let hI := hS.ordConnected_times
    let hIn := fun o => (htimes o).symm ▸ (Ioo_infinite hab).nontrivial
    let hc := hS.regularPartsCompatible'
    let 𝓢 := regularSpacetime (P := pairs) hI hIn hc
    ∀ S : Set (pairs none).flow.regularPart,
      (∀ z ∈ S, (𝓢 none).time z = t → z.val ∈ smoothSet C ∅ hI hIn hc) →
      S ⊆ ((↑) : (pairs none).flow.regularPart → (pairs none).flow.SpaceTime) ⁻¹'
        (pairs none).flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb₀ →
      (𝓢 none).sliceVolume t S ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * ((2 * r : ℝ≥0) : ℝ) ^ 4) := by
  classical
  intro pairs C hI hIn hc 𝓢 S hsm hmem
  obtain ⟨x, hxq, hx, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun i => hS.fullyDefined (some i))
    (fun i => by rw [htimes]; exact (Ioo_infinite hab).nonempty) hS.hConcentrated q
  subst q
  have htop : ∃ s ∈ (pairs none).times, (t : ℝ) < s := by
    obtain ⟨s, hts, hsb⟩ := exists_between t.2.2
    exact ⟨s, (htimes none).ge ⟨t.2.1.trans hts, hsb⟩, hts⟩
  have hA : r < 2 * r := by nlinarith
  have hm : r ^ 2 < (2 * r) ^ 2 := by nlinarith [sq_pos_of_pos hr]
  have hb₀x : ((x none).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (pairs none).times := by
    exact hb₀
  have hb₁x : ((x none).time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ (pairs none).times := by
    exact hb₁
  apply sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le hS x hx htop
    hA hm hm hb₀x hb₁x hsm
    hmem
  have hbase : ∀ᶠ i in atTop,
      ((x (some i)).time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ (pairs (some i)).times := by
    have htend := hx.1.sub_const (((2 * r) ^ 2 : ℝ≥0) : ℝ)
    have hW := htend.eventually (isOpen_Ioo.mem_nhds ((htimes none).le hb₁x))
    filter_upwards [hW] with i hi
    exact (htimes (some i)).ge hi
  have hdepth := (tendsto_natCast_atTop_atTop.comp P.depth_tendsto).eventually
    (eventually_gt_atTop (-a + 2 * ((2 * r : ℝ≥0) : ℝ) ^ 2))
  filter_upwards [hbase, hdepth] with i hbi hdi
  refine ⟨hbi, ?_⟩
  have ho : IsOpen (pairs (some i)).times := by rw [htimes]; exact isOpen_Ioo
  have hleft : ∀ s : (pairs (some i)).times,
      IsLeftAccumulationTime (pairs (some i)).times s := by
    intro s
    apply isLeftAccumulationTime_of_ordConnected (hI (some i)) s
    have hs := (htimes (some i)).le s.2
    obtain ⟨v, hav, hvs⟩ := exists_between hs.1
    exact ⟨⟨v, (htimes (some i)).ge ⟨hav, hvs.trans hs.2⟩⟩, hvs⟩
  let ti : (pairs (some i)).times := ⟨t, (htimes (some i)).ge t.2⟩
  have hti : (ti : ℝ) < h := t.2.2.trans_le hbh
  have hla : -((P.depth i : ℝ) + 1) < (ti : ℝ) := by
    have hz := sq_nonneg (((2 * r : ℝ≥0) : ℝ))
    change -a + 2 * ((2 * r : ℝ≥0) : ℝ) ^ 2 < (P.depth i : ℝ) at hdi
    dsimp only [ti]
    linarith [t.2.1]
  have hbuf : -((P.depth i : ℝ) + 1) ≤
      ((x (some i)).time : ℝ) - 2 * ((2 * r : ℝ≥0) : ℝ) ^ 2 := by
    have hs := (htimes (some i)).le (x (some i)).time.2
    change -a + 2 * ((2 * r : ℝ≥0) : ℝ) ^ 2 < (P.depth i : ℝ) at hdi
    linarith [hs.1]
  exact originalWindow_regular_sliceVolume_parabolicBall_le hh (P.depth i) (P.metric i)
    (P.ricciFlow i) (P.pole i) hdim
    (inter_subset_right : (pairs (some i)).times ⊆ (closedPoleSlab (P.depth i) h hh).carrier)
    ho (hI (some i)) (hIn (some i)) hleft ti hti hla
    (hc (some i)) (x (some i)) (2 * r) (by positivity) hbi hbuf

/-- One late original tail works on the whole prescribed open window,
before any center, slice or radius is chosen. The bound concerns the actual
smooth convergence locus inside the smaller P-star rectangle. -/
theorem exists_original_window_smooth_sliceVolume_bound
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (hbh : b ≤ h) :
    ∃ s : ℕ → ℕ, ∃ hs : StrictMono s,
      let D := P.subsequence s hs.tendsto_atTop
      let pairs := restrictFamily D.poleRows (Ioo a b)
      let C := restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)
      ∃ hS : Setting pairs C ∅ (bamlerHn (Module.finrank ℝ E)),
      ∃ htimes : ∀ o, (pairs o).times = Ioo a b,
        let hI := hS.ordConnected_times
        let hIn := fun o => (htimes o).symm ▸ (Ioo_infinite hab).nontrivial
        let hc := hS.regularPartsCompatible'
        let 𝓢 := regularSpacetime (P := pairs) hI hIn hc
        ∀ (q : (pairs none).flow.SpaceTime) (t : Ioo a b) (r : ℝ≥0), 0 < r →
          ∀ (hb₀ : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (pairs none).times)
            (_hb₁ : (q.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ (pairs none).times),
          (𝓢 none).sliceVolume t
            (((↑) : (pairs none).flow.regularPart → (pairs none).flow.SpaceTime) ⁻¹'
              (smoothSet C ∅ hI hIn hc ∩
                (pairs none).flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb₀)) ≤
            ENNReal.ofReal (closedPastCoarseVolumeConstant * ((2 * r : ℝ≥0) : ℝ) ^ 4) := by
  obtain ⟨s, hs, hS, htimes⟩ := P.exists_original_open_window_setting full hH hab hbh
  refine ⟨s, hs, hS, htimes, ?_⟩
  intro hI hIn hc 𝓢 q t r hr hb₀ hb₁
  apply (P.subsequence s hs.tendsto_atTop).original_window_smooth_sliceVolume_le
    hdim hab hbh hS htimes q t hr hb₀ hb₁
  · intro z hz _
    exact hz.1
  · intro z hz
    exact hz.2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
