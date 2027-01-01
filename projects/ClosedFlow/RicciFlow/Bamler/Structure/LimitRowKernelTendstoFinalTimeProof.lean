/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelApproxFinalTimeProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof
import RicciFlow.Bamler.Structure.NashSupportRowIdentityCore
import RicciFlow.Bamler.MetricFlow.ChartDensityTimeRestriction
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateIdentify
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPairAll

/-! # Kernel convergence at converging row points with the base at the final time

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(e),(f)) on `ℛ ⊆ ℛ*`, as used in Bamler III, arXiv:2009.03243v2, proof of
`Lem_limit_HK_bound`(a) (l.4650–4660) at a base at the final time `0`.

`kernel_tendsto_of_limitRowPointConverges` uses `𝔱z < 0` in exactly one place: the base points
`aₖ → z` must be points of the window `(𝔱x - 1, 0)`, so that the point form
`kernel_tendsto_of_pointConvergesWithin` applies. With `𝔱z = 0` the base lies above the window.
Here the base enters only through its backward kernel flows `ν_{aₖ;·}`, restricted to the window:

* `restrictIndexedCorrespondence_conjugateFlowConverges`: convergence of conjugate heat flows on
  the open pasts passes to the window correspondence, for any terminal times (the proof of
  `restrictCorrespondence_measureConvergesWithin_of_mem` never used that the terminal times
  lie in the window);
* `isChartDensityBefore_originalHeatKernel_restrictFlowTime_of_left`: the original kernel
  `K(aₖ; ·)` is a chart density of the restricted flows on the window, asking left
  accumulation only on the window (the slabs `[shiftStart, 0]` are not left-open);
* `density_tendsto_of_conjugateFlowConverges`: Theorem 9.21(f) along an atlas member through
  `y ∈ ℛ*` (`ConvergenceChart.conjugate_tendsto`), read at converging points `yₙ → y` at the
  time of `y`;
* `limitRowKernelTendstoFinalTime`: the child `LimitRowKernelTendstoFinalTimeStatement`, and its
  corollaries `thm1569KernelApproxFinalTime`, `thm1569LimitGaussianUpperPStarAnyBase`,
  `thm1569PotentialSublevelPStar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u v uE

namespace Bamler.MetricFlowPair

/-- **Conjugate flow convergence passes to a window, for any terminal times.** If conjugate heat
flows on the open pasts `(P o).times ∩ (-∞, T o)` converge within `C`, then their restrictions to
the window `W` converge within the restricted correspondence, with retained set `J ∩ W`. -/
theorem restrictIndexedCorrespondence_conjugateFlowConverges
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (W : Set ℝ)
    (T : Option ℕ → ℝ)
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (J : Set ℝ)
    (h : C.ConjugateFlowConvergesWithinOnCompacts (fun o => (P o).times ∩ Iio (T o))
      (fun _ => inter_subset_left) μ J) :
    (restrictIndexedCorrespondence P C W).ConjugateFlowConvergesWithinOnCompacts
      (fun o => ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times ∩ Iio (T o))
      (fun _ => inter_subset_left)
      (fun o => (μ o).crossRestrict (inter_subset_left.trans inter_subset_right)
        (fun _ hs => ⟨hs.1.2, hs.2⟩)) (J ∩ W) := by
  intro a b hab'
  have hW : Icc a b ⊆ W := fun s hs => (hab' hs).1.1.2
  have hab : Icc a b ⊆ (P none).times ∩ Iio (T none) :=
    fun s hs => ⟨(hab' hs).1.2, (hab' hs).2⟩
  have hpast (o : Option ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
      s ∈ ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times ∩ Iio (T o) ↔
        s ∈ (P o).times ∩ Iio (T o) :=
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨(P o).subset h.1, hW hs⟩, h.1⟩, h.2⟩⟩
  have hamb : (A ∩ W) ∩ Icc a b = A ∩ Icc a b := by
    ext s
    exact ⟨fun hs => ⟨hs.1.1, hs.2⟩, fun hs => ⟨⟨hs.1, hW hs.2⟩, hs.2⟩⟩
  have liftTime (o : Option ℕ) {s : ℝ} (hs : s ∈ C.times o) (hsW : s ∈ W) :
      s ∈ (restrictIndexedCorrespondence P C W).times o :=
    ⟨⟨hs, ⟨⟨(P o).subset (C.subset_domain o hs), hsW⟩, C.subset_domain o hs⟩⟩,
      C.subset_ambient o hs, hsW⟩
  obtain ⟨hJ, hnJ, E, hE, hgood, hvol, hw⟩ := h a b hab
  refine ⟨?_, ?_, E, ?_, ?_, hvol, ?_⟩
  · exact fun s hs => hab' hs.2
  · filter_upwards [hnJ] with n hn
    intro s hs
    exact (hpast (some n) s hs.2).mpr (hn ⟨hs.1.1, hs.2⟩)
  · intro n
    rw [hamb]
    exact hE n
  · filter_upwards [hgood] with n hn
    have hset (o : Option ℕ) :
        (((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times ∩ Iio (T o) ∩
            ((A ∩ W) ∩ Icc a b)) \ E n =
          ((P o).times ∩ Iio (T o) ∩ (A ∩ Icc a b)) \ E n := by
      ext s
      constructor
      · rintro ⟨⟨hs1, hs2⟩, hs3⟩
        exact ⟨⟨(hpast o s hs2.2).mp hs1, hs2.1.1, hs2.2⟩, hs3⟩
      · rintro ⟨⟨hs1, hs2⟩, hs3⟩
        exact ⟨⟨(hpast o s hs2.2).mpr hs1, ⟨hs2.1, hW hs2.2⟩, hs2.2⟩, hs3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have hs0 : s ∈ (J ∩ Icc a b) ∩ ((P none).times ∩ Iio (T none)) :=
        ⟨⟨hs.1.1.1, hs.1.2⟩, (hpast none s hs.1.2).mp hs.2⟩
      rw [hset (some n)]
      exact hn.1 hs0
    · rw [hset (some n), hset none]
      exact hn.2.1
    · intro s hs
      rw [hset none] at hs
      have hc := hn.2.2 hs
      have hsW : s ∈ W := hW hs.1.2.2
      exact ⟨⟨liftTime _ hc.1.1 hsW, ⟨⟨hc.1.2.1, hsW⟩, hc.1.2.2⟩⟩,
        ⟨liftTime _ hc.2.1 hsW, ⟨⟨hc.2.2.1, hsW⟩, hc.2.2.2⟩⟩⟩
  · intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro s hsn hs0 hc hsE
    have hsn' : s ∈ (P (some n)).times ∩ Iio (T (some n)) := ⟨hsn.1.2, hsn.2⟩
    have hs0' : s ∈ (P none).times ∩ Iio (T none) := ⟨hs0.1.2, hs0.2⟩
    exact hn s hsn' hs0'
      ⟨⟨hc.1.1.1.1, ⟨hc.1.2.1.1, hc.1.2.2⟩⟩,
        ⟨hc.2.1.1.1, ⟨hc.2.2.1.1, hc.2.2.2⟩⟩⟩ hsE

/-- The times of a pair restricted to an open window are relatively open in its times. -/
theorem isOpen_preimage_restrict_times {I : Set ℝ} (P : MetricFlowPair.{u} I) {W : Set ℝ}
    (hW : IsOpen W) :
    IsOpen (Subtype.val ⁻¹' (P.restrict (inter_subset_left : I ∩ W ⊆ I)).times :
      Set P.times) := by
  have he : (Subtype.val ⁻¹' (P.restrict (inter_subset_left : I ∩ W ⊆ I)).times :
      Set P.times) = Subtype.val ⁻¹' W := by
    ext t
    exact ⟨fun h => h.1.2, fun h => ⟨⟨P.subset t.2, h⟩, t.2⟩⟩
  rw [he]
  exact hW.preimage continuous_subtype_val

end Bamler.MetricFlowPair

open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

/-- **The original heat kernel is a chart density of an open time restriction**, with left
accumulation asked only on the restricted times (the original time set need not be left-open;
the pole may lie outside the restriction). -/
theorem isChartDensityBefore_originalHeatKernel_restrictFlowTime_of_left
    {I J : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hJI : J ⊆ I)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (x : F.SpaceTime) :
    IsChartDensityBefore (F.restrict hJI) x.time
      ((MetricFlow.kernelFlowFrom F x.time x.point inter_subset_left
          fun _ hs => hs.2.le).crossRestrict
        (inter_subset_left.trans hJI) (fun _ h => ⟨hJI h.1, h.2⟩))
      (fun z => F.regularPartHeatKernel x (F.restrictSpaceTimeEquiv hJI z).val) := by
  intro φ s hs hsx
  let φ' := φ.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hs' : s ∈ φ'.openTimes := by
    rw [RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes]
    exact hs
  have hsJ : s ∈ J := φ.times_subset hs.1
  have hacc : IsLeftAccumulationTime I s := fun ε hε => by
    obtain ⟨r, hr, h1, h2⟩ := hleft ⟨s, hsJ⟩ ε hε
    exact ⟨r, hJI hr, h1, h2⟩
  have hsφ : s ∈ φ'.kernelTimes x.time :=
    φ'.mem_kernelTimes_of_mem_nhdsWithin hI hs'.2 (φ'.times_subset hs'.1) x.time.2 hsx
  have heq : (fun y => F.regularPartHeatKernel x (φ'.toSpaceTime (y, ⟨s, hs'.1⟩))) =
      φ'.kernelDensity x s :=
    funext fun y => regularPartHeatKernel_toSpaceTime_eq_of_leftAccumulation hI φ' x hs' hsx
      hacc y
  have key : Continuous (fun y => F.regularPartHeatKernel x (φ'.toSpaceTime (y, ⟨s, hs'.1⟩))) ∧
      Measure.comap (φ'.slice ⟨s, hs'.1⟩)
          (F.kernel ⟨s, φ'.times_subset hs'.1⟩ x.time hsx.le x.point) =
        (riemannianVolumeMeasure (𝓡 φ'.dim) φ'.Carrier (φ'.metric s)).withDensity
          fun y => ENNReal.ofReal
            (F.regularPartHeatKernel x (φ'.toSpaceTime (y, ⟨s, hs'.1⟩))) := by
    refine ⟨by rw [heq]; exact φ'.continuous_kernelDensity x hsφ, ?_⟩
    refine (φ'.comap_kernel_eq_withDensity_kernelDensity x hsφ).trans ?_
    congr 1
    funext y
    rw [regularPartHeatKernel_toSpaceTime_eq_of_leftAccumulation hI φ' x hs' hsx hacc y]
  exact key

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Theorem 9.21(f) at converging points of `ℛ*`** (journal Theorem 9.21(f), chartwise, read at
points): in the setting of Section 9.4, let conjugate heat flows `μ o` on the open pasts
`(-∞, T o)`, `T (some n) → T none`, converge within `C`, with chart densities `v o`. For
`yₙ → y` within `C`, at the time of `y` for large `n`, with `y ∈ ℛ*` below a time of the limit
and `t(y) < T none`: `vₙ(yₙ) → v(y)`. -/
theorem density_tendsto_of_conjugateFlowConverges {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {y : (P none).flow.SpaceTime}
    (hy : y ∈ smoothSet C J hI hIn hcompat) {s₁ : ℝ} (hs₁ : s₁ ∈ (P none).times)
    (hys₁ : (y.time : ℝ) < s₁) (T : Option ℕ → ℝ)
    (hT : Tendsto (fun n => T (some n)) atTop (𝓝 (T none))) (hyT : (y.time : ℝ) < T none)
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (v : ∀ o, (P o).flow.SpaceTime → ℝ) (J₀ : Set ℝ)
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts (fun o => (P o).times ∩ Iio (T o))
      (fun _ => inter_subset_left) μ J₀)
    (hv : ∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o))
    (ys : ∀ n, (P (some n)).flow.SpaceTime)
    (hys : C.PointConvergesWithin (fun o => (extend y ys o).time)
      (fun o => (extend y ys o).point) J)
    (hyt : ∀ᶠ n in atTop, ((ys n).time : ℝ) = y.time) :
    Tendsto (fun n => v (some n) (ys n)) atTop (𝓝 (v none y)) := by
  by_contra hcon
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.1 hcon
  obtain ⟨σ, hσ, hσU⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ns, hns, ι, _, K, hcov, -⟩ := thm921_atlas_of_setting hS hI hIn hcompat σ hσ
  have hymem : y ∈ ⋃ α, range (K α).lim.toSpaceTime := by
    rw [hcov]
    exact ⟨hy, s₁, (P none).subset hs₁, hys₁⟩
  obtain ⟨β, q, hq⟩ := mem_iUnion.1 hymem
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  have hSκ := hS.comp_strictMono hκ
  have hyκ : (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) y (fun j => ys ((σ ∘ ns) j)) o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) y (fun j => ys ((σ ∘ ns) j)) o).point)
      J := by
    have h := hys.comp_strictMono hκ
    have hY : (fun o : Option ℕ => extend y ys (o.map (σ ∘ ns))) =
        extend (P := fun o => P (o.map (σ ∘ ns))) y (fun j => ys ((σ ∘ ns) j)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr hY J).mp h
  have hqy : ((q.2 : ℝ)) = y.time := by rw [← hq]; rfl
  rw [← hq] at hyκ
  obtain ⟨qs, hqs, hqt⟩ := ((K β).convergesIff_self q.1 q.2 (fun j => ys ((σ ∘ ns) j))).mp hyκ
  have hK := ((K β).conjugateTendsto_self (fun o => T (o.map (σ ∘ ns)))
    (hT.comp hκ.tendsto_atTop) (fun o => μ (o.map (σ ∘ ns))) (fun o => v (o.map (σ ∘ ns))) J₀
    (hμ.comp_strictMono hκ) (fun o => hv (o.map (σ ∘ ns)))).1
  have hint : (q.2 : ℝ) ∈ interior (K β).lim.times :=
    (K β).mem_interior_times hSκ q.1 q.2.2 hs₁ (by rw [hqy]; exact hys₁)
  have hqT : (q.2 : ℝ) < T none := by rw [hqy]; exact hyT
  have hsopen : (q.2 : ℝ) ∈ (K β).lim.openTimes :=
    (K β).lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)
  have hgc := (hv none (K β).lim (q.2 : ℝ) hsopen hqT).1
  set S : Set (ℝ × (K β).lim.Carrier) :=
    {z | z.1 ∈ interior (K β).lim.times ∧ z.1 < T none} with hSdef
  set S' : Set (ℝ × (K β).lim.Carrier) := S ∩ {z | z.1 = (q.2 : ℝ)} with hS'def
  have hSo : IsOpen S :=
    (isOpen_interior.preimage continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hq0 : ((q.2 : ℝ), q.1) ∈ S' := ⟨⟨hint, hqT⟩, rfl⟩
  have hcw : ContinuousWithinAt (pullFun (K β).lim id (v none)) S' ((q.2 : ℝ), q.1) := by
    have h1 : ContinuousWithinAt (fun z : ℝ × (K β).lim.Carrier =>
        v none ((K β).lim.toSpaceTime (z.2, ⟨(q.2 : ℝ), hsopen.1⟩))) S' ((q.2 : ℝ), q.1) :=
      (hgc.comp continuous_snd).continuousWithinAt
    refine h1.congr (fun z hz => ?_) ?_
    · obtain ⟨z1, z2⟩ := z
      have hz1 : z1 = (q.2 : ℝ) := hz.2
      subst hz1
      exact dite_eq_left hsopen.1
    · exact dite_eq_left hsopen.1
  have hqc : Tendsto (fun j => ((qs j).2, (qs j).1)) atTop (𝓝 ((q.2 : ℝ), q.1)) :=
    ((continuous_snd.prodMk continuous_fst).tendsto _).comp hqt
  have hyκt := hκ.tendsto_atTop.eventually hyt
  have hev : ∀ᶠ j in atTop, ((qs j).2, (qs j).1) ∈ S' := by
    filter_upwards [hqc.eventually (hSo.mem_nhds hq0.1), hqs, hyκt] with j hj1 hj2 hj3
    refine ⟨hj1, ?_⟩
    obtain ⟨h, -, hj⟩ := hj2
    have ht : ((qs j).2 : ℝ) = ((ys ((σ ∘ ns) j)).time : ℝ) := by rw [← hj]; rfl
    change (qs j).2 = (q.2 : ℝ)
    rw [ht, hqy]
    exact hj3
  have hg : Tendsto (fun j => ((qs j).2, (qs j).1)) atTop (𝓝[S'] ((q.2 : ℝ), q.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨hqc, hev⟩
  have hTT := (hK.mono inter_subset_left).tendsto_comp hcw hq0 hg
  have hT' : Tendsto (fun j => v (some ((σ ∘ ns) j)) (ys ((σ ∘ ns) j))) atTop
      (𝓝 (v none y)) := by
    refine (hTT.mono_right (le_of_eq (congrArg 𝓝 ?_))).congr' ?_
    · rw [← hq]
      exact dite_eq_left q.2.2
    · filter_upwards [hqs] with j hj
      obtain ⟨hj1, -, hj3⟩ := hj
      simp only [SmoothConvergence.pullFun, dite_eq_left hj1]
      exact congrArg (fun w => v (some ((σ ∘ ns) j)) w) hj3
  obtain ⟨j, hj⟩ := (hT'.eventually hU).exists
  exact hσU (ns j) hj

end Bamler.MetricFlow.SmoothConvergence

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowKernelTendstoFinalTimeStatement`** (Bamler II, Theorem 9.31(e),(f) on `ℛ ⊆ ℛ*`
with the base at the final time). On the window `(𝔱x - 1, 0)` of a far tail, the backward
kernel flows `ν_{aₖ;·}` restricted to the window converge within the window correspondence
(`restrictIndexedCorrespondence_conjugateFlowConverges`), with chart densities the original
kernels `Kₖ(aₖ; ·)`, `K(z; ·)` (`isChartDensityBefore_originalHeatKernel_restrictFlowTime_of_left`);
`x ∈ ℛ*` of the window (`limitRowRegularStar`), so `Kₖ(aₖ; bₖ) → K(z; x)`
(`density_tendsto_of_conjugateFlowConverges`). -/
theorem limitRowKernelTendstoFinalTime : LimitRowKernelTendstoFinalTimeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z x hx hxz hz0 a b ha hb hat hbt
  have hR : R.times = Iic 0 := hZ.2.1
  set w : ℝ := (x.time : ℝ) - 1 with hwdef
  have hx0 : (x.time : ℝ) < 0 := lt_of_lt_of_eq hxz hz0
  have hw0 : w < 0 := by linarith
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim w
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hbt
  set M := max N N₂ with hMdef
  obtain ⟨hlt, hS⟩ := hN M (le_max_left _ _)
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial hw0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XA := limitRowFamilyPoint z a with hXA
  set XB := limitRowFamilyPoint x b with hXB
  -- the points `bₖ → x` in the window
  have htB : ∀ o : Option ℕ, ((XB (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (x.time : ℝ) ∈ Ioo w 0
      exact ⟨by linarith, hx0⟩
    | some k =>
      change ((b (k + M)).time : ℝ) ∈ Ioo w 0
      rw [hN₂ (k + M) (by omega)]
      exact ⟨by linarith, hx0⟩
  have hwB := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).time) htB
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).point) ∅ (hb.comp_strictMono hκ)
  let WB : ∀ o, (limitRowWindow Z φ R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XB (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ R M o).subset (XB (o.map (fun k => k + M))).time.2, htB o⟩,
        (XB (o.map (fun k => k + M))).time.2⟩⟩, (XB (o.map (fun k => k + M))).point⟩
  have hWB : (limitRowWindowCorrespondence Z φ R C M w).PointConvergesWithin
      (fun o => (extend (WB none) (fun n => WB (some n)) o).time)
      (fun o => (extend (WB none) (fun n => WB (some n)) o).point) (∅ ∩ Ioo w 0) := by
    have he : WB = extend (WB none) (fun n => WB (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwB
  have hy : WB none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M w) (∅ ∩ Ioo w 0)
      hI hIn hcompat :=
    limitRowRegularStar E Y Z hlim φ R C hZ w M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ R hR M w x.time.2 (htB none) x.point hx)
  -- the backward kernel flows of `aₖ → z`, restricted to the window
  have hA := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).mp
    (ha.comp_strictMono hκ)
  have hμ := restrictIndexedCorrespondence_conjugateFlowConverges (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o => ((XA (o.map (fun k => k + M))).time : ℝ)) _ ∅ hA.2
  have hIt : ∀ o, (limitRowTail Z φ R M o).times.OrdConnected := by
    intro o
    cases o with
    | none => rw [show (limitRowTail Z φ R M none).times = R.times from rfl, hR]
              exact ordConnected_Iic
    | some k =>
      rw [show (limitRowTail Z φ R M (some k)).times = (Z (φ (k + M))).slabPair.times from rfl,
        (Z (φ (k + M))).slabPair.subset.antisymm (Z (φ (k + M))).slabPair_isFullyDefinedOn]
      exact ordConnected_Icc
  have hIl : ∀ o, ∀ t ∈ (limitRowWindow Z φ R M w o).times,
      ∃ s ∈ (limitRowWindow Z φ R M w o).times, s < t := fun o => by
    rw [(limitRowWindow Z φ R M w o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  have hv : ∀ o, IsChartDensityBefore (limitRowWindow Z φ R M w o).flow
      ((XA (o.map (fun k => k + M))).time : ℝ)
      ((MetricFlow.kernelFlowFrom (limitRowTail Z φ R M o).flow
          (XA (o.map (fun k => k + M))).time (XA (o.map (fun k => k + M))).point
          inter_subset_left fun _ hs => hs.2.le).crossRestrict
        (inter_subset_left.trans inter_subset_right) (fun _ h => ⟨h.1.2, h.2⟩))
      (fun q => (limitRowTail Z φ R M o).flow.regularPartHeatKernel
        (XA (o.map (fun k => k + M)))
        ((limitRowTail Z φ R M o).flow.restrictSpaceTimeEquiv inter_subset_right q).val) :=
    fun o => isChartDensityBefore_originalHeatKernel_restrictFlowTime_of_left (hIt o)
      inter_subset_right (isOpen_preimage_restrict_times _ isOpen_Ioo)
      (fun t => isLeftAccumulationTime_of_leftOpen (hI o) (hIl o) t.2) _
  have hs₁ : (x.time : ℝ) / 2 ∈ (limitRowWindow Z φ R M w none).times :=
    ⟨⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
      (Set.ext_iff.mp hR _).mpr (show (x.time : ℝ) / 2 ≤ 0 by linarith)⟩
  have hT := density_tendsto_of_conjugateFlowConverges hS hI hIn hcompat hy hs₁
    (show ((WB none).time : ℝ) < (x.time : ℝ) / 2 from by change (x.time : ℝ) < _; linarith)
    (fun o => ((XA (o.map (fun k => k + M))).time : ℝ)) hA.1
    (show ((WB none).time : ℝ) < (z.time : ℝ) from hxz) _ _ _ hμ hv (fun n => WB (some n))
    hWB (Eventually.of_forall fun n => by
      change ((b (n + M)).time : ℝ) = x.time
      exact hN₂ (n + M) (by omega))
  have hT2 : Tendsto (fun k => (Z (φ (k + M))).slabPair.flow.regularPartHeatKernel (a (k + M))
      (b (k + M))) atTop (𝓝 (R.flow.regularPartHeatKernel z x)) := hT
  exact (tendsto_add_atTop_iff_nat M).1 hT2

/-- **`Thm1569KernelApproxFinalTimeStatement`**, proved. -/
theorem thm1569KernelApproxFinalTime : Thm1569KernelApproxFinalTimeStatement.{u} E :=
  thm1569KernelApproxFinalTime_of_children limitRowKernelTendstoFinalTime

/-- **`Thm1569LimitGaussianUpperPStarAnyBaseStatement`**, proved. -/
theorem thm1569LimitGaussianUpperPStarAnyBase :
    Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E :=
  thm1569LimitGaussianUpperPStarAnyBase_of_finalTimeKernel limitRowKernelTendstoFinalTime

/-- **`Thm1569PotentialSublevelPStarStatement`**, proved. -/
theorem thm1569PotentialSublevelPStar {n : ℕ} : Thm1569PotentialSublevelPStarStatement.{u} E n :=
  thm1569PotentialSublevelPStar_of_finalTimeKernel limitRowKernelTendstoFinalTime

end RicciFlow.Bamler.Structure
