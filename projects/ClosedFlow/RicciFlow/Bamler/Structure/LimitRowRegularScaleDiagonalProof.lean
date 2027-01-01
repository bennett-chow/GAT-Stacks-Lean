/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScalePrecompactVarying
import RicciFlow.Bamler.MetricFlow.PointConvergenceWindows
import RicciFlow.Bamler.MetricFlow.ParabolicTopology

/-! # Diagonal approximation of varying-age limits, import-clean

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.10 (convergence of points within a
correspondence), Definition 3.32 and Theorem 3.34(d) (parabolic balls form a neighbourhood
basis of the natural topology), and the monotonicity of `d_{W₁}(ν_{x; t}, ν_{y; t})` in `t`.

`limitRowRegularScaleDiagonal'` proves `LimitRowRegularScaleDiagonalStatement' E`
(`LimitRowRegularScalePrecompactVarying.lean`).

* `wassersteinOnePrimal_limit_le_of_source`: for a source point `y` and limit points `x, z`, at a
  common time `s`, `d_{W₁}(ν_{x;s}, ν_{z;s})` is at most the sum of the embedded distances
  from `ν_{y;s}` (isometric embeddings and the triangle inequality in `Z_s`);
* `mem_parabolicBall_of_wassersteinOnePrimal_lt`: a point at the time of `p` whose kernel is
  `< r`-close to that of `p` at some time of `[t(p) - r², t(p)]` lies in `P(p, r)`;
* `LimitRow.slabSpaceTime_ext`: slab points with the same time and point are equal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

/-- **The limit transport distance through a source point.** -/
theorem wassersteinOnePrimal_limit_le_of_source {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (m : ℕ)
    (y y' : (P (some m)).flow.SpaceTime) (hyy : y' = y) (x z : (P none).flow.SpaceTime) (s : ℝ)
    (hc : s ∈ C.commonTimes (some m) none) (hsy : s ≤ y.time) (hsy' : s ≤ y'.time)
    (hsx : s ≤ x.time) (hsz : s ≤ z.time) :
    wassersteinOnePrimal
        ((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩ x.time hsx x.point)
        ((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩ z.time hsz z.point) ≤
      wassersteinOnePrimal
        (((P (some m)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩ y'.time hsy'
          y'.point).map (C.embedding (some m) ⟨s, hc.1⟩))
        (((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩ x.time hsx
          x.point).map (C.embedding none ⟨s, hc.2⟩)) +
      wassersteinOnePrimal
        (((P (some m)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩ y.time hsy
          y.point).map (C.embedding (some m) ⟨s, hc.1⟩))
        (((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩ z.time hsz
          z.point).map (C.embedding none ⟨s, hc.2⟩)) := by
  subst hyy
  rw [← wassersteinOnePrimal_map_eq_of_complete_source _ _
    (C.isometry_embedding none ⟨s, hc.2⟩)]
  refine (wassersteinOnePrimal_map_triangle _
    ((P (some m)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩ y'.time hsy y'.point) _
    (C.isometry_embedding none ⟨s, hc.2⟩) (C.isometry_embedding (some m) ⟨s, hc.1⟩)
    (C.isometry_embedding none ⟨s, hc.2⟩)).trans ?_
  rw [wassersteinOnePrimal_comm (((P none).flow.kernelProbability _ x.time hsx x.point).map _)]

/-- **Membership in a parabolic ball from a kernel comparison at one earlier time.** -/
theorem mem_parabolicBall_of_wassersteinOnePrimal_lt {I : Set ℝ} (F : MetricFlow.{u} I)
    (p z : F.SpaceTime) (hzt : (z.time : ℝ) = p.time) (r : ℝ≥0)
    (hb : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) (s : I)
    (hbs : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s) (hsp : s ≤ p.time) (hsz : s ≤ z.time)
    (h : wassersteinOnePrimal (F.kernelProbability s p.time hsp p.point)
      (F.kernelProbability s z.time hsz z.point) < r) :
    z ∈ F.parabolicBall p r hb := by
  have hbs' : (⟨(p.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩ : I) ≤ s := hbs
  refine ⟨hbs'.trans hsz, ?_, ?_⟩
  · have : (0 : ℝ) ≤ (r ^ 2 : ℝ≥0) := NNReal.coe_nonneg _
    linarith
  · exact (F.wassersteinOnePrimal_kernel_mono_of_terminal_times _ s p.time z.time hbs' hsp hsz
      p.point z.point).trans_lt h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Slab points with the same time and the same point of the row manifold are equal. -/
theorem LimitRow.slabSpaceTime_ext [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) {w w' : X.slabPair.flow.SpaceTime}
    (ht : (w.time : ℝ) = w'.time)
    (hp : (show X.M from w.point.val) = (show X.M from w'.point.val)) : w = w' := by
  obtain ⟨tw, pw⟩ := w
  obtain ⟨tw', pw'⟩ := w'
  have h1 : tw = tw' := Subtype.ext ht
  subst h1
  have h2 : pw = pw' := Subtype.ext hp
  subst h2
  rfl

section Good

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A row point `y` of the row `φ m` is `c`-good for the limit point `x` on the window `W`:
outside an exceptional set of volume `≤ c`, every time of `W` in `R` is a common embedded time,
and the embedded backward kernels of `y` and `x` are within `c` there; `W` lies before `y`. -/
def LimitRowDiagGood
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (m : ℕ) (y : (limitRowFamily Z φ R (some m)).flow.SpaceTime) (x : R.flow.SpaceTime)
    (W : Set ℝ) (c : ℝ≥0∞) : Prop :=
  ∃ E : Set ℝ, volume E ≤ c ∧ W ⊆ Iio (y.time : ℝ) ∧ ∀ s ∈ W, s ∉ E → s ∈ R.times →
    ∃ hc : s ∈ C.commonTimes (some m) none, ∀ (hsy : s ≤ y.time) (hsx : s ≤ x.time),
      wassersteinOnePrimal
        (((limitRowFamily Z φ R (some m)).flow.kernelProbability
          ⟨s, C.subset_domain _ hc.1⟩ y.time hsy y.point).map
            (C.embedding (some m) ⟨s, hc.1⟩))
        (((limitRowFamily Z φ R none).flow.kernelProbability
          ⟨s, C.subset_domain _ hc.2⟩ x.time hsx x.point).map
            (C.embedding none ⟨s, hc.2⟩)) ≤ c

/-- Window goodness in the reindexed correspondence is goodness of the row point. -/
theorem limitRowDiagGood_of_kernelWindowGood
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {κ : ℕ → ℕ} {z : R.flow.SpaceTime} {xs : ∀ k, (Z (φ (κ k))).slabPair.flow.SpaceTime}
    {W : Set ℝ} {c : ℝ≥0∞} {k : ℕ} (hW : W ⊆ Iic 0)
    (h : KernelWindowGood (P := fun o => limitRowFamily Z φ R (o.map κ))
      (C.reindex (Option.map κ)) ∅
      (fun o => ((MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) z xs o).time : ℝ))
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) z xs o).time.2)
      z.point W c k (xs k).point) :
    LimitRowDiagGood C (κ k) (xs k) z W c := by
  obtain ⟨E, -, -, hv, hbefore, -, -, hcom, hcost⟩ := h
  refine ⟨E, hv, hbefore, fun s hs hsE hsR => ?_⟩
  have hc := hcom s hs (hW hs) hsE hsR
  exact ⟨hc, fun hsy hsx => hcost s hc hsy hsx hs hsE⟩

/-- **Two good comparisons through the same row point give a close limit comparison.** -/
theorem LimitRowDiagGood.exists_lt
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {m : ℕ} {y y' : (limitRowFamily Z φ R (some m)).flow.SpaceTime} (hyy : y' = y)
    {z p : R.flow.SpaceTime} {W Wd : Set ℝ} {c₁ c₂ : ℝ≥0∞}
    (hz : LimitRowDiagGood C m y z W c₁) (hp : LimitRowDiagGood C m y' p Wd c₂)
    (hWd : Wd ⊆ W) (hvol : c₁ + c₂ < volume Wd) (hWdR : Wd ⊆ R.times)
    (hWdz : ∀ s ∈ Wd, s ≤ z.time) (hWdp : ∀ s ∈ Wd, s ≤ p.time) :
    ∃ s ∈ Wd, ∃ (hsR : s ∈ R.times) (hsp : s ≤ p.time) (hsz : s ≤ z.time),
      wassersteinOnePrimal (R.flow.kernelProbability ⟨s, hsR⟩ p.time hsp p.point)
        (R.flow.kernelProbability ⟨s, hsR⟩ z.time hsz z.point) ≤ c₂ + c₁ := by
  obtain ⟨E₁, hv₁, hb₁, h₁⟩ := hz
  obtain ⟨E₂, hv₂, hb₂, h₂⟩ := hp
  have hne : (Wd \ (E₁ ∪ E₂)).Nonempty := by
    refine Set.sdiff_nonempty.2 fun hsub => ?_
    have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le E₁ E₂)
    exact absurd (h1.trans_lt ((add_le_add hv₁ hv₂).trans_lt hvol)) (lt_irrefl _)
  obtain ⟨s, hsW, hsE⟩ := hne
  have hsE₁ : s ∉ E₁ := fun h => hsE (Or.inl h)
  have hsE₂ : s ∉ E₂ := fun h => hsE (Or.inr h)
  have hsR := hWdR hsW
  obtain ⟨hc, hcost₁⟩ := h₁ s (hWd hsW) hsE₁ hsR
  obtain ⟨hc', hcost₂⟩ := h₂ s hsW hsE₂ hsR
  have hsy : s ≤ y.time := (hb₁ (hWd hsW)).le
  have hsy' : s ≤ y'.time := (hb₂ hsW).le
  refine ⟨s, hsW, hsR, hWdp s hsW, hWdz s hsW, ?_⟩
  refine (wassersteinOnePrimal_limit_le_of_source (P := limitRowFamily Z φ R) C m y y' hyy
    p z s hc hsy hsy' (hWdp s hsW) (hWdz s hsW)).trans ?_
  exact add_le_add (hcost₂ hsy' (hWdp s hsW)) (hcost₁ hsy (hWdz s hsW))

end Good

/-- **`LimitRowRegularScaleDiagonalStatement'`, proved.** For the `j`-th sequence, choose `k j`
with `κ j (k j)` above the previous choice, `|sa j (k j) - a| < 1/(j+1)`, and the row point
`1/(j+1)`-good for `z j` on `[-a - (j+1), -a - 1/(j+1)]`. If the chosen points converge within
`C` to `p` along `ξ`, then for `r > 0` the chosen points are eventually `δ`-good for `p` on
`[-a - r², -a - r²/2]`, `δ = min (r/4) (r²/8)`; off both exceptional sets, at a time `s` of that
window, `d_{W₁}(ν_{p;s}, ν_{z (ξ j);s}) ≤ 2δ < r`, so `z (ξ j) ∈ P(p, r)`. -/
theorem limitRowRegularScaleDiagonal' : LimitRowRegularScaleDiagonalStatement'.{u} E := by
  intro _ Y Z φ R C hZ a z κ sa hκ hsa x hconv
  have hR : R.times = Iic 0 := hZ.2.1
  choose xs hxs hpc using hconv
  have hzt : ∀ j, ((z j).time : ℝ) = -a := by
    intro j
    have h1 : Tendsto (fun n => ((xs j n).time : ℝ)) atTop (𝓝 ((z j).time : ℝ)) :=
      ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 (hpc j)).1
    have he : (fun n => ((xs j n).time : ℝ)) = fun n => -sa j n :=
      funext fun n => (hxs j n).1
    rw [he] at h1
    exact tendsto_nhds_unique h1 (hsa j).neg
  have ha0 : 0 ≤ a := by
    have h' : ((z 0).time : ℝ) ∈ Iic (0 : ℝ) := (Set.ext_iff.1 hR _).1 (z 0).time.2
    rw [mem_Iic] at h'
    linarith [hzt 0]
  have hεj : ∀ j : ℕ, 0 < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j =>
    ENNReal.ofReal_pos.2 (by positivity)
  have hgood := fun j => eventually_kernelWindowGood_of_pointConvergesWithin
    (P := fun o => limitRowFamily Z φ R (o.map (κ j))) (C.reindex (Option.map (κ j)))
    (fun o => ((MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map (κ j))) (z j) (xs j) o).time : ℝ))
    (fun o => (MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map (κ j))) (z j) (xs j) o).time.2)
    (fun o => (MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map (κ j))) (z j) (xs j) o).point)
    (hpc j) (a := -a - ((j : ℝ) + 1)) (b := -a - 1 / ((j : ℝ) + 1))
    (fun s hs => by
      have h1 : s ≤ -a - 1 / ((j : ℝ) + 1) := hs.2
      have h2 : 0 < 1 / ((j : ℝ) + 1) := by positivity
      refine ⟨?_, ?_⟩
      · change s ∈ R.times
        rw [hR]
        exact mem_Iic.2 (by linarith)
      · change s < ((z j).time : ℝ)
        rw [hzt j]
        linarith) (hεj j)
  have hclose : ∀ j : ℕ, ∀ᶠ k in atTop, |sa j k - a| < 1 / ((j : ℝ) + 1) := fun j => by
    have h := Metric.tendsto_nhds.1 (hsa j) (1 / ((j : ℝ) + 1)) (by positivity)
    simpa only [Real.dist_eq] using h
  have hev := fun j B => (((hκ j).tendsto_atTop.eventually_gt_atTop B).and
    ((hclose j).and (hgood j)))
  choose f hf using fun j B => (hev j B).exists
  let g : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i gi => κ i (f i gi)) j
  have hg : ∀ i, g (i + 1) = κ i (f i (g i)) := fun i => rfl
  have hmono : StrictMono fun j => κ j (f j (g j)) := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    calc κ i (f i (g i)) = g (i + 1) := (hg i).symm
      _ < κ (i + 1) (f (i + 1) (g (i + 1))) := (hf (i + 1) (g (i + 1))).1
  have hsk : Tendsto (fun j => sa j (f j (g j))) atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    exact (hf j (g j)).2.1.le
  refine ⟨fun j => f j (g j), hmono, hsk, ?_⟩
  intro ξ hξ p hp
  obtain ⟨xs', hxs', hpc'⟩ := hp
  have hpt : (p.time : ℝ) = -a := by
    have h1 : Tendsto (fun n => ((xs' n).time : ℝ)) atTop (𝓝 (p.time : ℝ)) :=
      ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpc').1
    have he : (fun n => ((xs' n).time : ℝ)) = fun n => -sa (ξ n) (f (ξ n) (g (ξ n))) :=
      funext fun n => (hxs' n).1
    rw [he] at h1
    exact tendsto_nhds_unique h1 (hsk.comp hξ.tendsto_atTop).neg
  have hacc : IsLeftAccumulationTime R.times p.time := by
    intro ε hε
    refine ⟨(p.time : ℝ) - ε / 2, ?_, by linarith, by linarith⟩
    exact (Set.ext_iff.1 hR _).2 (mem_Iic.2 (by linarith))
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨r, hr, hb, hsub⟩ := (R.flow.mem_nhds_iff_exists_parabolicBall p hacc U).1 hU
  have hρ0 : (0 : ℝ) < r := hr
  set ρ : ℝ := (r : ℝ) with hρ
  set δ : ℝ := min (ρ / 4) (ρ ^ 2 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hgp := eventually_kernelWindowGood_of_pointConvergesWithin
    (P := fun o => limitRowFamily Z φ R (o.map fun j => κ (ξ j) (f (ξ j) (g (ξ j)))))
    (C.reindex (Option.map fun j => κ (ξ j) (f (ξ j) (g (ξ j)))))
    (fun o => ((MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map fun j => κ (ξ j) (f (ξ j) (g (ξ j)))))
      p xs' o).time : ℝ))
    (fun o => (MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map fun j => κ (ξ j) (f (ξ j) (g (ξ j)))))
      p xs' o).time.2)
    (fun o => (MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map fun j => κ (ξ j) (f (ξ j) (g (ξ j)))))
      p xs' o).point)
    hpc' (a := -a - ρ ^ 2) (b := -a - ρ ^ 2 / 2)
    (fun s hs => by
      have h1 : s ≤ -a - ρ ^ 2 / 2 := hs.2
      have h2 : 0 < ρ ^ 2 / 2 := by positivity
      refine ⟨?_, ?_⟩
      · change s ∈ R.times
        rw [hR]
        exact mem_Iic.2 (by linarith)
      · change s < (p.time : ℝ)
        rw [hpt]
        linarith) (ENNReal.ofReal_pos.2 hδ0)
  have hξt : Tendsto (fun j => ((ξ j : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hξ.tendsto_atTop)
  have hm0 : 0 < min δ (ρ ^ 2 / 2) := lt_min hδ0 (by positivity)
  have hball : ∀ᶠ j in atTop, z (ξ j) ∈ R.flow.parabolicBall p r hb := by
    filter_upwards [hgp, hξt.eventually_ge_atTop (max (ρ ^ 2) (1 / min δ (ρ ^ 2 / 2)))]
      with j hgj hj
    have hj1 : ρ ^ 2 ≤ ((ξ j : ℕ) : ℝ) + 1 := (le_max_left _ _).trans hj
    have hjpos : (0 : ℝ) < ((ξ j : ℕ) : ℝ) + 1 := by positivity
    have hj2 : 1 / (((ξ j : ℕ) : ℝ) + 1) ≤ min δ (ρ ^ 2 / 2) :=
      (one_div_le hjpos hm0).2 ((le_max_right _ _).trans hj)
    have hj3 : 1 / (((ξ j : ℕ) : ℝ) + 1) ≤ δ := hj2.trans (min_le_left _ _)
    have hj4 : 1 / (((ξ j : ℕ) : ℝ) + 1) ≤ ρ ^ 2 / 2 := hj2.trans (min_le_right _ _)
    have hWi : Icc (-a - ρ ^ 2) (-a - ρ ^ 2 / 2) ⊆
        Icc (-a - (((ξ j : ℕ) : ℝ) + 1)) (-a - 1 / (((ξ j : ℕ) : ℝ) + 1)) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hzg := limitRowDiagGood_of_kernelWindowGood
      (fun s hs => mem_Iic.2 (by
        have h1 : s ≤ -a - 1 / (((ξ j : ℕ) : ℝ) + 1) := hs.2
        have h2 : 0 < 1 / (((ξ j : ℕ) : ℝ) + 1) := by positivity
        linarith)) (hf (ξ j) (g (ξ j))).2.2
    have hpg := limitRowDiagGood_of_kernelWindowGood
      (fun s hs => mem_Iic.2 (by
        have h1 : s ≤ -a - ρ ^ 2 / 2 := hs.2
        have h2 : 0 < ρ ^ 2 / 2 := by positivity
        linarith)) hgj
    have hyy : xs' j = xs (ξ j) (f (ξ j) (g (ξ j))) :=
      LimitRow.slabSpaceTime_ext _ ((hxs' j).1.trans (hxs (ξ j) _).1.symm)
        ((hxs' j).2.trans (hxs (ξ j) _).2.symm)
    have hvolW : volume (Icc (-a - ρ ^ 2) (-a - ρ ^ 2 / 2)) = ENNReal.ofReal (ρ ^ 2 / 2) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    have hc₁ : ENNReal.ofReal (1 / (((ξ j : ℕ) : ℝ) + 1)) ≤ ENNReal.ofReal δ :=
      ENNReal.ofReal_le_ofReal hj3
    have hsum : ENNReal.ofReal (1 / (((ξ j : ℕ) : ℝ) + 1)) + ENNReal.ofReal δ ≤
        ENNReal.ofReal (δ + δ) := by
      rw [ENNReal.ofReal_add hδ0.le hδ0.le]
      exact add_le_add hc₁ le_rfl
    have hδ8 : δ ≤ ρ ^ 2 / 8 := min_le_right _ _
    have hδ4 : δ ≤ ρ / 4 := min_le_left _ _
    have hvol : ENNReal.ofReal (1 / (((ξ j : ℕ) : ℝ) + 1)) + ENNReal.ofReal δ <
        volume (Icc (-a - ρ ^ 2) (-a - ρ ^ 2 / 2)) := by
      rw [hvolW]
      exact hsum.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    obtain ⟨s, hsW, hsR, hsp, hsz, hW⟩ := LimitRowDiagGood.exists_lt hyy hzg hpg hWi hvol
      (fun s hs => by
        have h1 : s ≤ -a - ρ ^ 2 / 2 := hs.2
        have h2 : 0 < ρ ^ 2 / 2 := by positivity
        rw [hR]
        exact mem_Iic.2 (by linarith))
      (fun s hs => by
        have h1 : s ≤ -a - ρ ^ 2 / 2 := hs.2
        have h2 : 0 < ρ ^ 2 / 2 := by positivity
        rw [hzt]
        linarith)
      (fun s hs => by
        have h1 : s ≤ -a - ρ ^ 2 / 2 := hs.2
        have h2 : 0 < ρ ^ 2 / 2 := by positivity
        rw [hpt]
        linarith)
    refine mem_parabolicBall_of_wassersteinOnePrimal_lt R.flow p (z (ξ j))
      ((hzt (ξ j)).trans hpt.symm) r hb ⟨s, hsR⟩ ?_ hsp hsz ?_
    · have h1 : -a - ρ ^ 2 ≤ s := hsW.1
      change (p.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ s
      rw [NNReal.coe_pow, hpt]
      exact h1
    · refine hW.trans_lt ?_
      rw [add_comm]
      refine hsum.trans_lt ?_
      rw [show ((r : ℝ≥0∞)) = ENNReal.ofReal ρ from (ENNReal.ofReal_coe_nnreal).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)
  exact hball.mono fun j hj => hsub hj

end RicciFlow.Bamler.Structure
