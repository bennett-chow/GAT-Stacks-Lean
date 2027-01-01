/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalCloseProof
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # Separation of distinct same-time points under two atlas members

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), proof l.6018–6186, in atlas form.

`limitRowGlueLocalSeparated` proves `LimitRowGlueLocalSeparatedStatement E`.

* `lrgls_pointConvergesWithin_of_edist`: if the stage points `c^α_n(y_n, s_n)` converge within
  the correspondence to `x_∞`, then so do stage points `c^β_n(y'_n, s_n)` at the same times whose
  slice distance to them tends to `0` (`PointConvergesWithin.of_tendsto_edist`, the
  `W₁`-contraction of conjugate heat kernels).
* `lrgls_separated_uniform`: for two atlas members `Kα`, `Kβ` and a compact set `L` of distinct
  same-time pairs of the window limit, in the two chart images at interior chart times, the
  stage points over the two entries of a pair of `L` are eventually `δ`-apart, for some `δ > 0`.
  Otherwise there are stages `n_j` and pairs of `L` at stage distance `< 1/(j+1)`; after a
  further subsequence the chart coordinates converge to those of a pair `(x, y)` of `L`. The
  `Kα`-stage points converge within the correspondence to `x` and the `Kβ`-stage points to `y`
  (field (c), `converges_iff`); by the first result the `Kβ`-stage points also converge to `x`,
  and the uniqueness of within-limits in the charts (`ConvergenceChart.eq_of_pointConvergesWithin`)
  gives `x = y`, a contradiction.
* `limitRowGlueLocalSeparated`: the row form, by the adapter of `limitRowGlueLocalClose`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Within-convergence passes to nearby stage chart points at the same times.** -/
theorem lrgls_pointConvergesWithin_of_edist (xInf : (P none).flow.SpaceTime)
    (cα cβ : ∀ n, (P (some n)).flow.RegularChart) (yα : ∀ n, (cα n).Carrier)
    (yβ : ∀ n, (cβ n).Carrier) (s : ℕ → ℝ) (hα : ∀ n, s n ∈ (cα n).times)
    (hβ : ∀ n, s n ∈ (cβ n).times) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin
      (fun o => (extend xInf (fun n => (cα n).toSpaceTime (yα n, ⟨s n, hα n⟩)) o).time)
      (fun o => (extend xInf (fun n => (cα n).toSpaceTime (yα n, ⟨s n, hα n⟩)) o).point) J₀)
    (hd : Tendsto (fun n => edist ((cβ n).slice ⟨s n, hβ n⟩ (yβ n))
      ((cα n).slice ⟨s n, hα n⟩ (yα n))) atTop (𝓝 0)) :
    C.PointConvergesWithin
      (fun o => (extend xInf (fun n => (cβ n).toSpaceTime (yβ n, ⟨s n, hβ n⟩)) o).time)
      (fun o => (extend xInf (fun n => (cβ n).toSpaceTime (yβ n, ⟨s n, hβ n⟩)) o).point) J₀ := by
  let X : ∀ o, (P o).flow.SpaceTime :=
    extend xInf (fun n => (cα n).toSpaceTime (yα n, ⟨s n, hα n⟩))
  let yo : ∀ o, (P o).flow.Slice (X o).time := fun o =>
    match o with
    | none => xInf.point
    | some n => (cβ n).slice ⟨s n, hβ n⟩ (yβ n)
  have h := hx.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o => (⟨(X o).time, yo o⟩ : (P o).flow.SpaceTime)) =
      extend xInf (fun n => (cβ n).toSpaceTime (yβ n, ⟨s n, hβ n⟩)) := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY J₀).1 h

/-- **Separation of distinct same-time pairs, uniformly on compacta, in the abstract
setting.** See the module docstring. -/
theorem lrgls_separated_uniform {H : ℝ≥0} (hS : Setting P C J H) (Kα Kβ : ConvergenceChart P C J)
    (L : Set ((P none).flow.SpaceTime × (P none).flow.SpaceTime)) (hL : IsCompact L)
    (hLd : ∀ w ∈ L, w.1 ∈ range Kα.lim.toSpaceTime ∧ w.2 ∈ range Kβ.lim.toSpaceTime ∧
      (w.1.time : ℝ) = w.2.time ∧ w.1 ≠ w.2 ∧ (w.1.time : ℝ) ∈ interior Kα.lim.times ∧
      (w.2.time : ℝ) ∈ interior Kβ.lim.times) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ (p : Kα.lim.Carrier × Kα.lim.times) (q : Kβ.lim.Carrier × Kβ.lim.times),
        (Kα.lim.toSpaceTime p, Kβ.lim.toSpaceTime q) ∈ L →
        ∀ (hsn : (p.2 : ℝ) ∈ (Kα.chart n).times) (htn : (p.2 : ℝ) ∈ (Kβ.chart n).times),
          ENNReal.ofReal δ ≤ edist ((Kα.chart n).slice ⟨p.2, hsn⟩ (Kα.toCarrier n p.1))
            ((Kβ.chart n).slice ⟨p.2, htn⟩ (Kβ.toCarrier n q.1)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kα.lim.dim))
    Kα.lim.Carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kβ.lim.dim))
    Kβ.lim.Carrier
  by_contra hcon
  have hfreq : ∀ j : ℕ, ∃ᶠ n in atTop,
      ∃ (p : Kα.lim.Carrier × Kα.lim.times) (q : Kβ.lim.Carrier × Kβ.lim.times),
        (Kα.lim.toSpaceTime p, Kβ.lim.toSpaceTime q) ∈ L ∧
        ∃ (hsn : (p.2 : ℝ) ∈ (Kα.chart n).times) (htn : (p.2 : ℝ) ∈ (Kβ.chart n).times),
          edist ((Kα.chart n).slice ⟨p.2, hsn⟩ (Kα.toCarrier n p.1))
            ((Kβ.chart n).slice ⟨p.2, htn⟩ (Kβ.toCarrier n q.1)) <
            ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    by_contra hj
    rw [not_frequently] at hj
    refine hcon ⟨1 / ((j : ℝ) + 1), by positivity, hj.mono fun n hn p q hpq hsn htn => ?_⟩
    exact not_lt.1 fun h => hn ⟨p, q, hpq, hsn, htn, h⟩
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfreq
  choose p q hpqL hsn htn hbad using hφP
  have hiα : IsInducing Kα.lim.toSpaceTime := Kα.lim.isOpenEmbedding.isInducing
  have hiβ : IsInducing Kβ.lim.toSpaceTime := Kβ.lim.isOpenEmbedding.isInducing
  have hf : IsInducing (Prod.map Kα.lim.toSpaceTime Kβ.lim.toSpaceTime) := hiα.prodMap hiβ
  have hLc : IsCompact (Prod.map Kα.lim.toSpaceTime Kβ.lim.toSpaceTime ⁻¹' L) :=
    hf.isCompact_preimage' hL fun w hw => ⟨((hLd w hw).1.choose, (hLd w hw).2.1.choose),
      Prod.ext (hLd w hw).1.choose_spec (hLd w hw).2.1.choose_spec⟩
  obtain ⟨w, hw, ψ, hψ, hconv⟩ := hLc.tendsto_subseq (x := fun j => (p j, q j)) hpqL
  obtain ⟨-, -, htw, hne, hintα, hintβ⟩ := hLd _ hw
  have hintα' : (w.1.2 : ℝ) ∈ interior Kα.lim.times := hintα
  have hintβ' : (w.2.2 : ℝ) ∈ interior Kβ.lim.times := hintβ
  have htw' : (w.1.2 : ℝ) = w.2.2 := htw
  have htq : ∀ j, ((q j).2 : ℝ) = (p j).2 := fun j => ((hLd _ (hpqL j)).2.2.1).symm
  set ν : ℕ → ℕ := φ ∘ ψ with hνdef
  have hν : StrictMono ν := hφ.comp hψ
  have hP' : Tendsto (fun k => p (ψ k)) atTop (𝓝 w.1) := (continuous_fst.tendsto _).comp hconv
  have hQ' : Tendsto (fun k => q (ψ k)) atTop (𝓝 w.2) := (continuous_snd.tendsto _).comp hconv
  set ts : ℕ → ℝ := fun k => ((p (ψ k)).2 : ℝ) with htsdef
  have hts : Tendsto ts atTop (𝓝 (w.1.2 : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hP'
  have hts' : Tendsto ts atTop (𝓝 (w.2.2 : ℝ)) := by rw [← htw']; exact hts
  -- the `Kα`-stage points converge to `x` and the `Kβ`-stage points to `y`
  have hα := (Kα.converges_iff ν hν w.1.1 w.1.2
      (fun k => (Kα.chart (ν k)).toSpaceTime (Kα.toCarrier (ν k) (p (ψ k)).1,
        ⟨ts k, hsn (ψ k)⟩))).2
    ⟨fun k => ((p (ψ k)).1, ts k), Eventually.of_forall fun k =>
      ⟨hsn (ψ k), (p (ψ k)).2.2, rfl⟩,
      ((continuous_fst.tendsto _).comp hP').prodMk_nhds hts⟩
  have hβ := (Kβ.converges_iff ν hν w.2.1 w.2.2
      (fun k => (Kβ.chart (ν k)).toSpaceTime (Kβ.toCarrier (ν k) (q (ψ k)).1,
        ⟨ts k, htn (ψ k)⟩))).2
    ⟨fun k => ((q (ψ k)).1, ts k), Eventually.of_forall fun k =>
      ⟨htn (ψ k), by have h := (q (ψ k)).2.2; rw [htq (ψ k)] at h; exact h, rfl⟩,
      ((continuous_fst.tendsto _).comp hQ').prodMk_nhds hts'⟩
  -- the stage distances tend to `0`
  have hup : Tendsto (fun k => ENNReal.ofReal (1 / ((ψ k : ℝ) + 1))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    rw [ENNReal.ofReal_zero] at h
    exact h
  have hd : Tendsto (fun k => edist
      ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) (q (ψ k)).1))
      ((Kα.chart (ν k)).slice ⟨ts k, hsn (ψ k)⟩ (Kα.toCarrier (ν k) (p (ψ k)).1)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
      fun k => (edist_comm _ _).le.trans (hbad (ψ k)).le
  -- so the `Kβ`-stage points converge to `x` as well
  have hαβ := lrgls_pointConvergesWithin_of_edist (P := fun o => P (o.map ν))
    (C := C.reindex (Option.map ν))
    (Kα.lim.toSpaceTime (w.1.1, w.1.2)) (fun k => Kα.chart (ν k)) (fun k => Kβ.chart (ν k))
    (fun k => Kα.toCarrier (ν k) (p (ψ k)).1) (fun k => Kβ.toCarrier (ν k) (q (ψ k)).1) ts
    (fun k => hsn (ψ k)) (fun k => htn (ψ k)) hα hd
  have hlim := ConvergenceChart.eq_of_pointConvergesWithin (hS.comp_strictMono hν)
    (Kα.comp hν) (Kβ.comp hν) (p := w.1.1) (q := w.2.1) (t := w.1.2) (t' := w.2.2)
    hintα' hintβ' hαβ hβ
  exact hne hlim

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowGlueLocalSeparatedStatement E`**: distinct same-time pairs of a compact set stay a
fixed row distance apart under the local maps of two atlas members. See the module
docstring. -/
theorem limitRowGlueLocalSeparated : LimitRowGlueLocalSeparatedStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M _ hS τ hτ Kα Kβ L hL hLd
  have hS' := hS.comp_strictMono hτ
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set Jw : Set ℝ := (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times with hJwdef
  have hJc : Jw.OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hJ : ∀ t : Jw, IsLeftAccumulationTime Jw t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  set e := R.flow.restrictSpaceTimeHomeomorph (inter_subset_right : Jw ⊆ R.times) hJ
  have hJmem : ∀ x : R.flow.SpaceTime, (x.time : ℝ) ∈ Ioo a 0 → (x.time : ℝ) ∈ Jw :=
    fun x h => ⟨⟨h.2.le, h⟩, x.time.2⟩
  set Ls : Set ({x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} ×
      {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw}) :=
    Prod.map Subtype.val Subtype.val ⁻¹' L with hLsdef
  have hLs : IsCompact Ls := by
    have hemb : Topology.IsEmbedding (Prod.map
        (Subtype.val : {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} → R.flow.SpaceTime)
        (Subtype.val : {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} → R.flow.SpaceTime)) :=
      Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
    rw [hemb.isCompact_iff]
    convert hL using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := hLd z hz
      exact ⟨(⟨z.1, hJmem _ h1⟩, ⟨z.2, hJmem _ h2⟩), hz, rfl⟩
  set L' : Set ((limitRowWindow Z φ R M a none).flow.SpaceTime ×
      (limitRowWindow Z φ R M a none).flow.SpaceTime) := Prod.map e.symm e.symm '' Ls
    with hL'def
  have hL' : IsCompact L' := hLs.image (e.symm.continuous.prodMap e.symm.continuous)
  have hL'd : ∀ w ∈ L', w.1 ∈ range Kα.lim.toSpaceTime ∧ w.2 ∈ range Kβ.lim.toSpaceTime ∧
      (w.1.time : ℝ) = w.2.time ∧ w.1 ≠ w.2 ∧ (w.1.time : ℝ) ∈ interior Kα.lim.times ∧
      (w.2.time : ℝ) ∈ interior Kβ.lim.times := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hx, hy, ht, hne⟩ := hLd _ hxy
    refine ⟨hx.choose_spec, hy.choose_spec, ht, fun h => hne ?_,
      lrgl_time_mem_interior hlim hZ Kα hx,
      lrgl_time_mem_interior hlim hZ Kβ hy⟩
    exact congrArg Subtype.val (e.symm.injective h)
  obtain ⟨δ, hδ, hev⟩ := lrgls_separated_uniform hS' Kα Kβ L' hL' hL'd
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, Kα.eventually_embedding, Kβ.eventually_embedding] with n hn hαn hβn
  intro z hz
  obtain ⟨hx, hy, ht, -⟩ := hLd z hz
  obtain ⟨qα, hqα⟩ := hx.choose_spec
  obtain ⟨qβ, hqβ⟩ := hy.choose_spec
  have htα : (qα.2 : ℝ) = z.1.time := congrArg (fun w => (w.time : ℝ)) hqα
  have htβ : (qβ.2 : ℝ) = z.2.time := congrArg (fun w => (w.time : ℝ)) hqβ
  have hsn : (qα.2 : ℝ) ∈ (Kα.chart n).times := hαn.1 qα.2.2
  have hqβt : (qα.2 : ℝ) ∈ Kβ.lim.times := by rw [htα, ht, ← htβ]; exact qβ.2.2
  have htn : (qα.2 : ℝ) ∈ (Kβ.chart n).times := hβn.1 hqβt
  set qβ' : Kβ.lim.Carrier × Kβ.lim.times := (qβ.1, ⟨qα.2, hqβt⟩) with hqβ'def
  have hqq : qβ' = qβ := Prod.ext rfl (Subtype.ext (htα.trans (ht.trans htβ.symm)))
  have hqβ' : Kβ.lim.toSpaceTime qβ' =
      limitRowWindowPoint Z φ R M a z.2.time.2 hy.choose z.2.point := by rw [hqq]; exact hqβ
  rw [lrglMap_eq Kα n hx qα hqα hsn, lrglMap_eq Kβ n hy qβ' hqβ' htn]
  have hzL' : (Prod.map e.symm e.symm (⟨z.1, hJmem _ hx.choose⟩, ⟨z.2, hJmem _ hy.choose⟩) :
      (limitRowWindow Z φ R M a none).flow.SpaceTime ×
        (limitRowWindow Z φ R M a none).flow.SpaceTime) ∈ L' := ⟨_, hz, rfl⟩
  have hmemL : (Kα.lim.toSpaceTime qα, Kβ.lim.toSpaceTime qβ') ∈ L' := by
    rw [hqα, hqβ']
    exact hzL'
  have h := hn qα qβ' hmemL hsn htn
  have h' : ENNReal.ofReal δ ≤ riemannianEDistOf (I := 𝓘(ℝ, E))
      ((Z (φ (τ n + M))).shiftMetric qα.2)
      (((Kα.chart n).slice ⟨qα.2, hsn⟩ (Kα.toCarrier n qα.1)).val : (Z (φ (τ n + M))).M)
      (((Kβ.chart n).slice ⟨qα.2, htn⟩ (Kβ.toCarrier n qβ'.1)).val : (Z (φ (τ n + M))).M) := h
  rw [← htα, ← LimitRow.shiftMetric_apply]
  exact h'

end RicciFlow.Bamler.Structure
