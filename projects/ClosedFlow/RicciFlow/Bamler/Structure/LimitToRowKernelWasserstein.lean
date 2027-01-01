/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergesWithinHistory
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # A limit `W₁` bound passes back to the rows

Bamler II, arXiv:2008.09298v2, Definition 6.10 (convergence of points within a correspondence,
in its kernel form `Correspondence.pointConvergesWithin_iff`); used in Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`).

`limitToRowKernelWasserstein_le` proves `LimitToRowKernelWassersteinStatement`: for ANY family of
metric flow pairs `P` and ANY correspondence `C` (complete separable ambient slices,
order-connected limit times contained in the ambient time set), if row points `xs n → a` and
`xs' n → b` within `C` (Definition 6.10, any retained sets), the limit kernels of `a` and `b` are
`W₁`-within `Λ` at a limit time `r` before both, and `s < r` is a limit time, then for every
`ε > 0`, eventually the row kernels of `xs n` and `xs' n` are `W₁`-within `Λ + ε` at every row
time `τ ≤ s`.

*Route.* The converse of `limitKernelWasserstein_le_of_pointConvergesWithin`
(`CentredBaseKernelChartLimitIdentify.lean`). On `[s, r]` the kernel form of Definition 6.10
gives exceptional sets `E n`, `E' n` of volume tending to `0`; eventually their union is smaller
than `[s, r]`, so for each such `n` there is a good time `tₙ ∈ [s, r]`. At `tₙ` the embedded row
kernels are `ε/2`-close to the embedded limit kernels, the limit cost at `tₙ` is at most the one
at `r` (`wassersteinOnePrimal_kernel_mono_of_terminal_times`), and the embeddings are
isometries of complete separable slices; finally the row cost at `τ ≤ s ≤ tₙ` is at most the one
at `tₙ` (row monotonicity). No row hypothesis beyond the convergence is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

/-- **A limit `W₁` bound passes to the rows** (Bamler II, Definition 6.10, kernel form). For any
correspondence `C` with complete separable ambient slices, order-connected limit times inside
the ambient time set, row points `xs n → a`, `xs' n → b` within `C`, limit times `s < r` before
`t(a)` and `t(b)` with `d_{W₁}(ν_{a; r}, ν_{b; r}) ≤ Λ`, and `ε > 0`: eventually, at every row time
`τ ≤ s`, `d_{W₁}(ν_{xs n; τ}, ν_{xs' n; τ}) ≤ Λ + ε`. -/
def LimitToRowKernelWassersteinStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A),
    (∀ t, CompleteSpace (C.Space t)) → (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) →
    (P none).times.OrdConnected → (P none).times ⊆ A →
    ∀ {J J' : Set ℝ} (a b : (P none).flow.SpaceTime)
      (xs xs' : ∀ n, (P (some n)).flow.SpaceTime),
    C.PointConvergesWithin (fun o => (extend a xs o).time) (fun o => (extend a xs o).point) J →
    C.PointConvergesWithin (fun o => (extend b xs' o).time)
      (fun o => (extend b xs' o).point) J' →
    ∀ (s r : (P none).times) (hra : r < a.time) (hrb : r < b.time), s < r →
    ∀ (Λ ε : ℝ≥0∞), 0 < ε →
    wassersteinOnePrimal ((P none).flow.kernelProbability r a.time hra.le a.point)
      ((P none).flow.kernelProbability r b.time hrb.le b.point) ≤ Λ →
    ∀ᶠ n in atTop, ∀ (τ : (P (some n)).times), (τ : ℝ) ≤ s →
      ∀ (h₁ : τ ≤ (xs n).time) (h₂ : τ ≤ (xs' n).time),
      wassersteinOnePrimal ((P (some n)).flow.kernelProbability τ (xs n).time h₁ (xs n).point)
        ((P (some n)).flow.kernelProbability τ (xs' n).time h₂ (xs' n).point) ≤ Λ + ε

/-- **`LimitToRowKernelWassersteinStatement`.** Pick, for each large `n`, a time of `[s, r]`
off both exceptional sets; compare there through the embedded limit kernels, then contract
from that time down to `τ`. -/
theorem limitToRowKernelWasserstein_le : LimitToRowKernelWassersteinStatement.{u, v} := by
  intro I P A C hcomp hsep hord hA J J' a b xs xs' h h' s r hra hrb hsr Λ ε hε hΛ
  rw [Correspondence.pointConvergesWithin_iff] at h h'
  have hsr' : (s : ℝ) < r := hsr
  have hIcc : Icc (s : ℝ) r ⊆ (P none).times ∩ Iio (a.time : ℝ) := fun t ht =>
    ⟨hord.out s.2 r.2 ht, ht.2.trans_lt hra⟩
  have hIcc' : Icc (s : ℝ) r ⊆ (P none).times ∩ Iio (b.time : ℝ) := fun t ht =>
    ⟨hord.out s.2 r.2 ht, ht.2.trans_lt hrb⟩
  obtain ⟨-, -, E, -, hev, hEv, hbd⟩ := h.2 s r hIcc
  obtain ⟨-, -, E', -, hev', hEv', hbd'⟩ := h'.2 s r hIcc'
  have hD : Tendsto (fun n => volume (E n ∪ E' n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => volume (E n) + volume (E' n)) atTop (𝓝 0) := by
      simpa using hEv.add hEv'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) fun n => measure_union_le _ _
  have hvol : (0 : ℝ≥0∞) < volume (Icc (s : ℝ) r) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hsr')
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hev, hev', hbd _ hε2, hbd' _ hε2, hD.eventually_lt_const hvol] with n hn hn'
    hb1 hb2 hvn τ hτ h₁ h₂
  obtain ⟨t, htI, htE⟩ : ∃ t ∈ Icc (s : ℝ) r, t ∉ E n ∪ E' n := by
    by_contra hcon
    exact (measure_mono (fun x hx => not_not.1 fun hx' => hcon ⟨x, hx, hx'⟩ :
      Icc (s : ℝ) r ⊆ E n ∪ E' n)).not_gt hvn
  rw [mem_union, not_or] at htE
  obtain ⟨hrE, hrE'⟩ := htE
  have hrS : t ∈ (P none).times ∩ Iio (a.time : ℝ) := hIcc htI
  have hrS' : t ∈ (P none).times ∩ Iio (b.time : ℝ) := hIcc' htI
  have hrA : t ∈ (P none).times ∩ Iio (a.time : ℝ) ∩ (A ∩ Icc (s : ℝ) r) :=
    ⟨hrS, hA hrS.1, htI⟩
  have hrA' : t ∈ (P none).times ∩ Iio (b.time : ℝ) ∩ (A ∩ Icc (s : ℝ) r) :=
    ⟨hrS', hA hrS'.1, htI⟩
  obtain ⟨-, hS1, hS2⟩ := hn
  obtain ⟨-, hS1', -⟩ := hn'
  have hc := hS2 ⟨hrA, hrE⟩
  have hrn : t ∈ (P (some n)).times ∩ Iio ((xs n).time : ℝ) :=
    (hS1.symm.subset ⟨hrA, hrE⟩).1.1
  have hrn' : t ∈ (P (some n)).times ∩ Iio ((xs' n).time : ℝ) :=
    (hS1'.symm.subset ⟨hrA', hrE'⟩).1.1
  have e1 := hb1 t hrn hrS hc hrE
  have e2 := hb2 t hrn' hrS' hc hrE'
  rw [wassersteinOnePrimal_comm] at e2
  set C' := C.restrictTime (inter_subset_left : A ∩ Icc (s : ℝ) r ⊆ A)
  have : CompleteSpace (C'.Space ⟨t, C'.subset_ambient none hc.2⟩) := hcomp _
  have : TopologicalSpace.SeparableSpace (C'.Space ⟨t, C'.subset_ambient none hc.2⟩) :=
    hsep _
  have hiso := C'.isometry_embedding none ⟨t, hc.2⟩
  have hison := C'.isometry_embedding (some n) ⟨t, hc.1⟩
  -- the limit cost at `t` is at most the one at `r`
  have htr : (⟨t, hrS.1⟩ : (P none).times) ≤ r := htI.2
  have hlim : wassersteinOnePrimal
      ((P none).flow.kernelProbability ⟨t, hrS.1⟩ a.time hrS.2.le a.point)
      ((P none).flow.kernelProbability ⟨t, hrS.1⟩ b.time hrS'.2.le b.point) ≤ Λ :=
    ((P none).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times ⟨t, hrS.1⟩ r a.time
      b.time htr hra.le hrb.le a.point b.point).trans hΛ
  -- the row cost at `t`
  have hrow : wassersteinOnePrimal
      ((P (some n)).flow.kernelProbability ⟨t, hrn.1⟩ (xs n).time hrn.2.le (xs n).point)
      ((P (some n)).flow.kernelProbability ⟨t, hrn'.1⟩ (xs' n).time hrn'.2.le
        (xs' n).point) ≤ Λ + ε := by
    rw [← wassersteinOnePrimal_map_eq_of_complete_source _ _ hison]
    rw [← wassersteinOnePrimal_map_eq_of_complete_source _ _ hiso] at hlim
    refine (wassersteinOnePrimal_triangle _ (((P none).flow.kernelProbability ⟨t, hrS.1⟩
      a.time hrS.2.le a.point).map (C'.embedding none ⟨t, hc.2⟩)) _).trans ?_
    refine (add_le_add e1 ((wassersteinOnePrimal_triangle _
      (((P none).flow.kernelProbability ⟨t, hrS.1⟩ b.time hrS'.2.le
        b.point).map (C'.embedding none ⟨t, hc.2⟩)) _).trans (add_le_add hlim e2))).trans ?_
    rw [← add_assoc, add_comm (ε / 2) Λ, add_assoc, ENNReal.add_halves]
  have hτt : τ ≤ (⟨t, hrn.1⟩ : (P (some n)).times) := hτ.trans htI.1
  exact ((P (some n)).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times τ ⟨t, hrn.1⟩
    (xs n).time (xs' n).time hτt hrn.2.le hrn'.2.le (xs n).point (xs' n).point).trans hrow

end RicciFlow.Bamler.Structure
