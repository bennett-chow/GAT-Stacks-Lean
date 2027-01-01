/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Two
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle

/-! # Bamler III, Theorem 2.14 (Nash sentence) and Addendum 2.7, closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem `Thm_more_general_F_limit`
(l.666–671), last sentence; Addendum `Add_tangent_flow` (l.558–563), first sentence (l.559); the
standing remark l.681 ("every tangent flow has this property"); Theorem `Thm_NN_pass_to_limit`
(l.616–622).

The box `BamStructBoxes.bamStruct_add_2_7_Statement` is closed by
`bamStruct_add_2_7_of_children` over three new statement-only children and one open child of
box #3:

* `Box27FinalIntrinsicStatement` (**(N1), intrinsic form**): Theorem 2.10 at the added final
  point `x_∞` (`ν_{x_∞;t} = μ_{∞,t}`), for the intrinsic Nash entropies of the row pairs, under the
  null condition of `Box210NullEveryStatement`.
* `Box27RowNashStatement` (**(N2)**): `𝒩_{(μ_{i,t})}(τ) → 𝒩_{x_∞}(τ)`, under the same null
  condition.
* `Box27TangentLimitStatement` (**tangent flows are Subsection 2.3 limits**, l.681, with the
  compactness of Bamler II, Theorem 6.24): along a subsequence of any scales `λ_k → ∞`, the
  rescaled pairs of the past of `x` converge, on every compact window `[a, b] ⊂ (-∞, 0)`, to the
  limit of some `NoncollapsedRFLimit` with `T'_∞ = ∞`.
* `Box210NullEveryStatement` (box #3's child): `ν_{x;s}(𝒮*_s) = 0`.

Proved glue: the row identity `box210RowNash` turns the smooth entropies of (N1) into the
intrinsic ones (eventually `t'_i - τ` is a row time with room below, since `t'_i → 0`,
`τ < T_∞` and `T_i → T_∞`); the setting adapter `box210Setting`; and the identification with `Q`
on windows: by the triangle inequality, the rescaled pairs at the scales `λ_{g(k)}` are close
both to `L'` (child) and to `Q` (the tangent convergence, by window monotonicity), so the
`𝔽`-distance of `L'` and `Q` on `[a, b]` is below every `ε > 0`. No subsequence is taken in
any statement about `L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (N1), intrinsic form: Theorem 2.10 at the final point** (Bamler III, l.669–670,
"Theorem 2.10 continues to hold if `x'_∞ = x_∞`", with `ν_{x_∞;t} = μ_{∞,t}`, l.646–648). If the
row points `(x'_i, t'_i)` converge to `x_∞` within `L.C` and `τ ∈ (0, T_∞)`, the intrinsic Nash
entropies `𝒩_{x'_i}(τ)` of the row pairs converge to `𝒩_{x_∞}(τ)`, provided every conjugate
heat kernel `ν_{x;s}` of the limit vanishes on the non-smooth set (the conclusion of
`Box210NullEveryStatement`).

*Why true.* The proof of Theorem 15.45(a) (l.5276–5302) with `x'_∞ = x_∞`: (2.13) and the
convergence give a uniform lower bound for `𝒩_{x'_i}(τ)`, hence `f ≥ -C` and `∫ e^{-f/2} ≤ C`,
which pass to the density of `μ_{∞,-τ}` on `R*` (Bamler II, Theorem 9.21); `μ_{∞,-τ}(𝒮*) = 0`
follows from the null hypothesis by the reproduction formula, and Cauchy–Schwarz controls the
rest. -/
def Box27FinalIntrinsicStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)), L.ConvergesToFinal t' x' →
      ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
        Tendsto (fun i => limitPointedNash (pairFamily L.toSmoothSeq Tinf L.limit (some i)).flow
            n ⟨t' i, x' i⟩ τ) atTop (𝓝 (L.limitNash τ))

/-- **Child (N2): the Nash entropies of the conjugate heat flows of the rows converge**
(Bamler III, l.670–671): for `τ ∈ (0, T_∞)`, `𝒩_{(μ_{i,t})}(τ) → 𝒩_{x_∞}(τ)`, along the whole
sequence, under the null condition of `Box210NullEveryStatement`.

*Why true.* The same argument as (N1) with `μ_i` in place of `ν_{x'_i, t'_i}`: `μ_{i,t}`
converges within `L.C` to `μ_{∞,t}` on compact windows (the field `L.converges`), (2.13) and the
monotonicity of `τ ↦ 𝒩_{(μ_{i,t})}(τ)` give the uniform lower bound, and the density passes to
the limit on `R*` while `μ_{∞,-τ}(𝒮*) = 0`. -/
def Box27RowNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
      Tendsto (fun i => L.toSmoothSeq.rowNash i τ) atTop (𝓝 (L.limitNash τ))

/-- **Child: rescalings at a point converge to a Subsection 2.3 limit with `T'_∞ = ∞`** (Bamler
III, l.559 and l.681, "every tangent flow has this property"; Bamler II, Theorem 6.24 and the
compactness of `H_n`-concentrated pairs). For `x ∈ 𝒳_t` and scales `λ_k → ∞` there are
`Y'_0, τ'_0`, a `NoncollapsedRFLimit n Y'_0 τ'_0 ∞` and a subsequence `g` such that on every
compact window `[a, b] ⊂ (-∞, 0)` the rescaled pairs of the past of `x` at the scales `λ_{g(k)}`
are eventually defined on `[a, b]` and `𝔽`-close there to the limit of `L'`.

*Why true.* Choose `x_i ∈ M_i` at times `t_i` converging to `x` within `L.C`; the rows of `L'` are
the rescaled rows `(M_{i_k}, λ_k² g_{i_k, t_{i_k} + λ_k^{-2} t})` on `(-λ_k²(T_{i_k} + t_{i_k}), 0)`
with the rescaled conjugate heat kernels of `(x_{i_k}, t_{i_k})` (variance `→ 0` at `0`), along a
diagonal subsequence; by Bamler II, Theorem 6.24 and `𝔽`-compactness they converge to a future
continuous, `H_n`-concentrated limit of full support over `(-∞, 0)` that is the limit of the
rescalings of `𝒳` at `x`; (2.13) for `L'` follows from (2.13) for `L` and the monotonicity of
the pointed Nash entropy. -/
def Box27TangentLimitStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (x : L.flow.Slice t) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)],
    Tendsto (fun k => (scale k : ℝ)) atTop atTop →
    ∃ (Y₀' τ₀' : ℝ) (L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤) (g : ℕ → ℕ), StrictMono g ∧
      ∀ a b : ℝ, a < b → ∀ hb : b < 0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
        ∃ h : Icc a b ⊆
            parabolicTimes (L.limit.times ∩ Iic (t : ℝ)) (scale (g k))
              (-((scale (g k) : ℝ) ^ 2 * t)),
          fDistance (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
            ((L.flow.rescaledPointedPair t x (scale (g k))).restrict h) ∅ < ε

/-- Eventually `t'_i - τ` is a row time with a row time below it, when `t'_i → 0` and
`τ ∈ (0, T_∞)`. -/
theorem NoncollapsedRFLimit.eventually_final_row_times {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    {t' : ∀ i, limitTimes (L.toSmoothSeq.T i)} (ht : Tendsto (fun i => (t' i : ℝ)) atTop (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) (hτT : ENNReal.ofReal τ < Tinf) :
    ∀ᶠ i in atTop, (t' i : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some i)).times ∧
      ∃ s ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some i)).times, s < (t' i : ℝ) - τ := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hτT
  have hof : Tendsto (fun i => ENNReal.ofReal (τ - (t' i : ℝ))) atTop (𝓝 (ENNReal.ofReal τ)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (by simpa using ht.const_sub τ)
  filter_upwards [hof.eventually (gt_mem_nhds hr1), L.T_tendsto.eventually (lt_mem_nhds hr2)]
    with i h1 h2
  have hmem : (t' i : ℝ) - τ ∈ limitTimes (L.toSmoothSeq.T i) :=
    ⟨by linarith [(t' i).2.1], by rw [neg_sub]; exact h1.trans h2⟩
  rw [L.pairs_times (some i)]
  exact ⟨hmem, limitTimes_leftOpen _ _ hmem⟩

/-- **The identification on a window.** If the rescaled pairs of the past of `x` at the scales of
a tangent flow `Q` are eventually defined on `[a, b] ⊂ (-∞, 0)` and `𝔽`-close there to a pair
`P'` over `(-∞, 0)`, then `P'` and `Q` have `𝔽`-distance `0` on `[a, b]`. -/
theorem fDistance_eq_zero_of_tangent {I : Set ℝ} {F : MetricFlow.{0} I} {t : I} {x : F.Slice t}
    (P' : MetricFlowPair.{0} (limitTimes ⊤)) {Q : MetricFlowPair.{0} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)] (hQ : F.IsTangentFlowAlong t x Q scale)
    (hI : I.OrdConnected) {a b : ℝ} (hb : b < 0)
    (hconv : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
      ∃ h : Icc a b ⊆ parabolicTimes (I ∩ Iic (t : ℝ)) (scale k) (-((scale k : ℝ) ^ 2 * t)),
        fDistance (P'.restrict (Icc_subset_limitTimes_top (a := a) hb))
          ((F.rescaledPointedPair t x (scale k)).restrict h) ∅ < ε) :
    fDistance (P'.restrict (Icc_subset_limitTimes_top (a := a) hb))
      (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ = 0 := by
  have hQp := (isTangentFlowAlong_iff_isPastTangentAlong F t x Q scale).1 hQ
  have hK : (I ∩ Iic (t : ℝ)).OrdConnected := hI.inter ordConnected_Iic
  have ht : (t : ℝ) ∈ I ∩ Iic (t : ℝ) := ⟨t.2, mem_Iic.mpr le_rfl⟩
  set T : ℝ := max 1 (-a)
  have hT : 0 < T := lt_max_of_lt_left one_pos
  have hab' : Icc a b ⊆ Icc (-T) 0 := fun s hs =>
    ⟨(neg_le.mpr (le_max_right _ _)).trans hs.1, hs.2.trans hb.le⟩
  have key : ∀ ε : ℝ≥0∞, 0 < ε →
      fDistance (P'.restrict (Icc_subset_limitTimes_top (a := a) hb))
        (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ ≤ ε + ε := by
    intro ε hε
    obtain ⟨k, ⟨h, hk1⟩, hW, hdist⟩ := ((hconv ε hε).and
      ((hQp.eventually_Icc_subset hK ht T hT).and
        ((hQ.2.1 T hT).eventually (gt_mem_nhds hε)))).exists
    have hWI : Icc ((t : ℝ) - T / (scale k : ℝ) ^ 2) t ⊆ I := hW.trans inter_subset_left
    have habW : Icc a b ⊆ tangentWindow I t (scale k) T :=
      (tangentWindow_eq_Icc (c := scale k) hWI).symm ▸ hab'
    have h2 := (fDistance_restrict_le_of_subset (F.rescaledPointedPair t x (scale k)) Q
      (tangentWindow_subset_domain I t (scale k) T) (tangentWindow_subset_Iic I t (scale k) T)
      habW measurableSet_Icc ∅).trans_lt hdist
    rw [empty_inter] at h2
    exact (fDistance_triangle _ ((F.rescaledPointedPair t x (scale k)).restrict h) _ ∅).trans
      (add_le_add hk1.le h2.le)
  refine le_zero_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  have := key ((ε : ℝ≥0∞) / 2) (ENNReal.div_pos_iff.mpr ⟨by exact_mod_cast hε.ne', by simp⟩)
  rw [zero_add]
  rwa [ENNReal.add_halves] at this

/-- **Bamler III, Theorem 2.14 (Nash sentence) and Addendum 2.7, first sentence**, closed over
the children. -/
theorem bamStruct_add_2_7_of_children (hfin : Box27FinalIntrinsicStatement)
    (hrow : Box27RowNashStatement) (htan : Box27TangentLimitStatement)
    (hnull : Box210NullEveryStatement) : BamStructBoxes.bamStruct_add_2_7_Statement := by
  intro n _ Y₀ τ₀ Tinf L
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  have hnullL := hnull L hS hIn
  refine ⟨⟨fun t' x' hc τ hτ hτT => ?_, fun τ hτ hτT => hrow L hS hIn hnullL τ hτ hτT⟩, ?_⟩
  · refine (hfin L hS hIn hnullL t' x' hc τ hτ hτT).congr' ?_
    filter_upwards [L.eventually_final_row_times hc.1 hτ hτT] with i hi
    exact box210RowNash L i ⟨t' i, x' i⟩ τ hτ hi.1 hi.2
  · intro t x Q hQ
    obtain ⟨scale, hs, hscale, hQa⟩ := hQ
    obtain ⟨Y₀', τ₀', L', g, hg, hconv⟩ := htan L t x scale hscale
    refine ⟨Y₀', τ₀', L', fun a b hab hb => ?_⟩
    exact @fDistance_eq_zero_of_tangent _ _ _ _ L'.limit _ (scale ∘ g) (fun k => hs (g k))
      (hQa.comp_strictMono hg) L.ordConnected _ _ hb (hconv a b hab hb)

end RicciFlow.Bamler.Structure
