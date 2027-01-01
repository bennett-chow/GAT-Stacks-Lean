/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowApproximationProof
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel
import RicciFlow.MeasureTheory.WassersteinOne.PairComparison

/-! # The kernel transport liminf, over the past limit at a regular point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`
(l.4650–4660), with Bamler II `Thm_ConvImpliesStrict`. The frozen child
`Thm1560KernelTransportLiminfStatement` (`Thm1560RowApproximationProof.lean`) is closed over one
statement about the limit flow alone.

* `Thm1560LimitKernelPastLimitStatement` (**child**): for `z, x ∈ ℛ` with `𝔱x < 𝔱z`, the
  transport `d_{W₁}(ν_{z;s}, ν_{x;s})` approaches `d_{W₁}(ν_{z;𝔱x}, δ_x)` from below as
  `s ↑ 𝔱x`, in the form: for each `ε > 0` there is `s₀ < 𝔱x` with
  `d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ d_{W₁}(ν_{z;s}, ν_{x;s}) + ε` for `s ∈ (s₀, 𝔱x)`.
* `thm1560KernelTransportLiminf_of_pastLimit`: the frozen child. For `ε > 0` take `s₀` from the
  child and a compact window `[c, d] ⊆ (s₀, 𝔱x)`. Both point convergences give exceptional sets
  of vanishing volume on `[c, d]`; at an index `k` where the row transport is within `ε` of the
  `liminf` and all eventual clauses hold, some `s ∈ [c, d]` avoids both exceptional sets. There
  the row kernels of `aₖ`, `bₖ` are `ε`-close in the ambient to those of `z`, `x`; the triangle
  inequality through the isometric embeddings (`wassersteinOnePrimal_le_add_map_costs`) and the
  `1`-Lipschitz kernels (`wassersteinOnePrimal_kernel_le_dirac`, `s ≤ 𝔱bₖ`) give
  `d_{W₁}(ν_{z;s}, ν_{x;s}) ≤ liminf + 3ε`. No subsequence is needed: one index suffices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (past limit of the two-point kernel transport at a regular point).** For a limit-row
slab limit, `z, x ∈ ℛ` with `𝔱x < 𝔱z` and `ε > 0`, there is `s₀ < 𝔱x` such that
`d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ d_{W₁}(ν_{z;s}, ν_{x;s}) + ε` for every `s ∈ (s₀, 𝔱x)`.

*Why true.* Monotonicity gives `≥` the other way, so this is left continuity at `𝔱x`. Write
`d_{W₁}(ν_{z;𝔱x}, δ_x) = ∫ d(x, w) dν_{z;𝔱x}(w)` and `ν_{z;s} = ∫ ν_{w;s} dν_{z;𝔱x}(w)`. The
singular set is `ν_{z;𝔱x}`-null and every regular `w` has a worldline `w(s)` backwards from
`𝔱x`; the kernel speed bound (Bamler II, Proposition 9.16(a)) gives
`d_{W₁}(ν_{w;s}, δ_{w(s)}) → 0`, and likewise for `x`. Bamler III's structure on `ℛ` (the
slices are the completions of `(ℛ_t, d_{g_t})`, with the codimension-four bounds on
`{r_Rm < r}`) gives `d_{𝔱x}(w, x) ≤ liminf_{s ↑ 𝔱x} d_s(w(s), x(s))`: a near-minimal curve
at time `s` can be pushed into `{r_Rm ≥ ρ}` at small cost and carried forward along worldlines
with small distortion. Testing `ν_{z;s}` against `d_s(x(s), ·)` and applying Fatou over `w`
gives the claim. -/
def Thm1560LimitKernelPastLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z x : R.flow.regularPart)
        (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
        ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, s₀ < ((x : R.flow.SpaceTime).time : ℝ) ∧
        ∀ (s : R.times) (hsx : s ≤ (x : R.flow.SpaceTime).time), s₀ < (s : ℝ) →
          (s : ℝ) < ((x : R.flow.SpaceTime).time : ℝ) →
          wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
            wassersteinOnePrimal
              (R.flow.kernelProbability s _ (hsx.trans hxz) (z : R.flow.SpaceTime).point)
              (R.flow.kernelProbability s _ hsx (x : R.flow.SpaceTime).point) + ε

/-- **`Thm1560KernelTransportLiminfStatement` over the past limit at a regular point.** See the
module docstring. -/
theorem thm1560KernelTransportLiminf_of_pastLimit
    (hP : Thm1560LimitKernelPastLimitStatement.{u} E) :
    Thm1560KernelTransportLiminfStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z x hxz hxlt a b hab ha hb
  set T : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with hT
  set f : ℕ → ℝ≥0∞ := fun k => wassersteinOnePrimal
    ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
    (Measure.dirac (b k).point).toProbabilityMeasure with hf
  have key : ∀ e : ℝ≥0∞, 0 < e → liminf f atTop ≠ ⊤ →
      wassersteinOnePrimal
          (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
          (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
        liminf f atTop + ((e + e) + (e + e)) := by
    intro e he hL
    obtain ⟨s₀, hs₀, hP'⟩ := hP Y Z hlim φ R C hZ z x hxz hxlt e he
    set c : ℝ := (2 * s₀ + T) / 3 with hc
    set d : ℝ := (s₀ + 2 * T) / 3 with hd
    have hcd : c < d := by rw [hc, hd]; linarith
    have hs₀c : s₀ < c := by rw [hc]; linarith
    have hdT : d < T := by rw [hd]; linarith
    have hRt : R.times = Iic 0 := hZ.2.1
    have hT0 : T ≤ 0 := by
      have h : T ∈ R.times := (x : R.flow.SpaceTime).time.2
      rw [hRt] at h
      exact h
    have hmR : ∀ t : ℝ, t ≤ 0 → t ∈ R.times := fun t ht => by rw [hRt]; exact ht
    have hwz : Icc c d ⊆ R.times ∩ Iio ((z : R.flow.SpaceTime).time : ℝ) :=
      fun t ht => ⟨hmR t (by linarith [ht.2]), mem_Iio.2 (by linarith [ht.2])⟩
    have hwx : Icc c d ⊆ R.times ∩ Iio T :=
      fun t ht => ⟨hmR t (by linarith [ht.2]), mem_Iio.2 (by linarith [ht.2])⟩
    obtain ⟨-, -, Ea, -, hevA, hvolA, hWA⟩ :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 ha).2 c d hwz
    obtain ⟨-, -, Eb, -, hevB, hvolB, hWB⟩ :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hb).2 c d hwx
    have hfreq : ∃ᶠ k in atTop, f k < liminf f atTop + e :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL he.ne')
    have hvol : ∀ᶠ k in atTop, volume (Ea k) + volume (Eb k) < ENNReal.ofReal (d - c) := by
      have h := hvolA.add hvolB
      rw [add_zero] at h
      exact h.eventually_lt_const (ENNReal.ofReal_pos.2 (by linarith))
    obtain ⟨k, hfk, ⟨-, hA2, -⟩, ⟨-, hB2, hB3⟩, hAk, hBk, hvk⟩ :=
      (hfreq.and_eventually (hevA.and (hevB.and ((hWA e he).and ((hWB e he).and hvol))))).exists
    obtain ⟨s, hsI, hsA, hsB⟩ : ∃ s ∈ Icc c d, s ∉ Ea k ∧ s ∉ Eb k := by
      by_contra! hno
      have hsub : Icc c d ⊆ Ea k ∪ Eb k := fun t ht =>
        (em (t ∈ Ea k)).elim Or.inl fun h => Or.inr (hno t ht h)
      have h := (measure_mono (μ := volume) hsub).trans (measure_union_le (Ea k) (Eb k))
      rw [Real.volume_Icc] at h
      exact lt_irrefl _ (h.trans_lt hvk)
    have hsT : s < T := hsI.2.trans_lt hdT
    have hs0 : s ≤ 0 := by linarith [hsI.2]
    have hmB : s ∈ ((R.times ∩ Iio T) ∩ (Iic (0 : ℝ) ∩ Icc c d)) \ Eb k :=
      ⟨⟨⟨hmR s hs0, hsT⟩, hs0, hsI⟩, hsB⟩
    have hmA : s ∈ ((R.times ∩ Iio ((z : R.flow.SpaceTime).time : ℝ)) ∩
        (Iic (0 : ℝ) ∩ Icc c d)) \ Ea k :=
      ⟨⟨⟨hmR s hs0, hsT.trans hxlt⟩, hs0, hsI⟩, hsA⟩
    have hrowB := (Set.ext_iff.1 hB2 s).2 hmB
    have hrowA := (Set.ext_iff.1 hA2 s).2 hmA
    have hcB := hB3 hmB
    have eA := hAk s hrowA.1.1 hmA.1.1 hcB hsA
    have eB := hBk s hrowB.1.1 hmB.1.1 hcB hsB
    have hs0R : s ∈ R.times := hmR s hs0
    have hsx : (⟨s, hs0R⟩ : R.times) ≤ (x : R.flow.SpaceTime).time := hsT.le
    have hsb : (⟨s, hrowB.1.1.1⟩ : (Z (φ k)).slabPair.times) ≤ (b k).time := hrowB.1.1.2.le
    have hi := (C.restrictTime (inter_subset_left : Iic (0 : ℝ) ∩ Icc c d ⊆ Iic (0 : ℝ))
      ).isometry_embedding none ⟨s, hcB.2⟩
    have hj := (C.restrictTime (inter_subset_left : Iic (0 : ℝ) ∩ Icc c d ⊆ Iic (0 : ℝ))
      ).isometry_embedding (some k) ⟨s, hcB.1⟩
    have hlip := wassersteinOnePrimal_kernel_le_dirac (Z (φ k)).slabPair.flow
      ⟨s, hrowB.1.1.1⟩ (b k).time (a k).time hsb (hab k) (a k).point (b k).point
    have tri := wassersteinOnePrimal_le_add_map_costs
      (R.flow.kernelProbability ⟨s, hs0R⟩ _ (hsx.trans hxz) (z : R.flow.SpaceTime).point)
      (R.flow.kernelProbability ⟨s, hs0R⟩ _ hsx (x : R.flow.SpaceTime).point)
      ((Z (φ k)).slabPair.flow.kernelProbability ⟨s, hrowB.1.1.1⟩ _ (hsb.trans (hab k))
        (a k).point)
      ((Z (φ k)).slabPair.flow.kernelProbability ⟨s, hrowB.1.1.1⟩ _ hsb (b k).point) hi hj
    have eA' := (wassersteinOnePrimal_comm _ _).trans_le eA
    have eB' := (wassersteinOnePrimal_comm _ _).trans_le eB
    have hPs := hP' ⟨s, hs0R⟩ hsx (hs₀c.trans_le hsI.1) hsT
    calc _ ≤ _ := hPs
      _ ≤ (f k + (e + e)) + e := by
          gcongr
          exact tri.trans (add_le_add hlip (add_le_add eA' eB'))
      _ ≤ (liminf f atTop + e + (e + e)) + e :=
          add_le_add (add_le_add hfk.le le_rfl) le_rfl
      _ = liminf f atTop + ((e + e) + (e + e)) := by ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have he : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 / 2 :=
    ENNReal.half_pos (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')).ne'
  have h := key _ he hL.ne
  rwa [ENNReal.add_halves, ENNReal.add_halves] at h

end RicciFlow.Bamler.Structure
