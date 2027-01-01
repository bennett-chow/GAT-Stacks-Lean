/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitCutoffProof
import RicciFlow.Bamler.Structure.Thm1569PotentialTimeDerivProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof

/-! # Theorem 15.69, child (FL) of `hcut`: entry of the slab radius along flow lines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`, TeX l.4741),
Theorem 15.69, proof paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724).

`Thm1569SlabRadiusFlowLineEntryStatement'` (`Thm1569LimitCutoffProof.lean`) asks that the slab
radius `r̃` drops below every `r > 0` near the initial time `t* = inf J` of every flow line of
`∂_𝔱 - ∇f` on `J` that cannot be continued past `t*`. This file proves it
(`thm1569SlabRadiusFlowLineEntry'_of_backward`) over one analytic child, (FL-ab)
`Thm1569SlabRadiusBackwardExistenceStatement'`: flow lines of `∂_𝔱 - ∇f` exist backward for a
uniform time `δ` from every regular point `z` with `r̃(z) ≥ r`, `𝔱(z)` in a compact window of
negative times and `f(z) ≤ F₀`.

## Glue (FL-c, proved here)

1. `f ≡ F₀ := f(γ σ₁)` along `γ` (CT-F, `thm1569FlowLinePotentialConst'`, proved).
2. If `r̃(γ t) ≥ r` at some `t ∈ J` with `t < t* + min δ (σ₁ - t*)`, (FL-ab) gives a flow line
   `η` through `γ t` on `(t - δ, t + ε) ∋ t*`.
3. `η = γ` on `J ∩ (t - δ, t + ε)` (uniqueness, `thm1569_flowLine_eqOn`, proved), so `γ` on `J`
   and `η` off `J` is a flow line on `J ∪ (t - δ, t + ε)`, which contains `t*`: a continuation,
   contradicting maximality.

No `Thm1569Statement`, box 2.18 hypothesis, `NashTransferCore`, Lemma 15.27, or `(g)`-type
constant is used; the `(g)` content (`r̃ ≤ r_Rm` on the unscathed `P°`) enters only through the
child (FL-ab), stated here as a new Prop.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child (FL-ab) -/

variable (E) in
/-- **Child (FL-ab): uniform backward existence of flow lines of `∂_𝔱 - ∇f` where `r̃ ≥ r`**
(Bamler III, TeX l.5722–5724, with Lemma 15.16(a),(g), `Lem_tdrrm`, TeX l.4743, l.4750). In the
setting of `Thm1569SlabRadiusFlowLineEntryStatement'`, for every `r > 0`, every window
`a ≤ 𝔱 ≤ b < 0` and every level `F₀` there is `δ > 0` such that through every regular point `z`
with `a ≤ 𝔱(z) ≤ b`, `r̃(z) ≥ r` and `f(z) ≤ F₀` passes a flow line of `∂_𝔱 - ∇f` defined on
`(𝔱(z) - δ, 𝔱(z) + ε) ⊆ (-∞, 0)` for some `ε > 0`.

*Why true.* (FL-a) `r̃ ≤ r_Rm` on the limit: `r̃(z)` is the limit of the row curvature radii
(`Lem_tdrrm`(a)) and the rows converge smoothly on the unscathed `P°(z; r̃(z), -r̃(z)²) ⊆ ℛ*`
(`Lem_tdrrm`(g)), so `|Rm| ≤ (r/2)⁻²` on `P° := P°(z; r/2, -(r/2)²)`, which is unscathed.
Hence `|R| ≤ C r⁻²` and the metrics `g_s`, `s ∈ [𝔱(z) - r²/4, 𝔱(z)]`, are uniformly equivalent
on `P°`. The trace of (15.70) and its second line give `τ(R + |∇f|²) = f - W`, and `f` is
constant along flow lines (CT-F), so `|∇f|² ≤ (F₀ - W)/τ + C r⁻²` along the backward flow line
from `z`, with `τ ≥ -b > 0`. (FL-b) A time-dependent ODE with this speed bound in the uniformly
equivalent metrics of the unscathed `P°` (covered by regular charts) has its backward solution
from `z` defined and inside `P°` for a time `δ = δ(r, F₀, W, b) > 0`; local existence
(`thm1569LocalFlowLine'`) supplies `ε`. The bound on `f(z)` is needed: `|∇f|` is unbounded on
the Gaussian shrinker, where `f = |x|²/(4τ)`.
Estimated 250–450 lines; split into (FL-a) the curvature bound of `r̃` on the limit (new Prop
under the J582 ruling) and (FL-b) the uniform ODE existence time in regular charts. -/
def Thm1569SlabRadiusBackwardExistenceStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 → ∃ δ : ℝ, 0 < δ ∧
            ∀ z ∈ R.flow.regularPart, a ≤ (z.time : ℝ) → (z.time : ℝ) ≤ b →
              ENNReal.ofReal r ≤ Rad z → thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ → R.flow.SpaceTime, η z.time = z ∧
                Ioo ((z.time : ℝ) - δ) (z.time + ε) ⊆ Iio 0 ∧
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) η
                  (Ioo ((z.time : ℝ) - δ) (z.time + ε))

/-! ## Glue (FL-c) -/

/-- **Continuation from a flow line through an interior point** (FL-c, the gluing step): if `η`
is a flow line on an open interval `K` with `η t = γ t` for some `t ∈ J ∩ K` (`J ⊆ (-∞, 0)`),
then `γ` on `J` followed by `η` off `J` is a flow line on `J ∪ K`. -/
theorem thm1569_flowLine_union_of_eq {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    {J K : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) (hJs : J ⊆ Iio 0) (hKo : IsOpen K)
    (hKc : K.OrdConnected) {γ η : ℝ → R.flow.SpaceTime}
    (hfl : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J)
    (hη : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) η K) {t : ℝ} (htJ : t ∈ J)
    (htK : t ∈ K) (heq : γ t = η t) :
    ∃ γ' : ℝ → R.flow.SpaceTime, (J ∪ K).OrdConnected ∧ EqOn γ' γ J ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' (J ∪ K) := by
  classical
  have hJK : EqOn γ η (J ∩ K) :=
    thm1569_flowLine_eqOn hT hx₀ (hJo.inter hKo) (inter_subset_left.trans hJs)
      (hfl.mono inter_subset_left) (hη.mono inter_subset_right)
      (hJc.inter hKc).isPreconnected subset_rfl ⟨htJ, htK⟩ heq
  let γ' : ℝ → R.flow.SpaceTime := fun σ => if σ ∈ J then γ σ else η σ
  have hγ'K : EqOn γ' η K := by
    intro τ hτ
    by_cases h : τ ∈ J
    · exact (ite_eq_left h).trans (hJK ⟨h, hτ⟩)
    · exact ite_eq_right h
  refine ⟨γ', isPreconnected_iff_ordConnected.1
    ((isPreconnected_iff_ordConnected.2 hJc).union' ⟨t, htJ, htK⟩
      (isPreconnected_iff_ordConnected.2 hKc)), fun σ hσ => ite_eq_left hσ, ?_⟩
  intro σ hσ
  rcases hσ with hσJ | hσK
  · refine thm1569IsFlowLine_congr hfl (fun σ' hσ' => ?_) σ hσJ
    filter_upwards [hJo.mem_nhds hσ'] with τ hτ using ite_eq_left hτ
  · refine thm1569IsFlowLine_congr hη (fun σ' hσ' => ?_) σ hσK
    filter_upwards [hKo.mem_nhds hσ'] with τ hτ using hγ'K hτ

/-- **(FL) over (FL-ab)**: the slab radius `r̃` enters along every maximal flow line of
`∂_𝔱 - ∇f`. See the module docstring for the three steps. -/
theorem thm1569SlabRadiusFlowLineEntry'_of_backward {n Δ : ℕ}
    (hB : Thm1569SlabRadiusBackwardExistenceStatement'.{u} E n Δ) :
    Thm1569SlabRadiusFlowLineEntryStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr γ J hfl hJo hJc hJn hJs hJb hmax
  have hT : R.times = Iic 0 := hZ.2.1
  set f := thm1569Potential R.flow n x₀
  obtain ⟨σ₁, hσ₁⟩ := hJn
  set ts := sInf J
  have hle : ∀ x ∈ J, ts ≤ x := fun x hx => csInf_le hJb hx
  have hσ₁0 : σ₁ < 0 := hJs hσ₁
  -- CT-F: `f` is constant along `γ` on `J`
  have hconst : ∀ t ∈ J, t ≤ σ₁ → f (γ t) = f (γ σ₁) := fun t ht htσ =>
    thm1569FlowLinePotentialConst' hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK J
      γ hJo hJs hfl t σ₁ htσ (hJc.out ht hσ₁)
  obtain ⟨δ, hδ, hex⟩ := hB hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn
    hcompat ψ Rad hRad r hr ts σ₁ (f (γ σ₁)) hσ₁0
  have hts₁ : ts < σ₁ := by
    refine lt_of_le_of_ne (hle σ₁ hσ₁) fun e => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo σ₁ hσ₁
    have hmem : σ₁ - ε / 2 ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [hle _ hmem]
  refine ⟨min δ (σ₁ - ts), lt_min hδ (by linarith), fun t ht hlt => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have htδ : t < ts + δ := hlt.trans_le (by linarith [min_le_left δ (σ₁ - ts)])
  have htσ : t ≤ σ₁ := by linarith [min_le_right δ (σ₁ - ts)]
  obtain ⟨hγt, hγreg, -⟩ := hfl t ht
  obtain ⟨ε, hε, η, hη0, hηs, hη⟩ := hex (γ t) hγreg (by rw [hγt]; exact hle t ht)
    (by rw [hγt]; exact htσ) hge (le_of_eq (hconst t ht htσ))
  rw [hγt] at hη0 hηs hη
  have htK : t ∈ Ioo (t - δ) (t + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨γ', hc', hEq, hfl'⟩ := thm1569_flowLine_union_of_eq hT hx₀ hJo hJc hJs isOpen_Ioo
    ordConnected_Ioo hfl hη ht htK hη0.symm
  refine hmax ⟨J ∪ Ioo (t - δ) (t + ε), γ', hJo.union isOpen_Ioo, hc', subset_union_left,
    Or.inr ⟨by linarith, by linarith [hle t ht]⟩, union_subset hJs hηs, hEq, hfl'⟩

/-- **`hcut` at `Δ = 4` over (FL-ab)**: `Thm1569LimitCutoffStatement' E n 4`. -/
theorem thm1569LimitCutoff'_four_of_backward {n : ℕ}
    (hB : Thm1569SlabRadiusBackwardExistenceStatement'.{u} E n 4) :
    Thm1569LimitCutoffStatement'.{u} E n 4 :=
  thm1569LimitCutoff'_four_of_flowLineEntry (thm1569SlabRadiusFlowLineEntry'_of_backward hB)

end RicciFlow.Bamler.Structure
