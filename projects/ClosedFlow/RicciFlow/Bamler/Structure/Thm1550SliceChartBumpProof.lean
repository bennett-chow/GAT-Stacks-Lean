/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550SliceGreenPartitionSplit
import RicciFlow.Bamler.Structure.Thm1550SliceGreenChartProof
import RicciFlow.Bamler.Structure.ParamGradNormSqContinuousProof
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Theorem 15.50 (v), child (P-a-1): a chart bump at a regular point of a slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (partition of unity on `ℛ_u`). This file proves child (P-a-1)
`Thm1550SliceChartBumpStatement` (`Thm1550SliceGreenPartitionSplit.lean`).

Proof. `z = c(p, s)` for a regular chart `c` with `s ∈ openTimes c`. Take a smooth bump `b` on
`M'` at `p` (`SmoothBumpFunction`), `V` an open neighbourhood of `p` with `b = 1` on `V`,
`U = c(V × I')` and `β = b ∘ c⁻¹` extended by `0` (`thm1550ChartExt`). In another chart `c'` at a
point `q`:

* if `c'_s(q) ∈ D := c_s(tsupp b)`, then `c'(q, s) = c(p₀, s)`, and the transition `χ` of
  `Compatible c' c` gives `β ∘ c'_s = b ∘ χ` near `q`, smooth since `χ` is a local diffeomorphism;
* otherwise `β ∘ c'_s = 0` on the open `c'_s⁻¹(Dᶜ)` (`D` is compact in the metric slice, so
  closed).

Corollaries: (8b-2), leaf 8 and Theorem 15.50 (v) unconditionally, and `CurvatureDecayGenLeaves`
with `greenZero` (and the fields filled by J311) supplied.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A function on a chart manifold, read on the chart image and extended by `0`. -/
def thm1550ChartExt (c : F.RegularChart) (b : c.Carrier → ℝ) : F.SpaceTime → ℝ :=
  fun w => by
    classical
    exact if h : w ∈ range c.toSpaceTime then b h.choose.1 else 0

theorem thm1550ChartExt_apply (c : F.RegularChart) (b : c.Carrier → ℝ)
    (p : c.Carrier × c.times) : thm1550ChartExt c b (c.toSpaceTime p) = b p.1 := by
  have hw : c.toSpaceTime p ∈ range c.toSpaceTime := ⟨p, rfl⟩
  simp only [thm1550ChartExt, dite_eq_left hw]
  rw [c.injective_toSpaceTime hw.choose_spec]

/-- Off the image of the topological support in the slice, the extension vanishes. -/
theorem thm1550ChartExt_eq_zero (c : F.RegularChart) (b : c.Carrier → ℝ) {s : I}
    (hs : (s : ℝ) ∈ c.times) (y : F.Slice s)
    (hy : y ∉ c.slice ⟨s, hs⟩ '' tsupport b) :
    thm1550ChartExt c b ⟨s, y⟩ = 0 := by
  by_cases hw : (⟨s, y⟩ : F.SpaceTime) ∈ range c.toSpaceTime
  · obtain ⟨⟨p₁, τ⟩, hp₁⟩ := hw
    obtain ⟨hτ, hsl⟩ := c.eq_slice_of_toSpaceTime_eq (t := ⟨s, hs⟩) hp₁
    rw [← hp₁, thm1550ChartExt_apply]
    refine image_eq_zero_of_notMem_tsupport fun hp => hy ⟨p₁, hp, ?_⟩
    subst hτ
    exact hsl
  · simp only [thm1550ChartExt, dite_eq_right hw]

/-- **Child (P-a-1), proved: a chart bump at a regular point of a slice.** -/
theorem thm1550SliceChartBump : Thm1550SliceChartBumpStatement.{u} := by
  classical
  intro I F hcompat s z hzR hzs
  obtain ⟨c, hcI, ⟨p, σ⟩, hpσ⟩ := hzR
  have hσ : (σ : ℝ) = s := by
    have h := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hpσ
    simpa [hzs] using h
  have hc : (s : ℝ) ∈ c.openTimes := ⟨by rw [← hσ]; exact σ.2, by rw [← hzs]; exact hcI⟩
  have hz : c.toSpaceTime (p, ⟨s, hc.1⟩) = z := by
    rw [← hpσ, show σ = ⟨s, hc.1⟩ from Subtype.ext hσ]
  have := c.t2Space
  let b : SmoothBumpFunction (𝓡 c.dim) p := Classical.arbitrary _
  obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 b.eventuallyEq_one
  set β : F.SpaceTime → ℝ := thm1550ChartExt c b with hβ
  set D : Set (F.Slice s) := c.slice ⟨s, hc.1⟩ '' tsupport b with hD
  have hDc : IsClosed D :=
    (b.hasCompactSupport.image (c.continuous_slice_of_lipschitz _)).isClosed
  have hβc : (fun q => β (c.toSpaceTime (q, ⟨s, hc.1⟩))) = b :=
    funext fun q => thm1550ChartExt_apply c b (q, ⟨s, hc.1⟩)
  refine ⟨c, hc, β, c.toSpaceTime '' (V ×ˢ univ),
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hVo.prod isOpen_univ),
    ⟨(p, ⟨s, hc.1⟩), ⟨hpV, trivial⟩, hz⟩, ?_, ?_, ?_, ?_⟩
  · intro c' hc' q
    by_cases hqD : c'.slice ⟨s, hc'.1⟩ q ∈ D
    · obtain ⟨p₀, -, hp₀⟩ := hqD
      have he : c.toSpaceTime (p₀, ⟨s, hc.1⟩) = c'.toSpaceTime (q, ⟨s, hc'.1⟩) :=
        congrArg (fun y : F.Slice s => (⟨s, y⟩ : F.SpaceTime)) hp₀
      obtain ⟨χ, U', J, hU', hqU', -, hJ, -, -, hdiff, -, hagree⟩ :=
        hcompat c' c (q, ⟨s, hc'⟩) (p₀, ⟨s, hc⟩) (Subtype.ext he.symm)
      have hsJ : (s : ℝ) ∈ J := mem_of_mem_nhdsWithin s.2 hJ
      have hev : (fun y => β (c'.toSpaceTime (y, ⟨s, hc'.1⟩))) =ᶠ[𝓝 q] (⇑b ∘ χ) := by
        filter_upwards [hU'.mem_nhds hqU'] with y hy
        have h1 : c'.toSpaceTime (y, ⟨s, hc'.1⟩) = c.toSpaceTime (χ y, ⟨s, hc.1⟩) :=
          congrArg Subtype.val (hagree y hy s hc' hc hsJ)
        rw [h1, hβ, thm1550ChartExt_apply]
        rfl
      let χ' : c'.Carrier → c.Carrier := χ
      have hχ : IsLocalDiffeomorphAt (𝓡 c'.dim) (𝓡 c.dim) ∞ χ' q := hdiff ⟨q, hqU'⟩
      exact (b.contMDiffAt.comp q hχ.contMDiffAt).congr_of_eventuallyEq hev
    · have hev : (fun y => β (c'.toSpaceTime (y, ⟨s, hc'.1⟩))) =ᶠ[𝓝 q]
          (fun _ => (0 : ℝ)) := by
        have hO : IsOpen ((c'.slice ⟨s, hc'.1⟩) ⁻¹' Dᶜ) :=
          hDc.isOpen_compl.preimage (c'.continuous_slice_of_lipschitz _)
        filter_upwards [hO.mem_nhds hqD] with y hy
        exact thm1550ChartExt_eq_zero c b hc.1 _ hy
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  · rw [hβc]
    exact b.hasCompactSupport
  · intro y hy
    refine thm1550ChartExt_eq_zero c b hc.1 y fun ⟨p₁, _, hp₁⟩ => hy ⟨p₁, ?_⟩
    exact congrArg (fun y : F.Slice s => (⟨s, y⟩ : F.SpaceTime)) hp₁
  · rintro y ⟨⟨q, τ⟩, ⟨hqV, -⟩, hq⟩
    rw [← hq, hβ, thm1550ChartExt_apply]
    exact hVsub hqV

/-- **(8b-2) `Thm1550SliceGreenPartitionStatement`, proved.** -/
theorem thm1550SliceGreenPartition : Thm1550SliceGreenPartitionStatement.{u} :=
  thm1550SliceGreenPartition_of_bump thm1550SliceChartBump

/-- **Leaf 8 `Thm1550SliceGreenZeroStatement`, proved.** -/
theorem thm1550SliceGreenZero : Thm1550SliceGreenZeroStatement.{u} :=
  thm1550SliceGreenZero_of_partition thm1550SliceGreenPartition

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`), proved.** -/
theorem thm1550Completeness {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n Δ k : ℕ} : Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenZero thm1550SliceGreenZero

/-- **`CurvatureDecayGenLeaves` with `greenZero`, `window`, `volDensity`, `kernelDeriv` and
`pairing` filled.** -/
theorem curvatureDecayGenLeaves_of_rest {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (baseChange : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (compact : LimitRowThm1550SubseqCompactnessStatement.{u} E (n - 2))
    (hessDimOne : UnitGradientHessianDimOneStatement.{u})
    (timeInv : Thm1550TimeInvariantStatement.{u} E (n - 2))
    (linkLip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (linkPort : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n)
    (fiberClosed : CentredLimitWindowFiberClosedStatementGen.{u} E n)
    (levelSurvival : CentredLimitWindowLevelSurvivalStatementGen.{u} E n)
    (fiberCompact : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CurvatureDecayGenLeaves.{u} E n :=
  curvatureDecayGenLeaves_of_remaining baseChange compact hessDimOne timeInv
    thm1550SliceGreenZero linkLip linkPort fiberClosed levelSurvival fiberCompact

end RicciFlow.Bamler.Structure
