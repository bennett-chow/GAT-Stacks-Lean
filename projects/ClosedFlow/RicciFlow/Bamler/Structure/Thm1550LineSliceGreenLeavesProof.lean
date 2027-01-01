/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenIdentityChildren
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity
import RicciFlow.Bamler.Structure.Thm1569LocalFlowLineProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceDiffUnderLeavesProof

/-! # Theorem 15.50 (v): the slice Green leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. Leaf 9 of the Thm 15.50 (v) frontier, `Thm1550SlicePairingContinuousStatement`
(`Thm1550LineSliceGreenIdentityChildren.lean`), is proved here over one chart-local child:

* `Thm1550LinePairingChartEqStatement` (chart independence): at a point `c(p, s)` of a regular
  chart slice, `thm1550LinePairing` equals the pairing read in `c` itself.

The closer `thm1550SlicePairingContinuous_of_chartEq` reads the pairing near `z = c(p, s)` in one
fixed chart `c`; there it is `q ↦ ⟨∇(Φ ∘ c_s), ∇(Y ∘ c_s)⟩_{g'_s}(q)`, which is continuous
(`contMDiffOn_inner_gradient_prod_of_isOpen`), and `c` is an open embedding. Child (9a) is
proved (`thm1550LinePairingChartEq`), so leaf 9 is `thm1550SlicePairingContinuous`, and
Theorem 15.50 (v) rests on leaf 8 (`Thm1550SliceGreenZeroStatement`) and (b-i-2-P) alone
(`thm1550Completeness_of_greenZero_pointBound`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (9a): the chart-read pairing is chart independent.** For `a < s < 0`, `Φ, Y` smooth
on every chart slice at time `s`, and a regular chart `c` with `s ∈ openTimes c`, the pairing
`thm1550LinePairing F a Φ Y s` at `c(p, s)` equals `⟨∇(Φ ∘ c_s), ∇(Y ∘ c_s)⟩_{g'_s}(p)`.

TeX: proof of Theorem 15.50 (v), lines 5398–5430 (`⟨∇η_r, ∇y∞_l⟩` is the intrinsic pairing on
`ℛ_u`).

*Why true.* The defining condition of `thm1550LinePairing` holds (witness `c`, `p`: every point of
`c(·, s)` is regular because `c.times ∈ 𝓝[I] s`, and `a < s < 0`), so the pairing is read in the
chosen chart `c'` at `p'` with `c'(p', s) = c(p, s)`. Compatibility of `c` and `c'` at
`((p, s), (p', s))` gives an open `U ∋ p`, a local diffeomorphism `χ` on `U` with `χ p = p'`,
`χ^* g'_{c',s} = g'_{c,s}` (as `s ∈ J`, `J ∈ 𝓝[I] s`, `s ∈ I`) and `c(y, s) = c'(χ y, s)` on `U`.
So `Φ ∘ c_s = (Φ ∘ c'_s) ∘ χ` near `p`, and `mfderiv_gradientFun_eq_of_isometry`
(`Thm1569LocalFlowLineProof.lean`) gives `dχ_p ∇(Φ ∘ c_s)(p) = ∇(Φ ∘ c'_s)(p')`, likewise for `Y`;
the isometry identity at `p` finishes.

*Size.* 80–150 lines (unfolding `toRegularPartChart.Compatible` to the chart data is the only
bookkeeping). -/
def Thm1550LinePairingChartEqStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (a s : ℝ), a < s → s < 0 → ∀ Φ Y : F.SpaceTime → ℝ,
      (∀ (c : F.RegularChart) (hc : s ∈ c.openTimes),
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩)))) →
      ∀ (c : F.RegularChart) (hc : s ∈ c.openTimes) (p : c.Carrier),
        thm1550LinePairing F a Φ Y s (c.toSpaceTime (p, ⟨s, hc.1⟩)) =
          (c.metric s).inner p
            (gradientFun (c.metric s) (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) p)
            (gradientFun (c.metric s) (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩))) p)

/-- The chart pairing of two smooth functions is continuous. -/
theorem thm1550_continuous_inner_gradientFun {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) {f h : M → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ h) :
    Continuous fun q => g.inner q (gradientFun g f q) (gradientFun g h q) := by
  have hP := contMDiffOn_inner_gradient_prod_of_isOpen (IP := 𝓘(ℝ, ℝ)) (P := ℝ) g
    (f := fun _ => f) (h := fun _ => h) isOpen_univ
    (hf.comp contMDiff_snd).contMDiffOn (hh.comp contMDiff_snd).contMDiffOn
  have hc := (contMDiffOn_univ.1 hP).continuous
  exact hc.comp (continuous_const.prodMk continuous_id :
    Continuous fun q : M => ((0 : ℝ), q))

/-- **Leaf 9, `Thm1550SlicePairingContinuousStatement`, over the chart-independence child (9a).**
Near `z = c(p, s)` the pairing is `G ∘ (c⁻¹)₁` with `G` the chart pairing in `c`. -/
theorem thm1550SlicePairingContinuous_of_chartEq
    (h : Thm1550LinePairingChartEqStatement.{u}) :
    Thm1550SlicePairingContinuousStatement.{u} := by
  classical
  intro I F hI hIl hcompat a s has hs0 Φ Y hsm z hz
  have hzS := hz
  obtain ⟨⟨c, hcn, ⟨p, σ⟩, hpσ⟩, hzt⟩ := hz
  have hσ : (σ : ℝ) = s := by
    rw [← hzt, ← hpσ, RegularChart.toSpaceTime_time]
  have hc : (s : ℝ) ∈ c.openTimes := ⟨hσ ▸ σ.2, hzt ▸ hcn⟩
  let G : c.Carrier → ℝ := fun q => (c.metric s).inner q
    (gradientFun (c.metric s) (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) q)
    (gradientFun (c.metric s) (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩))) q)
  have hG : Continuous G := by
    have := c.t2Space
    exact thm1550_continuous_inner_gradientFun (c.metric s) (hsm c hc).1 (hsm c hc).2
  let g : F.SpaceTime → ℝ := fun z' =>
    if hz' : z' ∈ range c.toSpaceTime then G hz'.choose.1 else 0
  have hgc : g ∘ c.toSpaceTime = G ∘ Prod.fst := by
    funext w
    have hw : c.toSpaceTime w ∈ range c.toSpaceTime := ⟨w, rfl⟩
    simp only [Function.comp_apply, g, dite_eq_left hw]
    rw [c.isOpenEmbedding_toSpaceTime.injective hw.choose_spec]
  have hgz : ContinuousAt g z := by
    rw [← hpσ, ← c.isOpenEmbedding_toSpaceTime.continuousAt_iff, hgc]
    exact (hG.comp continuous_fst).continuousAt
  have hev : (fun z' => thm1550LinePairing F a Φ Y s z') =ᶠ[𝓝[{z | z ∈ F.regularPart ∧
      (z.time : ℝ) = s}] z] g := by
    have hO : range c.toSpaceTime ∈ 𝓝 z :=
      c.isOpen_range_toSpaceTime.mem_nhds ⟨(p, σ), hpσ⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO]
      with z' hz'S hz'O
    obtain ⟨⟨q, τ⟩, rfl⟩ := hz'O
    have hτ : (τ : ℝ) = s := by rw [← hz'S.2, RegularChart.toSpaceTime_time]
    have hτ' : τ = ⟨s, hc.1⟩ := Subtype.ext hτ
    subst hτ'
    rw [h F hI hIl hcompat a s has hs0 Φ Y (fun c' hc' => hsm c' hc') c hc q]
    change G q = g (c.toSpaceTime (q, ⟨s, hc.1⟩))
    rw [← Function.comp_apply (f := g), hgc]
    rfl
  exact hgz.continuousWithinAt.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin hzS)

/-- **Child (9a), proved: chart independence of `thm1550LinePairing`.** The chosen chart `c'` and
`c` are compatible at `c(p, s) = c'(p', s)`; the transition `χ` is a local isometry of the
`s`-slices, under which gradients are natural (`mfderiv_gradientFun_eq_of_isometry`). -/
theorem thm1550LinePairingChartEq : Thm1550LinePairingChartEqStatement.{u} := by
  classical
  intro I F _hI _hIl hcompat a s has hs0 Φ Y hsm c hc p
  have hex : ∃ (c' : F.RegularChart) (hc' : s ∈ c'.openTimes) (_p : c'.Carrier),
      (∀ q, c'.toSpaceTime (q, ⟨s, hc'.1⟩) ∈ thm1550Reg F a) ∧
        c'.toSpaceTime (_p, ⟨s, hc'.1⟩) = c.toSpaceTime (p, ⟨s, hc.1⟩) :=
    ⟨c, hc, p, fun q => ⟨c.toSpacetimeChart_mem_regularPart (q, ⟨s, hc⟩), has, hs0⟩, rfl⟩
  unfold thm1550LinePairing
  rw [dite_eq_left hex]
  obtain ⟨-, hpp⟩ := hex.choose_spec.choose_spec.choose_spec
  set c' := hex.choose with hc'def
  set hc' := hex.choose_spec.choose with hhc'
  set p' := hex.choose_spec.choose_spec.choose with hp'
  obtain ⟨χ, U, J, hU, hpU, hχp, hJ, -, -, hdiff, hiso, hagree⟩ :=
    hcompat c c' (p, ⟨s, hc⟩) (p', ⟨s, hc'⟩) (Subtype.ext hpp.symm)
  have hsJ : s ∈ J := mem_of_mem_nhdsWithin (c.times_subset hc.1) hJ
  let χ' : c.Carrier → c'.Carrier := χ
  have hχp' : χ' p = p' := hχp
  have hχ : IsLocalDiffeomorphAt (𝓡 c.dim) (𝓡 c'.dim) ∞ χ' p := hdiff ⟨p, hpU⟩
  have hiso' : ∀ v w : TangentSpace (𝓡 c.dim) p,
      (c'.metric s).inner (χ' p) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ' p v)
        (mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ' p w) = (c.metric s).inner p v w :=
    hiso s hsJ p hpU
  have hUp : ∀ᶠ y in 𝓝 p, y ∈ U := hU.mem_nhds hpU
  have hff : ∀ f : F.SpaceTime → ℝ, (fun q => f (c.toSpaceTime (q, ⟨s, hc.1⟩))) =ᶠ[𝓝 p]
      (fun q => f (c'.toSpaceTime (q, ⟨s, hc'.1⟩))) ∘ χ' := by
    intro f
    filter_upwards [hUp] with y hy
    have h1 := congrArg Subtype.val (hagree y hy s hc hc' hsJ)
    exact congrArg f h1
  have hΦ := mfderiv_gradientFun_eq_of_isometry (c.metric s) (c'.metric s) hχ hiso'
    ((hsm c' hc').1.mdifferentiableAt (by simp)) (hff Φ)
  have hY := mfderiv_gradientFun_eq_of_isometry (c.metric s) (c'.metric s) hχ hiso'
    ((hsm c' hc').2.mdifferentiableAt (by simp)) (hff Y)
  rw [← hiso', hΦ, hY, hχp']

/-- **Leaf 9, `Thm1550SlicePairingContinuousStatement`, proved.** -/
theorem thm1550SlicePairingContinuous : Thm1550SlicePairingContinuousStatement.{u} :=
  thm1550SlicePairingContinuous_of_chartEq thm1550LinePairingChartEq

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over leaf 8 and (b-i-2-P)**: leaf 9 is
`thm1550SlicePairingContinuous`. -/
theorem thm1550Completeness_of_greenZero_pointBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hkp : Thm1550LineKernelDerivPointBoundStatement.{u})
    (hgz : Thm1550SliceGreenZeroStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenLeaves_pointBound hkp hgz thm1550SlicePairingContinuous

end RicciFlow.Bamler.Structure
