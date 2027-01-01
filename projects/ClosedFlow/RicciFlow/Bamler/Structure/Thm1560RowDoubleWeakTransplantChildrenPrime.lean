/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowDoubleWeakTransplantChildren

/-! # Theorem 15.60, the row transplant over a cheaper child (a′)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5475–5507 (the transplants `u''ⁱ_h` of the test measures, `eq_uhpp_uh_K`).

The closer `thm1560RowDoubleWeakTransplant_of_children` (`Thm1560RowDoubleWeakTransplantChildren`)
reads child (a) `RiemannianTransplantDensityStatement` through the patterns
`⟨e', he', hsupp, -, -⟩` and `⟨f', hf', hsupp, hsm, -⟩`: the Jacobian clause
`e (ψ q) · riemannianTransplantJacobian gN gP ψ q = w q` is discarded, and so is the smoothness of
the `w`-side transplant (it is kept in (a′) since the `v`-side uses it). Here:

* `RiemannianTransplantDensityStatement'` (a′): child (a) without the Jacobian clause;
* `thm1560RowDoubleWeakTransplant_of_children'`, `thm1560RowDoubleWeakTransplant_of_ab'`: the
  closers of `Thm1560RowDoubleWeakTransplantStatement`, taking (a′) in place of (a).

(a) implies (a′) (`riemannianTransplantDensity'_of_full`), so nothing is lost.

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Child (a′), generic: transplant densities along an injective local diffeomorphism.**
Source: proof of Theorem 15.60, TeX lines 5476–5479 (the pushforward of the test measures).
Child (a) `RiemannianTransplantDensityStatement` without its Jacobian clause.

Let `(N, g_N)`, `(P, g_P)` be Riemannian manifolds without boundary, `U ⊆ N` open and
`ψ : N → P` smooth and injective on `U` with bijective differential at every point of `U`. For a
continuous compactly supported `w` with `supp w ⊆ U` there is a transplant `e` of `w dvol_{g_N}`
along `ψ` against `dvol_{g_P}` (`IsMeasureTransplant`), supported in `ψ(supp w)`, smooth when
`w` is.

*Route (≈ 200 lines).* (1) By the inverse function theorem `ψ` is a local diffeomorphism at the
points of `U` (bijective differential), so on the open subtype `U` it is an injective local
diffeomorphism `f`, an open embedding. (2) Let `ρ = riemannianVolumeDensity (g_N|_U) (f^* g_P)`
(`pullbackMetricOfInjectiveLocalDiffeomorph`), smooth and positive. Put
`e = (w / ρ) ∘ f⁻¹` on `ψ(U)` and `0` elsewhere. Near `ψ(q)`, `q ∈ U`, `e` is `(w / ρ)` composed
with a smooth local inverse; off the compact `ψ(supp w)` it vanishes on an open set; so `e` is
continuous (smooth if `w` is) and `supp e ⊆ ψ(supp w)`. (3) The identity, exactly as in
`thm1550SCV_changeOfVariables`: `map f vol(f^* g_P) = vol_{g_P}|_{range f}`
(`riemannianVolumeMeasure_map_of_injective_local_isometry`), `vol(f^* g_P) = ρ vol(g_N|_U)`
(`riemannianVolumeMeasure_eq_withDensity`), `vol(g_N|_U) = vol(g_N)|_U`
(`riemannianVolumeMeasure_map_restrictOpen`); then
`∫ e G dg_P = ∫_U (w / ρ) (G ∘ ψ) ρ dg_N = ∫ w (G ∘ ψ) dg_N`. Integrability: both integrands
are continuous with compact support (`w (G ∘ ψ)` vanishes off `supp w ⊆ U`, where `ψ` is
continuous; `e G` vanishes off the compact `ψ(supp w)`).

*Refute pass.* Vacuity: none (`U = ∅` forces `w = 0`, `e = 0`). Dimensions: bijectivity forces
`dim N = dim P` at points of `U`. Junk: `ψ` only smooth on `U`, handled as above. Static flat
row (`ψ` an isometry onto its image): `ρ = 1`, `e = w ∘ ψ⁻¹`, the identity is invariance of
volume. Verdict: true; generic; weaker than (a). -/
def RiemannianTransplantDensityStatement'.{uF, uE', uN, uP} : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (E' : Type uE') [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (P : Type uP) [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]
    [T2Space P] [SigmaCompactSpace P]
    (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N) (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P)
    (ψ : N → P) (U : Set N), IsOpen U → ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ U → InjOn ψ U →
    (∀ q ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ q)) →
    ∀ w : N → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ U →
    ∃ e : P → ℝ, IsMeasureTransplant (riemannianVolumeMeasure 𝓘(ℝ, F) N gN)
        (riemannianVolumeMeasure 𝓘(ℝ, E') P gP) ψ w e ∧
      tsupport e ⊆ ψ '' tsupport w ∧
      (ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ w → ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ e)

/-- (a) implies (a′). -/
theorem riemannianTransplantDensity'_of_full.{uF, uE', uN, uP}
    (ha : RiemannianTransplantDensityStatement.{uF, uE', uN, uP}) :
    RiemannianTransplantDensityStatement'.{uF, uE', uN, uP} := by
  intro F _ _ _ E' _ _ _ N _ _ _ _ _ P _ _ _ _ _ gN gP ψ U hU hs hi hd w hw hwc hwU
  obtain ⟨e, he, hsupp, hsm, -⟩ := ha F E' N P gN gP ψ U hU hs hi hd w hw hwc hwU
  exact ⟨e, he, hsupp, hsm⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1560RowDoubleWeakTransplantStatement` over children (a′), (b), (c).** The proof of
`thm1560RowDoubleWeakTransplant_of_children`, which never reads the Jacobian clause of (a). -/
theorem thm1560RowDoubleWeakTransplant_of_children'
    (ha : RiemannianTransplantDensityStatement'.{0, uE, u, u})
    (hb : Thm1560RowTransplantConvergenceStatement.{u} E)
    (hc : EvolvingHeatKernelPairStabilityStatement.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  obtain ⟨O, hO, hpO, -, δ, hδ, hδ1, htimes, ⟨cK, hcK, hfloor⟩, hmaps, hconv⟩ :=
    hb Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
      h01 p₁ hx₁ v hv hvc hvU
  refine ⟨O, hO, hpO, δ, hδ, hδ1, ?_⟩
  intro w hws hwc hwO
  have hτ : 0 < s₁ - s₀ := by linarith
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  -- the kernel window, from `tolerance → 0`
  have htol : Tendsto (fun k => (Z (φ (κ k))).tolerance) atTop (𝓝 0) :=
    hlim.comp (hZ.1.comp hκ).tendsto_atTop
  have hstart : ∀ᶠ k in atTop, splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1 ≤
      (Z (φ (κ k))).T + (s₀ - δ) := by
    have hpos : (0 : ℝ) < 1 / (|δ - s₀| + 1) := by positivity
    filter_upwards [htol.eventually (gt_mem_nhds hpos)] with k hk
    have ht0 : 0 < (Z (φ (κ k))).tolerance := (Z (φ (κ k))).tolerance_mem.1
    have h1 : (Z (φ (κ k))).tolerance * (|δ - s₀| + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hk
    have h2 : |δ - s₀| + 1 < 1 / (Z (φ (κ k))).tolerance := by
      rw [lt_div_iff₀ ht0, mul_comm]
      exact h1
    rw [one_div] at h2
    have h3 := le_abs_self (δ - s₀)
    unfold splittingStart
    simp only [one_pow, mul_one]
    linarith
  -- the transplant families, chosen by child (a)
  let Pe : ∀ k, ℝ → ((Z (φ (κ k))).M → ℝ) → Prop := fun k σ e' =>
    IsMeasureTransplant (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁))
      (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀)))
      (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) w e' ∧
    tsupport e' ⊆
      thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) '' tsupport w
  let Pf : ∀ k, ℝ → ((Z (φ (κ k))).M → ℝ) → Prop := fun k σ f' =>
    IsMeasureTransplant (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
      (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
      (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) v f' ∧
    tsupport f' ⊆ thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ '' tsupport v ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f'
  let e : ∀ k, ℝ → (Z (φ (κ k))).M → ℝ := fun k σ => Classical.epsilon (Pe k σ)
  let f : ∀ k, ℝ → (Z (φ (κ k))).M → ℝ := fun k σ => Classical.epsilon (Pf k σ)
  have hfam : ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), Pe k σ (e k σ) ∧ Pf k σ (f k σ) := by
    filter_upwards [hmaps] with k hk σ hσ
    obtain ⟨⟨U₁, hU₁, hOU, hs₁, hi₁, hd₁⟩, ⟨U₀, hU₀, hvU₀, hs₀', hi₀, hd₀⟩⟩ := hk σ hσ
    constructor
    · refine Classical.epsilon_spec (p := Pe k σ) ?_
      obtain ⟨e', he', hsupp, -⟩ := ha (EuclideanSpace ℝ (Fin c₁.dim)) E c₁.Carrier
        (Z (φ (κ k))).M (c₁.metric s₁)
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀))) _ U₁ hU₁ hs₁ hi₁ hd₁
        w hws.continuous hwc ((hwO.trans subset_closure).trans hOU)
      exact ⟨e', he', hsupp⟩
    · refine Classical.epsilon_spec (p := Pf k σ) ?_
      obtain ⟨f', hf', hsupp, hsm⟩ := ha (EuclideanSpace ℝ (Fin c₀.dim)) E c₀.Carrier
        (Z (φ (κ k))).M (c₀.metric s₀)
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) _ U₀ hU₀ hs₀' hi₀ hd₀
        v hv.continuous hvc hvU₀
      exact ⟨f', hf', hsupp, hsm hv⟩
  obtain ⟨B, G₁, hB0, hG₁, hbd, hgrad, hcv⟩ := hconv w hws hwc hwO e f
    (hfam.mono fun k hk σ hσ => ⟨(hk σ hσ).1.1, (hk σ hσ).1.2, (hk σ hσ).2.1,
      (hk σ hσ).2.2.1, (hk σ hσ).2.2.2⟩)
  have hΛ : 0 ≤ B / cK := div_nonneg hB0 hcK.le
  refine ⟨B / cK, G₁, B, hΛ, hG₁, hB0, fun k => e k s₀, fun k => f k s₀, ?_, ?_⟩
  · filter_upwards [hfam, hbd, hgrad, hfloor, hstart] with k hk hbk hgk hfk hstk
    obtain ⟨⟨he, hesupp⟩, ⟨-, -, hfs⟩⟩ := hk s₀ hs₀
    refine ⟨he.1, hfs, hstk, ?_, hgk, fun z => (hbk s₀ hs₀ z).2⟩
    intro σ hσ x
    have hKpos : 0 ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T x
        ((Z (φ (κ k))).T + σ + (s₁ - s₀)) :=
      ((Z (φ (κ k))).heatKernel.positive _ _ (by linarith [hσ.1]) (by linarith [hσ.2])
        le_rfl _ _).le
    by_cases hx : x ∈ tsupport (e k s₀)
    · obtain ⟨q, hq, rfl⟩ := hesupp hx
      have hc := hfk σ hσ q (subset_closure (hwO hq))
      have hs : s₀ + (s₁ - s₀) = s₁ := by ring
      rw [hs]
      calc |e k s₀ (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ s₁ q)|
          ≤ B := (hbk s₀ hs₀ _).1
        _ = B / cK * cK := (div_mul_cancel₀ B hcK.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hΛ
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg hΛ hKpos
  · intro h hh
    have hhI : h ∈ Icc (s₀ - δ) (s₀ + δ) := Ioo_subset_Icc_self hh
    obtain ⟨hL1b, hL1, hsup⟩ := hcv h hh
    have hmain : Tendsto (fun k =>
        thm1560RowFrozenPair (Z (φ (κ k))) (e k h) (f k h) h (s₁ - s₀) -
          thm1560RowFrozenPair (Z (φ (κ k))) (e k s₀) (f k s₀) h (s₁ - s₀)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set η : ℝ := ε / (2 * B + 1) with hη
      have hB1 : (0 : ℝ) < 2 * B + 1 := by linarith
      have hη0 : 0 < η := div_pos hε hB1
      have h2 : (2 * B + 1) * η = ε := by
        rw [hη]
        exact mul_div_cancel₀ ε hB1.ne'
      filter_upwards [hfam, hstart, hL1b, hL1.eventually (gt_mem_nhds hη0), hsup η hη0, hbd]
        with k hk hstk hb1 hl1 hs1 hbk
      obtain ⟨⟨heh, -⟩, ⟨hfh, -⟩⟩ := hk h hhI
      obtain ⟨⟨he0, -⟩, ⟨hf0, -⟩⟩ := hk s₀ hs₀
      have hcb := hc (Z (φ (κ k))).M (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
        (splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1) (Z (φ (κ k))).T
        ((Z (φ (κ k))).T + h) ((Z (φ (κ k))).T + h + (s₁ - s₀)) (Z (φ (κ k))).heatKernel
        (by linarith [hh.1]) (by linarith) (by linarith [hh.2])
        (e k h) (e k s₀) (f k h) (f k s₀) B η heh.1 he0.1 hfh.1 hf0.1
        (fun y => (hbk h hhI y).2) hs1
      rw [dist_zero_right, Real.norm_eq_abs]
      refine lt_of_le_of_lt hcb ?_
      have i1 : B * ∫ x, |e k h x - e k s₀ x| ∂sliceVolume (Z (φ (κ k))).S.base.metric
          ((Z (φ (κ k))).T + h + (s₁ - s₀)) ≤ B * η :=
        mul_le_mul_of_nonneg_left hl1.le hB0
      have i2 : η * ∫ x, |e k s₀ x| ∂sliceVolume (Z (φ (κ k))).S.base.metric
          ((Z (φ (κ k))).T + h + (s₁ - s₀)) ≤ η * B :=
        mul_le_mul_of_nonneg_left hb1 hη0.le
      have h3 : B * η + B * η + η = ε := by rw [← h2]; ring
      have h4 : η * B = B * η := mul_comm _ _
      linarith
    refine hmain.congr' ?_
    filter_upwards [hfam, hstart] with k hk hstk
    obtain ⟨⟨heh, -⟩, ⟨hfh, -⟩⟩ := hk h hhI
    obtain ⟨⟨he0, -⟩, ⟨hf0, -⟩⟩ := hk s₀ hs₀
    have r1 := thm1560RowChartPair_integral_eq_frozenPair (Z (φ (κ k))) (A.map α k)
      (A.map β k) c₁ c₀ v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) w (htimes h hhI).1
      (htimes h hhI).2 hτ (by linarith [hh.1]) (by linarith [hh.2]) heh hfh
    have r0 := thm1560RowChartPair_integral_eq_frozenPair (Z (φ (κ k))) (A.map α k)
      (A.map β k) c₁ c₀ v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) w (htimes s₀ hs₀).1
      (htimes s₀ hs₀).2 hτ (by linarith) (by linarith) he0 hf0
    simp only [mul_sub]
    rw [integral_sub r1.1 r0.1, r1.2, r0.2]
    ring

/-- **`Thm1560RowDoubleWeakTransplantStatement` over children (a′) and (b)**, child (c) being
proved (`evolvingHeatKernelPairStability`). -/
theorem thm1560RowDoubleWeakTransplant_of_ab'
    (ha : RiemannianTransplantDensityStatement'.{0, uE, u, u})
    (hb : Thm1560RowTransplantConvergenceStatement.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E :=
  thm1560RowDoubleWeakTransplant_of_children' ha hb evolvingHeatKernelPairStability

end RicciFlow.Bamler.Structure
