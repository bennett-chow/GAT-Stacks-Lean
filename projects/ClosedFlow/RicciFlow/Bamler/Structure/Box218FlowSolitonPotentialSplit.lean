/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ScaledLocalIsometrySolitonProof
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure

/-! # Box 2.18, child (P2-1) of (R2): the flow-side soliton potential, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), first identity of (2.19) (l.748–752:
`Ric + ∇²f - g/(2τ) = 0` on `ℛ`, `τ = -t`, `dν = (4πτ)^{-n/2} e^{-f} dg`), proved (l.7651) by
Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581, proof l.5604 ff.).

`Box218FlowSolitonPotentialStatement` (`Box218ShrinkerPotentialSplit.lean:73`, frozen) is closed
here (`box218FlowSolitonPotential_of_children`) for the explicit potential

  `f(z) = -log v(z) - (n/2) log(4π|𝔱(z)|)`,  `v = box218FlowDensity L`,

where `v` is the density of `μ_∞` on the regular part (Bamler II, journal Thm 9.12(d),
`regularPartConjugateDensity`, with `μ_{∞,s} = v dg_s` chart-wise:
`comap_eq_withDensity_regularPartConjugateDensity`). This is the normalisation
`dμ_{∞,s} = (4π|s|)^{-n/2} e^{-f} dg_s` of (2.19). Children:

* (P1-a1) `Box218FlowDensityPosStatement`: `v > 0` on `ℛ` (open). With the proved smoothness of
  `v` on chart slices (`isConjugateHeatOn_regularPartConjugateDensity`) it gives
  (P1-a) `Box218FlowPotentialSmoothStatement` (`box218FlowPotentialSmooth_of_pos`, proved).
* (P1-b) `Box218FlowSolitonAeStatement`: under constant Nash entropy, the identity holds at
  `vol_{g_s}`-a.e. point of every chart slice (open; the analytic heart: Perelman's monotonicity
  `d𝒲/dτ = -2τ ∫ |Ric + ∇²f - g/(2τ)|² dν` in its equality case, passed to the limit).
* (P1-c) `Box218SolitonAeEverywhereStatement` (generic): a.e. identity + smoothness ⇒ the
  identity everywhere (open; continuity of the tensor and full support of `vol_g`).

*Models checked.* Static Gaussian `ℝⁿ`: `v = (4π|t|)^{-n/2} e^{-|x|²/(4|t|)} > 0`,
`f = |x|²/(4|t|)`, `∇²f = g/(2|t|)`, `Ric = 0`: (P1-a1), (P1-b), (P1-c) all hold. `n = 1` the
same with `f'' = 1/(2|t|)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

universe u

/-! ## The density and the potential -/

section Potential

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- **The density `v` of `μ_∞` on the regular part** (Bamler II, journal Thm 9.12(d)):
`μ_{∞,s} = v dg_s` on `ℛ_s` in every regular chart; `0` off `ℛ`. -/
def box218FlowDensity (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (z : L.flow.SpaceTime) : ℝ :=
  regularPartConjugateDensity (F := L.flow) (J := L.limit.times) (subset_refl _) L.ordConnected
    (ConjugateHeatFlow.restrict L.flow L.limit.conjugate (subset_refl _)) z

/-- **The soliton potential** of (2.19): `f = -log v - (n/2) log(4π|𝔱|)`, i.e.
`dμ_{∞,s} = (4π|s|)^{-n/2} e^{-f} dg_s` on `ℛ_s`. -/
def box218FlowPotential (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (z : L.flow.SpaceTime) : ℝ :=
  -Real.log (box218FlowDensity L z) - (n : ℝ) / 2 * Real.log (4 * Real.pi * |(z.time : ℝ)|)

end Potential

/-! ## Children -/

/-- **Child (P1-a1): the density of `μ_∞` is positive on `ℛ`.**
*Source:* Bamler II (arXiv:2008.09298v2), Thm 9.12(d) (`μ_t = v dg_t` on `ℛ_t`, `v` a solution
of the conjugate heat equation), with the full support of `μ_{∞,t}` (Bamler III Subsection 2.3,
l.648, built into `MetricFlowPair`); used in (2.19), l.750.
*Why true:* `v ≥ 0` solves `-∂_t v = Δv - Rv` in every regular chart
(`isConjugateHeatOn_regularPartConjugateDensity`). If `v(φ(p, s)) = 0`, the strong maximum
principle (in `τ = -t`) gives `v ≡ 0` on `φ(U × [s, s + δ))` for a connected neighbourhood `U` of
`p`, so `μ_{∞,s'}` vanishes on the open set `φ(U × {s'}) ⊆ 𝒳_{s'}` (`ℛ_{s'}` is open in `𝒳_{s'}`),
contradicting full support.
*Model:* Gaussian `v = (4π|t|)^{-n/2} e^{-|x|²/(4|t|)} > 0`.
*Size:* 150–250 lines (strong maximum principle for the conjugate heat equation on a chart, if
not available; full-support transfer to the chart slice). -/
def Box218FlowDensityPosStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (z : L.flow.SpaceTime), z ∈ L.flow.regularPart → 0 < box218FlowDensity L z

/-- **Child (P1-a): the potential is smooth on every chart slice.** Proved over (P1-a1)
(`box218FlowPotentialSmooth_of_pos`). -/
def Box218FlowPotentialSmoothStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times,
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (fun p : φ.Carrier => box218FlowPotential L (φ (p, s)).val)

/-- **Child (P1-b): constant Nash entropy gives the soliton identity a.e. on every chart slice.**
If `𝒩_{x_∞}(τ) = W` for all `τ ∈ (0, T_∞)`, then for every chart `φ` of `ℛ` and chart time `s`,
at `vol_{g_s}`-a.e. point `p` of the chart slice,
`Ric_{g_s} + ∇²_{g_s} f(φ(·, s)) = g_s / (2|s|)` (`f = box218FlowPotential L`).
*Source:* Theorem 2.18, (2.19), l.748–752, proof l.7651 via Theorem 15.69, case (b)
(l.5582, constant `𝒩_{x_∞}`), (15.70) first line, proof second paragraph (l.5607 ff.):
`𝒲` along the rows → `W`, `Prop_NN_basic_properties` and `Lem_integral_soliton_id` give
`∫∫ τ |Ric + ∇²fᵢ - g/(2τ)|² dνⁱ dt → 0`; Bamler II Thm 9.31 (smooth convergence on `ℛ`) with
the kernel floor passes it to the limit.
*Why true:* on the limit, `τ ↦ τ𝒩(τ)` has derivative `𝒲(τ)` and
`d𝒲/dτ = -2τ ∫_{ℛ_{-τ}} |Ric + ∇²f - g/(2τ)|² dν_{-τ}` (Perelman, justified on `ℛ` through the
rows); `𝒩 ≡ W` forces `𝒲 ≡ W` and the weighted `L²` norm to vanish for every `τ`, so the tensor
vanishes `ν_{-τ}`-a.e. on `ℛ_{-τ}`, i.e. `vol`-a.e. on every chart slice (`v > 0`).
*Model:* Gaussian: the tensor vanishes identically.
*Size:* large (the limit passage of Theorem 15.69's tensor child; split next along
`Thm1569TensorStatement`'s route: row `L²` defect → 0, smooth convergence on `ℛ`,
lower semicontinuity of the weighted `L²` norm). -/
def Box218FlowSolitonAeStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times,
      ∀ᵐ p ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)),
        ∀ v w : TangentSpace (𝓡 φ.dim) p,
          ricciTensor (φ.metric s) p v w +
              hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
                p v w =
            (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p v w

/-- **Child (P1-c): the equality case, a.e. ⇒ everywhere (generic).** On a smooth Riemannian
manifold `(C, g)`, if `h` is smooth and `Ric_g + ∇²_g h = c g` holds at `vol_g`-a.e. point, it
holds at every point.
*Why true:* `p ↦ Ric_g + ∇²_g h - c g` is a continuous section of `T*C ⊗ T*C` (`g`, `h` smooth),
so the set where it is nonzero is open; it is `vol_g`-null, and `vol_g` charges every nonempty
open set (positive smooth density in charts), so it is empty.
*Model:* `ℝⁿ`, `h = |x|²/4`, `c = 1/2`. `m = 0`: both sides vanish.
*Size:* 80–150 lines (continuity of `ricciTensor` and `hessFun` in a trivialisation of the
tangent bundle; `IsOpenPosMeasure` for `riemannianVolumeMeasure`). -/
def Box218SolitonAeEverywhereStatement : Prop :=
  ∀ {m : ℕ} {C : Type u} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin m)) C]
    [IsManifold (𝓡 m) ∞ C] [T2Space C] [SigmaCompactSpace C]
    (g : SmoothRiemannianMetric (𝓡 m) C) (h : C → ℝ) (c : ℝ),
    ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ h →
    (∀ᵐ p ∂(riemannianVolumeMeasure (𝓡 m) C g), ∀ v w : TangentSpace (𝓡 m) p,
      ricciTensor g p v w + hessFun g h p v w = c * g.inner p v w) →
    ∀ (p : C) (v w : TangentSpace (𝓡 m) p),
      ricciTensor g p v w + hessFun g h p v w = c * g.inner p v w

/-! ## (P1-a) over (P1-a1) -/

/-- The limit times `(-T_∞, 0)` are right-open. -/
theorem box218_limitTimes_rightOpen {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, t < r := by
  intro t ht
  rw [L.times_eq] at ht ⊢
  refine ⟨t / 2, ⟨by linarith [ht.1], ?_⟩, by linarith [ht.1]⟩
  exact (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt ht.2

/-- **(P1-a) over (P1-a1).** On a chart slice, `f = -log v - const` with `v` smooth (Bamler II
Thm 9.12(d): `v` solves the conjugate heat equation chart-wise,
`isConjugateHeatOn_regularPartConjugateDensity`) and positive (P1-a1). -/
theorem box218FlowPotentialSmooth_of_pos (hpos : Box218FlowDensityPosStatement) :
    Box218FlowPotentialSmoothStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ s
  change φ ∈ range RegularChart.toRegularPartChart at hφ
  obtain ⟨ψ, rfl⟩ := hφ
  have hs : (s : ℝ) ∈ ψ.openTimes := s.2
  have hsJ : (s : ℝ) ∈ L.limit.times := ψ.times_subset hs.1
  obtain ⟨r₀, hr₀J, hsr₀⟩ := box218_limitTimes_rightOpen L _ hsJ
  obtain ⟨r, hrJ, hrψ, hsr⟩ := exists_gt_mem_of_mem_nhdsWithin L.ordConnected
    (ψ.openTimes_mem_nhdsWithin _ hs) (subset_refl _) hsJ hr₀J hsr₀
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := L.flow) (J := L.limit.times)
    (subset_refl _) L.ordConnected
    (ConjugateHeatFlow.restrict L.flow L.limit.conjugate (subset_refl _)) ψ s s hsJ hs hsJ hs
    ⟨r, hrJ, hrψ, hsr⟩ le_rfl
  have hD : ContMDiff (𝓡 ψ.dim) 𝓘(ℝ, ℝ) ∞
      (fun p : ψ.Carrier => box218FlowDensity L (ψ.toSpaceTime (p, ⟨(s : ℝ), hs.1⟩))) := by
    have h := hheat.sliceSmooth s ⟨le_rfl, le_rfl⟩
    simp only [dite_eq_left hs.1] at h
    exact h
  change ContMDiff (𝓡 ψ.dim) 𝓘(ℝ, ℝ) ∞ (fun p : ψ.Carrier =>
    -Real.log (box218FlowDensity L (ψ.toSpaceTime (p, ⟨(s : ℝ), hs.1⟩))) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * |(s : ℝ)|))
  intro p
  have hp : 0 < box218FlowDensity L (ψ.toSpaceTime (p, ⟨(s : ℝ), hs.1⟩)) :=
    hpos L _ (ψ.toRegularPartChart (p, s)).2
  have hlog : ContMDiffAt (𝓡 ψ.dim) 𝓘(ℝ, ℝ) ∞
      (fun q : ψ.Carrier => Real.log (box218FlowDensity L (ψ.toSpaceTime (q, ⟨(s : ℝ), hs.1⟩))))
      p :=
    ((Real.contDiffAt_log.2 hp.ne').contMDiffAt).comp p (hD p)
  exact hlog.neg.sub contMDiffAt_const

/-! ## The glue -/

/-- **(P2-1) `Box218FlowSolitonPotentialStatement`** over (P1-a) smoothness, (P1-b) the a.e.
identity and (P1-c) the equality case, with `f = box218FlowPotential L`. -/
theorem box218FlowSolitonPotential_of_children (hsm : Box218FlowPotentialSmoothStatement)
    (hae : Box218FlowSolitonAeStatement) (heq : Box218SolitonAeEverywhereStatement.{0}) :
    Box218FlowSolitonPotentialStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW
  refine ⟨box218FlowPotential L, fun φ hφ s => ⟨hsm L φ hφ s, ?_⟩⟩
  exact heq (φ.metric s) _ _ (hsm L φ hφ s) (hae L W hW φ hφ s)

/-- **(P2-1)** over its open leaves (P1-a1) positivity, (P1-b) a.e. identity, (P1-c) equality
case; (P1-a) is proved from (P1-a1). -/
theorem box218FlowSolitonPotential_of_openChildren (hpos : Box218FlowDensityPosStatement)
    (hae : Box218FlowSolitonAeStatement) (heq : Box218SolitonAeEverywhereStatement.{0}) :
    Box218FlowSolitonPotentialStatement :=
  box218FlowSolitonPotential_of_children (box218FlowPotentialSmooth_of_pos hpos) hae heq

/-- **(R2) `Box218ShrinkerPotentialStatement`** over the three open leaves of (P2-1), with
(P2-2) proved (J436, `box218ShrinkerPotential_of_flowSoliton`). -/
theorem box218ShrinkerPotential_of_flowLeaves (hpos : Box218FlowDensityPosStatement)
    (hae : Box218FlowSolitonAeStatement) (heq : Box218SolitonAeEverywhereStatement.{0}) :
    Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_flowSoliton (box218FlowSolitonPotential_of_openChildren hpos hae heq)

end RicciFlow.Bamler.Structure
