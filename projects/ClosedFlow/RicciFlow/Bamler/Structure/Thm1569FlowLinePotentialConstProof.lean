/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CutoffSectionVolumeSplit
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit
import RicciFlow.Bamler.Structure.Thm1569LocalFlowLineProof

/-! # CT-F: the potential is constant along flow lines of `∂_𝔱 - ∇f` (Theorem 15.69)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (15.70) (TeX l.5585), used at
l.5722–5724. This file closes CT-F `Thm1569FlowLinePotentialConstStatement'`
(`Thm1569CutoffSectionVolumeSplit.lean`) over one PDE child:

* `Thm1569PotentialTimeDerivStatement` (open): `∂_𝔱 f = |∇f|²` in every regular chart of
  dimension `n` at interior negative chart times, from `□* K = 0` and the trace of (15.70).

Proved here: the chain rule for `t ↦ F(t, β t)` on a manifold (`hasDerivAt_timeSpace_comp`),
the chart lift of a flow line (`(f ∘ β)' = ∂_𝔱 f + df(-∇f) = |∇f|² - |∇f|² = 0`, chart dimension
`n` by `thm1569_regularChart_dim_eq`), and constancy on `[s₁, s₂]`
(`constant_of_has_deriv_right_zero`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **`∂_𝔱 f = |∇f|²` in a regular chart** (Bamler III, (15.70), TeX l.5585; Bamler II
Theorem 9.12). For a pair over `(-∞, 0]`, `x₀` at time `0` with the first line of (15.70), a
regular chart `c` of dimension `n`, an interior chart time `s < 0` and `p ∈ c`, the chart value
`σ ↦ f(c(p, σ))` of `f = -log K(x₀; ·) - (n/2) log(4π τ)` has derivative `|∇_{g_s} f(·, s)|²(p)`
at `s`.

*Why true.* `v = K(x₀; ·)` read in `c` is a classical conjugate heat solution
(`isConjugateHeatOn_kernelDensity`): `∂_s v = -Δv - (1/2) tr(∂_s g) v = -Δv + R v` (the chart
metrics are a Ricci flow, `c.isRicciFlowOn`). With `v = (4πτ)^{-n/2} e^{-f}`, `τ = -s`:
`∂_s f = n/(2τ) + |∇f|² - Δf - R`. The trace of (15.70) in dimension `c.dim = n` is
`R + Δf = n/(2τ)`, hence `∂_s f = |∇f|²`. Sanity check: the Gaussian shrinker `f = |x|²/(4τ)` on
static `ℝⁿ` has `∂_s f = |x|²/(4τ²) = |∇f|²`. Est. 150–200 lines. Tools: the PDE field
`IsConjugateHeatOn.equation` of `c.isConjugateHeatOn_kernelDensity` with
`IsRicciFlowOn.traceTimeDerivMetric_eq` (`tr(∂_s g) = -2R`); the trace of (15.70) as in
`scalar_add_laplacian_eq` (`gradientRicciSoliton_trace`, `laplacian_levi_eq`); `Δ(e^{-f})` as in
`sliceLaplacian_shrinkerDensity` (`ShrinkingSolitonPotential.lean`, the reverse computation for
a compact shrinker); the formula `thm1569_potential_toSpaceTime`. -/
def Thm1569PotentialTimeDerivStatement (n : ℕ) : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
  ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → Thm1569SolitonEq R.flow n x₀ →
  ∀ (c : R.flow.RegularChart), c.dim = n →
  ∀ (s : ℝ) (hs : s ∈ interior c.times), s < 0 → ∀ p : c.Carrier,
    HasDerivAt (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ p)
      ((c.metric s).inner p
        (gradientFun (c.metric s)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p)
        (gradientFun (c.metric s)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p))
      s

/-! ## The chain rule along a curve in a time-space product -/

/-- **Chain rule for `t ↦ F(t, β t)`**: if `(t, q) ↦ F(t, q)` is differentiable at `(σ, β σ)`,
`β'(σ) = v` and `∂_t F(σ, β σ) = a`, then `d/dt F(t, β t) = a + dF_σ(v)` at `σ`
(`dF_σ = mvfderiv`). -/
theorem hasDerivAt_timeSpace_comp {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {F : ℝ → M → ℝ} {β : ℝ → M} {σ a : ℝ} {v : TangentSpace (𝓡 d) (β σ)}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) (fun z : ℝ × M => F z.1 z.2)
      (σ, β σ))
    (hβ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β σ ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (ha : HasDerivAt (fun t => F t (β σ)) a σ) :
    HasDerivAt (fun t => F t (β t)) (a + mvfderiv (𝓡 d) (F σ) (β σ) v) σ := by
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 d)) (fun t => (t, β t)) σ
      ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) σ).prodMk hβ
  have hcomp := hF.hasMFDerivAt.comp σ hc
  have hG : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => F t (β σ)) σ = (1 : ℝ →L[ℝ] ℝ).smulRight a :=
    (hasMFDerivAt_iff_hasFDerivAt.2 ha.hasFDerivAt).mfderiv
  have h2 : HasFDerivAt (fun t => F t (β t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (a + mvfderiv (𝓡 d) (F σ) (β σ) v)) σ := by
    refine (hasMFDerivAt_iff_hasFDerivAt.1 hcomp).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    have hG1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => F t (β σ)) σ (show ℝ from 1) : ℝ) = a := by
      rw [hG]
      exact one_smul ℝ a
    have hsplit := mfderiv_prod_eq_add_apply (v := ((1 : ℝ), (1 : ℝ) • v)) hF
    refine hsplit.trans ?_
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => F t (β σ)) σ (show ℝ from 1) : ℝ) +
        mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (F σ) (β σ) ((1 : ℝ) • v) =
      (1 : ℝ) • (a + mvfderiv (𝓡 d) (F σ) (β σ) v)
    rw [hG1, one_smul, one_smul]
    rfl
  exact hasDerivAt_iff_hasFDerivAt.2 h2

/-! ## The glue -/

/-- **CT-F over `∂_𝔱 f = |∇f|²`.** At each `σ ∈ J'` lift the flow line to a regular chart `c`
through `β σ` (of dimension `n`, `thm1569_regularChart_dim_eq`); the chart value of `f` is jointly
smooth near `(σ, β σ)` (`thm1569_chartValue_potential_contMDiffOn`), so by the chain rule
`(f ∘ β)'(σ) = ∂_𝔱 f + df(-∇f) = |∇f|² - |∇f|² = 0`; then `f ∘ β` is constant on `[s₁, s₂]`. -/
theorem thm1569FlowLinePotentialConst'_of_timeDeriv {n Δ : ℕ}
    (hdt : Thm1569PotentialTimeDerivStatement.{u} n) :
    Thm1569FlowLinePotentialConstStatement'.{u} E n Δ := by
  intro _ hn _ _ Y Z hlim φ R C hZ hW x₀ hx₀ W _ hsol _ _ J' β _ hJneg hfl s₁ s₂ hs hsub
  have hT : R.times = Iic 0 := hZ.2.1
  have hx0 : (x₀.time : ℝ) = 0 := hx₀
  have hd : ∀ σ ∈ J', HasDerivAt (fun s => thm1569Potential R.flow n x₀ (β s)) 0 σ := by
    intro σ hσ
    have hσ0 : σ < 0 := hJneg hσ
    obtain ⟨ht, hr, hc⟩ := hfl σ hσ
    obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hr
    have hts : (t : ℝ) = σ := by rw [← ht, ← hp]; rfl
    have hcn : c.times ∈ 𝓝 σ := by
      rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← ht]
      exact hcN
    have hint : σ ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
    have ht' : (⟨σ, interior_subset hint⟩ : c.times) = t := Subtype.ext hts.symm
    have hdim : c.dim = n := by
      rw [← hn]
      refine thm1569_regularChart_dim_eq hlim hZ hW c (p, t) ?_ ?_
      · rw [hp]; exact (hfl σ hσ).2.1
      · rw [hp, ht]; exact hσ0
    obtain ⟨b, hb0, hev, hbd⟩ := hc c hint p (by rw [ht']; exact hp)
    subst hb0
    have hO : IsOpen (interior c.times ∩ Iio 0) := isOpen_interior.inter isOpen_Iio
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO σ ⟨hint, hσ0⟩
    have hIcc : ∀ s ∈ Icc (σ - ε / 2) (σ + ε / 2), s ∈ interior c.times ∩ Iio 0 := fun s hs =>
      hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2])
    have hk : ∀ s ∈ Icc (σ - ε / 2) (σ + ε / 2), s ∈ c.kernelTimes x₀.time := fun s hs =>
      thm1569_mem_kernelTimes hT x₀ c (hIcc s hs).1 (by rw [hx0]; exact (hIcc s hs).2)
    have hjs := thm1569_chartValue_potential_contMDiffOn hT n x₀ c
      (hk _ ⟨le_rfl, by linarith⟩) (hk _ ⟨by linarith, le_rfl⟩) (by linarith)
      fun s hs => thm1569_mem_openTimes (hIcc s (Ioo_subset_Icc_self hs)).1
    have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ)
        (fun z : ℝ × c.Carrier => c.chartValue (thm1569Potential R.flow n x₀) z.1 z.2)
        (σ, b σ) :=
      (hjs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)).mdifferentiableAt (by simp)
    have hslice : c.chartValue (thm1569Potential R.flow n x₀) σ = fun q =>
        thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨σ, interior_subset hint⟩)) := by
      funext q
      exact c.chartValue_of_mem _ _ q
    have hchain := hasDerivAt_timeSpace_comp (F := c.chartValue (thm1569Potential R.flow n x₀))
      hF hbd (hdt R hT x₀ hx₀ hsol c hdim σ hint hσ0 (b σ))
    rw [hslice] at hchain
    refine (hchain.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [map_neg, ← inner_gradientFun (c.metric σ)]
      ring
    · filter_upwards [hev, hcn] with s h1 h2
      rw [c.chartValue_of_mem _ h2, h1 h2]
  have hcont : ContinuousOn (fun s => thm1569Potential R.flow n x₀ (β s)) (Icc s₁ s₂) :=
    fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt
  exact (constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) s₂
      ⟨hs, le_rfl⟩).symm

end RicciFlow.Bamler.Structure
