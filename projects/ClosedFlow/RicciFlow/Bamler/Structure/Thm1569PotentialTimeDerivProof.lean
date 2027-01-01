/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowLinePotentialConstProof
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof

/-! # `∂_𝔱 f = |∇f|²` in regular charts (Theorem 15.69, (15.70)) and CT-F

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (15.70) (TeX l.5585), used at
l.5722–5724. This file proves the child `Thm1569PotentialTimeDerivStatement`
(`Thm1569FlowLinePotentialConstProof.lean`) and with it CT-F
`Thm1569FlowLinePotentialConstStatement'`.

* `thm1569SolitonTraceIdentity`: the trace of the first line of (15.70) in a regular chart of
  dimension `n`, `R + Δf = n/(2τ)`, `τ = 𝔱(x₀) - s`.
* `thm1569PotentialTimeDeriv`: with `K = (4πτ)^{-n/2} e^{-f}` read in the chart and the conjugate
  heat equation `∂_s K = -(ΔK - R K)` (`hasDerivAt_chartValue_kernel_right_eq`),
  `∂_s f = (ΔK - R K)/K + n/(2τ) = |∇f|² - Δf - R + n/(2τ) = |∇f|²`.
* `thm1569FlowLinePotentialConst'`: CT-F, by `thm1569FlowLinePotentialConst'_of_timeDeriv`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The trace of (15.70)**: in a regular chart `c` of dimension `n`, at a relatively open chart
time `s < 𝔱(x₀)` where the potential slice `f(·, s)` is smooth, `R + Δf = n/(2τ)`,
`τ = 𝔱(x₀) - s`. -/
theorem thm1569SolitonTraceIdentity {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ}
    {x₀ : F.SpaceTime} (hsol : Thm1569SolitonEq F n x₀) (c : F.RegularChart) (hcn : c.dim = n)
    {s : ℝ} (hs : s ∈ c.openTimes) (hsx : s < x₀.time)
    (hf : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩))))
    (p : c.Carrier) :
    metricScalarAt (c.metric s) p +
        laplacian (LeviCivita (c.metric s)) (c.metric s)
          (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩))) p =
      (n : ℝ) / (2 * ((x₀.time : ℝ) - s)) := by
  have hτ : (x₀.time : ℝ) - s ≠ 0 := (sub_pos.2 hsx).ne'
  have h := sub_eq_zero.1 (hsol c s hs hsx p)
  have htr := congrArg (metricTracePair0SAt (c.metric s)) h
  rw [metricTracePair0SAt_add, metricTracePair0SAt_smul, metricTracePair0SAt_metric,
    finrank_euclideanSpace_fin] at htr
  have hn : (c.dim : ℝ) = n := by exact_mod_cast hcn
  rw [hn] at htr
  rw [lap_eq_hess_on (c.metric s) isOpen_univ hf.contMDiffOn (mem_univ p)]
  change metricTracePair0SAt (c.metric s) (metricRicciAt (c.metric s) p) + _ = _
  rw [htr]
  field_simp

/-- **`∂_𝔱 f = |∇f|²` in a regular chart** (Bamler III, (15.70), TeX l.5585). -/
theorem thm1569PotentialTimeDeriv (n : ℕ) : Thm1569PotentialTimeDerivStatement.{u} n := by
  intro R hT x₀ hx0 hsol c hcn s hs hs0 p
  have hO : s ∈ c.openTimes := thm1569_mem_openTimes hs
  have hsx : s < x₀.time := by rw [hx0]; exact hs0
  have hτ : 0 < (x₀.time : ℝ) - s := sub_pos.2 hsx
  have hfsm := thm1569_potential_slice_contMDiff hT n x₀ c hs hsx
  obtain ⟨-, hKd⟩ := hasDerivAt_chartValue_kernel_right_eq (thm1569_ordConnected_times hT)
    (thm1569_exists_lt_times hT) x₀ c hs hsx
  have hfK : ∀ σ (h : σ ∈ c.times) q, c.chartValue (thm1569Potential R.flow n x₀) σ q =
      -Real.log (c.chartValue (R.flow.regularPartHeatKernel x₀) σ q) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - σ)) := by
    intro σ h q
    rw [c.chartValue_of_mem _ h, c.chartValue_of_mem _ h]
    rfl
  have hKpos : ∀ q, 0 < c.chartValue (R.flow.regularPartHeatKernel x₀) s q := by
    intro q
    rw [c.chartValue_of_mem _ (interior_subset hs)]
    exact R.regularPartHeatKernel_pos (thm1569_ordConnected_times hT)
      (thm1569_exists_lt_times hT) (c.isRegularPoint _ hO.2) hsx
  set f : c.Carrier → ℝ := fun q =>
    thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩)) with hf_def
  set L : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - s)) with hL
  have hKexp :
      c.chartValue (R.flow.regularPartHeatKernel x₀) s = fun q => Real.exp (-(f q) - L) := by
    funext q
    have h1 : f q = -Real.log (c.chartValue (R.flow.regularPartHeatKernel x₀) s q) - L := by
      have := hfK s (interior_subset hs) q
      rw [c.chartValue_of_mem _ (interior_subset hs)] at this
      exact this
    rw [h1, show -(-Real.log (c.chartValue (R.flow.regularPartHeatKernel x₀) s q) - L) - L =
      Real.log (c.chartValue (R.flow.regularPartHeatKernel x₀) s q) by ring,
      Real.exp_log (hKpos q)]
  have hlap : sliceLaplacian c.metric s (c.chartValue (R.flow.regularPartHeatKernel x₀) s) p =
      c.chartValue (R.flow.regularPartHeatKernel x₀) s p *
        ((c.metric s).inner p (gradientFun (c.metric s) f p) (gradientFun (c.metric s) f p) -
          laplacian (LeviCivita (c.metric s)) (c.metric s) f p) := by
    let phi : ℝ → ℝ := fun z => Real.exp (-z - L)
    have hphi : Differentiable ℝ phi := by fun_prop
    have hd1 : deriv phi = fun z => -Real.exp (-z - L) := by
      funext z
      exact ((((hasDerivAt_neg z).sub_const L).exp).congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv phi) = fun z => Real.exp (-z - L) := by
      rw [hd1]
      funext z
      exact ((((hasDerivAt_neg z).sub_const L).exp).neg.congr_deriv (by ring)).deriv
    have hphi' : DifferentiableAt ℝ (deriv phi) (f p) := by
      rw [hd1]
      fun_prop
    have hgradF := (gradFun_contMDiff_total_section (c.metric s) hfsm p).mdifferentiableAt
      (by simp)
    have hcomp := laplacian_comp (LeviCivita (c.metric s)) (c.metric s) (φ := phi) (f := f)
      (x := p) hphi hphi' (fun y => (hfsm y).mdifferentiableAt (by simp)) hgradF
    rw [hd2, hd1] at hcomp
    unfold sliceLaplacian
    rw [hKexp]
    change laplacian (LeviCivita (c.metric s)) (c.metric s) (fun y => phi (f y)) p =
      phi (f p) * _
    rw [hcomp]
    ring
  have htr : metricScalarAt (c.metric s) p + laplacian (LeviCivita (c.metric s)) (c.metric s) f p =
      (n : ℝ) / (2 * ((x₀.time : ℝ) - s)) := thm1569SolitonTraceIdentity hsol c hcn hO hsx hfsm p
  have hpi : 0 < 4 * Real.pi * ((x₀.time : ℝ) - s) := by positivity
  have hlin : HasDerivAt (fun σ : ℝ => 4 * Real.pi * ((x₀.time : ℝ) - σ))
      (4 * Real.pi * (0 - 1)) s :=
    ((hasDerivAt_const s (x₀.time : ℝ)).sub (hasDerivAt_id' s)).const_mul (4 * Real.pi)
  have hD := ((hKd p).log (hKpos p).ne').neg.sub ((hlin.log hpi.ne').const_mul ((n : ℝ) / 2))
  have hev : (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ p) =ᶠ[𝓝 s]
      fun σ => -Real.log (c.chartValue (R.flow.regularPartHeatKernel x₀) σ p) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - σ)) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hs] with σ hσ
    exact hfK σ hσ p
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  have key : laplacian (LeviCivita (c.metric s)) (c.metric s) f p =
      (n : ℝ) / (2 * ((x₀.time : ℝ) - s)) - metricScalarAt (c.metric s) p := by
    linarith
  have hK0 := (hKpos p).ne'
  have hτ0 := hτ.ne'
  have hpi0 := Real.pi_pos.ne'
  rw [hlap, key]
  field_simp
  ring

/-- **CT-F** (`Thm1569FlowLinePotentialConstStatement'`): the potential is constant along flow
lines of `∂_𝔱 - ∇f`. -/
theorem thm1569FlowLinePotentialConst' {n Δ : ℕ} :
    Thm1569FlowLinePotentialConstStatement'.{u} E n Δ :=
  thm1569FlowLinePotentialConst'_of_timeDeriv (thm1569PotentialTimeDeriv n)

end RicciFlow.Bamler.Structure
