/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPoleKernelPosProof
import RicciFlow.Bamler.Structure.Thm1569PotentialTimeDerivProof
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren

/-! # (G-b) the self-similarity of the limit potential: the split (J647)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` with
`k = n - 2`: `eq_q_infty_idenitities` (l.5753, `Ric ≡ 0`) and the soliton identities of the
limit potential (the second line of (15.70), l.5586, and its trace), `∂_𝔱 y∞_j = 0` (l.5830).

Target: `WeakBckwdsDevSlabPotentialSelfSimilarStatement`
(`WeakBckwdsDevSlabPoleKernelGaussianProof.lean`): there is `W` with `τ(f∞ - W)` of zero
derivative along worldlines at negative times.

**The split.** On a regular chart `c` at an interior chart time `s < 0`, with
`f = -log K(o; ·) - (n/2) log(4πτ)` (`thm1569Potential`, `τ = -s`), the children are the three
pointwise identities of the limit soliton (none uses `hessTensorAt`):

* **(Gb-1)** `WeakBckwdsDevSlabPotentialBracketStatement`: there is `W` with
  `τ(2Δf - |∇f|² + R) + f - n = W` (the second line of (15.70); `W = lim Wᵢ`).
* **(Gb-2)** `WeakBckwdsDevSlabPotentialTraceStatement`: `R + Δf = n/(2τ)` (trace of
  `Ric + ∇²f = g/(2τ)`).
* **(Gb-3)** `WeakBckwdsDevSlabScalarZeroStatement`: `R = 0` (`Ric ≡ 0`, l.5753).

Proved here:

* `potentialTimeDeriv_of_trace`: from (Gb-2) at `(s, p)`, `∂_s f = |∇f|²` in the chart
  (the proof of `thm1569PotentialTimeDeriv` with its trace input made explicit; the conjugate
  heat equation of the kernel is `hasDerivAt_chartValue_kernel_right_eq`).
* `potential_gradSq_eq_of_identities`: (Gb-1)–(Gb-3) give `τ|∇f|² = f - W` (equality; with
  only `R ≥ 0` one gets `≤`).
* `weakBckwdsDevSlabPotentialSelfSimilar_of_children`: the worldline through `z` is, near a
  negative survival time, a static chart line of a regular chart
  (`survivalPoint_eq_chart_of_mem_times`); there
  `f∞ = f` (`K > 0`, `weakBckwdsDevSlabPoleKernelPos`) and
  `d/dσ [-σ(f - W)] = -(f - W) + τ|∇f|² = 0`. Chart dimension `n`: `limitRow_chart_dim_eq`.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` (in statements), `Lem_tdrrm` (g),
SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport`, `hDevWA`, spine box, `d_s|ℛ = d_g` or time-shift invariance of the
limit is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **(Gb-1) The Perelman bracket of the limit potential is constant on `ℛ_{<0}`** (Bamler III,
second line of (15.70), l.5586, in the setting of `Thm_limit_from_almost_cone`). In the setting
of `WeakBckwdsDevSlabPotentialSelfSimilarStatement`, for `o` at time `0` there is `W` such that
in every `n`-dimensional regular chart `c`, at every interior chart time `s < 0` and every
`p`, with `f = thm1569Potential Rl.flow n o` read at `(·, s)` and `τ = -s`:
`τ(2Δf - |∇f|² + R) + f - n = W`.

*Why true.* The rows are `εᵢ`-selfsimilar: `∫∫ |τ(2Δfᵢ - |∇fᵢ|² + R) + fᵢ - n - Wᵢ| dν dt → 0`
with `Wᵢ = 𝒩_{pᵢ,Tᵢ}(1) ∈ [-Y, 0]`; along a subsequence `Wᵢ → W∞`, and `fᵢ → f∞` locally smoothly
on `ℛ` (Bamler II Theorem 9.31), so the bracket of `f∞` equals `W∞` on `ℛ` (the limit density is
positive there). `W∞` does not depend on the subsequence since `f∞` does not. In the model
`ℝⁿ × ℝ₋`: `W = 0`. Size: 150–250 (row bracket convergence on `ℛ`; overlaps the Thm 15.69
`hsc` route, which is in the `Δ = 4` pointed setting). -/
def WeakBckwdsDevSlabPotentialBracketStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∃ W : ℝ, ∀ (c : Rl.flow.RegularChart), c.dim = n →
    ∀ (s : ℝ) (hs : s ∈ interior c.times), s < 0 → ∀ p : c.Carrier,
      Entropy.perelmanDifferentialBracket (c.metric s) (-s)
        (fun q => thm1569Potential Rl.flow n o (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p =
        W

variable (E) in
/-- **(Gb-2) The trace of the soliton equation on `ℛ_{<0}`** (Bamler III, trace of the first
line of (15.70), l.5585; `Ric ≡ 0` and `∇²q∞ = 2g - 2Σ dy∞_j²` of l.5753 give it too). In the
setting of `WeakBckwdsDevSlabPotentialSelfSimilarStatement`, for `o` at time `0`, in every
`n`-dimensional regular chart, at every interior chart time `s < 0`:
`R + Δf = n/(2τ)`, `τ = -s`, `f = thm1569Potential Rl.flow n o`.

*Why true.* The rows are `εᵢ`-selfsimilar: `∫∫ τ|Ric + ∇²fᵢ - g/(2τ)|² dν dt → 0`; under the local
smooth convergence `fᵢ → f∞` on `ℛ` the soliton equation `Ric + ∇²f∞ = g/(2τ)` holds on `ℛ`,
and its trace in dimension `n` is the claim. In the model: `Δ(|x|²/(4τ)) = n/(2τ)`. Size:
120–200 (trace form of the limit soliton equation; no `hessTensorAt` in the statement). -/
def WeakBckwdsDevSlabPotentialTraceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∀ (c : Rl.flow.RegularChart), c.dim = n →
    ∀ (s : ℝ) (hs : s ∈ interior c.times), s < 0 → ∀ p : c.Carrier,
      metricScalarAt (c.metric s) p +
          laplacian (LeviCivita (c.metric s)) (c.metric s)
            (fun q => thm1569Potential Rl.flow n o (c.toSpaceTime (q, ⟨s, interior_subset hs⟩)))
            p =
        (n : ℝ) / (2 * -s)

variable (E) in
/-- **(Gb-3) The limit is scalar flat on `ℛ_{<0}`** (Bamler III, `Ric ≡ 0` in
`eq_q_infty_idenitities`, l.5753). In the setting of
`WeakBckwdsDevSlabPotentialSelfSimilarStatement`, in every regular chart at every interior chart
time `s < 0`: `R = 0`.

*Why true.* The rows are `εᵢ`-static: `∫∫ |Ric|² dν dt → 0` on the window; with local smooth
convergence on `ℛ` and positive limit density, `Ric ≡ 0` on `ℛ`. (`R ≥ 0` alone is proved:
`lem222_regularChart_dim_and_scalar_nonneg`.) In the model: `R = 0`. Size: 80–150. -/
def WeakBckwdsDevSlabScalarZeroStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (s : ℝ), s ∈ interior c.times → s < 0 → ∀ p : c.Carrier,
    metricScalarAt (c.metric s) p = 0

/-! ## Generic pieces -/

/-- **`∂_𝔱 f = |∇f|²` from the trace identity** (the proof of `thm1569PotentialTimeDeriv`, with
its trace input `R + Δf = n/(2τ)` at `(s, p)` made explicit). -/
theorem potentialTimeDeriv_of_trace (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hT : R.times = Iic 0) (n : ℕ) (x₀ : R.flow.SpaceTime) (hx0 : (x₀.time : ℝ) = 0)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hs0 : s < 0) (p : c.Carrier)
    (htr : metricScalarAt (c.metric s) p +
        laplacian (LeviCivita (c.metric s)) (c.metric s)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p =
      (n : ℝ) / (2 * ((x₀.time : ℝ) - s))) :
    HasDerivAt (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ p)
      ((c.metric s).inner p
        (gradientFun (c.metric s)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p)
        (gradientFun (c.metric s)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p))
      s := by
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

/-- **`τ|∇f|² = f - W` from the three identities** (bracket `= W`, trace `R + Δf = n/(2τ)` and
`R = 0`), with `τ = -s > 0` and chart dimension `n`. -/
theorem potential_gradSq_eq_of_identities {d n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (f : M → ℝ) (p : M) {s W : ℝ} (hs0 : s < 0)
    (hd : d = n) (hB : Entropy.perelmanDifferentialBracket g (-s) f p = W)
    (htr : metricScalarAt g p + laplacian (LeviCivita g) g f p = (n : ℝ) / (2 * -s))
    (hR : metricScalarAt g p = 0) :
    -s * normGradSqFun g f p = f p - W := by
  unfold Entropy.perelmanDifferentialBracket at hB
  rw [finrank_euclideanSpace_fin] at hB
  have hdn : (d : ℝ) = n := by exact_mod_cast hd
  have hmul : -s * (metricScalarAt g p + laplacian (LeviCivita g) g f p) = (n : ℝ) / 2 := by
    rw [htr]
    have hs1 : s ≠ 0 := hs0.ne
    field_simp
  rw [hR] at hB hmul
  linear_combination (-1 : ℝ) * hB + 2 * hmul - hdn

/-- **The two forms of the potential agree** at a regular point before time `0` where the
kernel is positive: `-log((4πτ)^{n/2} K) = -log K - (n/2) log(4πτ)`. -/
theorem weakBckwdsDevLimitPotential_eq_thm1569Potential {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (n : ℕ) (o : Rl.flow.SpaceTime) (ho : (o.time : ℝ) = 0) (w : Rl.flow.regularPart)
    (hw : ((w : Rl.flow.SpaceTime).time : ℝ) < 0)
    (hK : 0 < Rl.flow.regularPartHeatKernel o w) :
    weakBckwdsDevLimitPotential n o w = thm1569Potential Rl.flow n o w := by
  unfold weakBckwdsDevLimitPotential thm1569Potential
  have hτ : 0 < 4 * Real.pi * -((w : Rl.flow.SpaceTime).time : ℝ) := by
    have := Real.pi_pos
    have : 0 < -((w : Rl.flow.SpaceTime).time : ℝ) := by linarith
    positivity
  rw [ho, zero_sub, Real.log_mul (Real.rpow_pos_of_pos hτ _).ne' hK.ne', Real.log_rpow hτ]
  ring

/-! ## The glue -/

/-- **(G-b) over (Gb-1), (Gb-2) and (Gb-3).** -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_children
    (hB : WeakBckwdsDevSlabPotentialBracketStatement.{u} E)
    (hTr : WeakBckwdsDevSlabPotentialTraceStatement.{u} E)
    (hR0 : WeakBckwdsDevSlabScalarZeroStatement.{u} E) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho
  obtain ⟨W, hW⟩ := hB n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim o ho
  have hT : Rl.times = Iic 0 := hlim.2.1
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  refine ⟨W, fun z s hs hs0 => ?_⟩
  obtain ⟨φ, hφ, hmem⟩ :=
    (Rl.flow.regularPartSpacetime hI hIn hcompat).exists_mem_range
      ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z s)
  have hφ' := hφ
  obtain ⟨c, rfl⟩ : ∃ c : Rl.flow.RegularChart, c.toRegularPartChart = φ := hφ'
  obtain ⟨⟨(p : c.Carrier), ⟨s', (hs' : s' ∈ c.openTimes)⟩⟩, hp⟩ := hmem
  obtain rfl : s = s' := ((c.toRegularPartChart.time_eq_of_apply_eq hp).symm.trans
    ((Rl.flow.regularPartSpacetime hI hIn hcompat).time_survivalPoint hs)).symm
  have hpt : ∀ σ (hσ : σ ∈ c.openTimes),
      (((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z σ : Rl.flow.regularPart) :
        Rl.flow.SpaceTime) = c.toSpaceTime (p, ⟨σ, c.openTimes_subset hσ⟩) :=
    fun σ hσ => congrArg Subtype.val
      (RicciFlow.Geometry.RicciFlowSpacetime.survivalPoint_eq_chart_of_mem_times hφ hs'
        hp.symm hσ)
  have hIic : Rl.times ∈ 𝓝 s := by
    rw [hT]
    exact Iic_mem_nhds hs0
  have hO : c.openTimes ∈ 𝓝 s := by
    have h1 := c.openTimes_mem_nhdsWithin s hs'
    rwa [nhdsWithin_eq_nhds.2 hIic] at h1
  have hsi : s ∈ interior c.times := by
    have h1 := hs'.2
    rw [nhdsWithin_eq_nhds.2 hIic] at h1
    exact mem_interior_iff_mem_nhds.2 h1
  have hcd : c.dim = n :=
    (limitRow_chart_dim_eq htol hlim c p (interior_subset hsi) hsi hs0).trans hn
  have htr := hTr n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim o ho c hcd s hsi hs0 p
  have hderiv := potentialTimeDeriv_of_trace Rl hT n o ho c hsi hs0 p
    (by rw [ho, zero_sub]; exact htr)
  have hG := potential_gradSq_eq_of_identities (c.metric s)
    (fun q => thm1569Potential Rl.flow n o (c.toSpaceTime (q, ⟨s, interior_subset hsi⟩))) p hs0
    hcd (hW c hcd s hsi hs0 p) htr
    (hR0 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim c s hsi hs0 p)
  beta_reduce at hG
  have hchart : HasDerivAt
      (fun σ => -σ * (c.chartValue (thm1569Potential Rl.flow n o) σ p - W)) 0 s := by
    refine ((hasDerivAt_id' s).neg.mul (hderiv.sub_const W)).congr_deriv ?_
    rw [c.chartValue_of_mem _ (interior_subset hsi)]
    change -1 * (_ - W) + -s * normGradSqFun (c.metric s) _ p = 0
    linear_combination hG
  refine hchart.congr_of_eventuallyEq ?_
  filter_upwards [hO, Iio_mem_nhds hs0] with σ hσ hσ0
  have hσt : σ ∈ c.times := c.openTimes_subset hσ
  have hwt : ((((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z σ :
      Rl.flow.regularPart) : Rl.flow.SpaceTime).time : ℝ) < 0 := by
    rw [hpt σ hσ]
    exact hσ0
  have hK := weakBckwdsDevSlabPoleKernelPos n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr
    hlim hI hIn hcompat o ho _ hwt
  rw [weakBckwdsDevLimitPotential_eq_thm1569Potential n o ho _ hwt hK, hpt σ hσ,
    c.chartValue_of_mem _ hσt]
  rfl

end RicciFlow.Bamler.Structure
