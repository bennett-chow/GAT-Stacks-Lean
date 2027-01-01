/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusFlowLineEntryProof
import RicciFlow.Bamler.Structure.Thm1569LocalFlowLineProof
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Theorem 15.69, child (FL-ab) of `hcut`: uniform backward existence of flow lines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`(a),(b),(g),
TeX l.4741–4760), Theorem 15.69, proof paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724).

`Thm1569SlabRadiusBackwardExistenceStatement'` (`Thm1569SlabRadiusFlowLineEntryProof.lean`) asks
for a uniform backward existence time `δ = δ(r, a, b, F₀)` of flow lines of `∂_𝔱 - ∇f` through
regular points `z` with `r̃(z) ≥ r`, `a ≤ 𝔱(z) ≤ b < 0`, `f(z) ≤ F₀`. This file proves it
(`thm1569SlabRadiusBackwardExistence'_of_children`) over two children:

* (FL-a) `Thm1569SlabRadiusChartBoundStatement'`: around every such `z` there is a regular chart
  `c ∋ (p, 𝔱(z))` whose interior times contain `(𝔱(z) - δ₀, 𝔱(z) + ε₀)`, whose time-`𝔱(z)` ball
  `B(p, ρ)` has compact closure, and on which `|∇_{g_s} f(·, s)|_{g_{𝔱(z)}} ≤ V` for
  `s ∈ (𝔱(z) - δ₀, 𝔱(z)]`, with `ρ, δ₀, V` depending only on `r, a, b, F₀` (and the setting);
* (FL-b) `ChartGradientFlowUniformStatement`: generic uniform Picard–Lindelöf, a backward
  existence time `δ = δ(ρ, δ₀, V)` for `β' = -∇_{g_s} F(s, ·)` under those bounds.

The glue (FL-c, proved here) reads the chart solution as a flow line
(`thm1569IsFlowLine_of_chartCurve`, the chart-change argument of `thm1569LocalFlowLine'`).

No `Thm1569Statement`, box 2.18 hypothesis, `NashTransferCore`, Lemma 15.27 or forward-survival
clause of `Lem_tdrrm`(g) is used; the backward `(g)` content enters only through (FL-a).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (FL-a): a regular chart at scale `r` with a uniform speed bound** (Bamler III,
`Lem_tdrrm`(a),(b),(g), TeX l.4743–4752; (15.70), TeX l.5585–5586). In the setting of
`Thm1569SlabRadiusBackwardExistenceStatement'`, for every `r > 0`, window `a ≤ 𝔱 ≤ b < 0` and
level `F₀` there are `ρ, δ₀, V > 0` such that every regular `z` with `a ≤ 𝔱(z) ≤ b`,
`r̃(z) ≥ r` and `f(z) ≤ F₀` is `c(p, 𝔱(z))` for a regular chart `c` whose interior times contain
`(𝔱(z) - δ₀, 𝔱(z) + ε₀)` for some `ε₀ > 0`, whose ball `B_{g_{𝔱(z)}}(p, ρ)` has compact closure,
and on whose ball `|∇_{g_s} f(·, s)|_{g_{𝔱(z)}} ≤ V` for `s ∈ (𝔱(z) - δ₀, 𝔱(z)]`.

*Why true.* `r̃(z) ≥ r > 0` puts `z` in `ℛ*` (`Lem_tdrrm`(b)); by `Lem_tdrrm`(g) the backward
part of `P°(z; r̃, -r̃²)` lies in `ℛ*` and is unscathed (only the backward clause is used), and
smooth convergence with `Lem_tdrrm`(a) gives `|Rm| ≤ r⁻²` there. The unscathed chart
realization (`UnscathedChartRealizationK`, `A = r`, `T⁻ = r²`) gives `c`, with compact closure of
`B(p, ρ)` for `ρ = r/2 < A`; `|Ric| ≤ C r⁻²` makes `g_s`, `s ∈ [𝔱(z) - r²/4, 𝔱(z)]`, uniformly
equivalent on that ball. The trace of (15.70) and its second line give
`τ(R + |∇f|²) = f - W` (`τ = -s ≥ -b > 0`), and `∂_s f`, `∇f` are bounded in terms of `f`, so
`f` and then `|∇f|` stay bounded by a constant depending on `F₀, W, r, a, b, n` on the ball over
`s ∈ (𝔱(z) - δ₀, 𝔱(z)]` for `δ₀ = δ₀(r)` small. Estimated 200–350 lines (chart realization,
curvature-to-metric equivalence, the trace identity). -/
def Thm1569SlabRadiusChartBoundStatement' (n Δ : ℕ) : Prop :=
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
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 →
            ∃ ρ δ₀ V : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ 0 < V ∧
            ∀ z ∈ R.flow.regularPart, a ≤ (z.time : ℝ) → (z.time : ℝ) ≤ b →
              ENNReal.ofReal r ≤ Rad z → thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∃ (c : R.flow.RegularChart) (p : c.Carrier) (ε₀ : ℝ), 0 < ε₀ ∧
                Ioo ((z.time : ℝ) - δ₀) (z.time + ε₀) ⊆ interior c.times ∧
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) ∧
                IsCompact (closure (riemannianBallOf (c.metric z.time) p ρ)) ∧
                ∀ s ∈ Ioc ((z.time : ℝ) - δ₀) z.time,
                  ∀ q ∈ riemannianBallOf (c.metric z.time) p ρ,
                    (c.metric z.time).inner q
                      (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
                      (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s)
                        q) ≤ V ^ 2

/-- **Child (FL-b): uniform Picard–Lindelöf for a time-dependent gradient flow** (generic; the
ODE step of TeX l.5723). For `ρ, δ₀, V > 0` there is `δ ∈ (0, δ₀)` such that: if `g` is locally
smooth on `[σ - δ₀, σ + ε₀]`, `F` is jointly smooth on `(σ - δ₀, σ + ε₀) × M`, the ball
`B_{g_σ}(p, ρ)` has compact closure, and `|∇_{g_s} F(s, ·)|_{g_σ} ≤ V` on that ball for
`s ∈ (σ - δ₀, σ]`, then a solution of `β' = -∇_{g_s} F(s, ·)` with `β σ = p` exists on
`(σ - δ, σ + ε)` for some `ε > 0`.

*Why true.* Take `δ = min (δ₀/2) (ρ/(2V))`. Local existence (`chartGradientFlow`) and
uniqueness on the Hausdorff `M` give a maximal solution through `(σ, p)`. While the backward
solution stays in `B_{g_σ}(p, ρ)`, its `g_σ`-speed is `≤ V`, so its `g_σ`-length over
`[s, σ]`, hence `d_{g_σ}(p, β s)`, is `≤ V (σ - s) ≤ ρ/2`; so it stays in the compact set
`{d_{g_σ}(p, ·) ≤ ρ/2} ∩ closure B(p, ρ)` (inside the open ball), on which the smooth field has
a uniform local existence time over `[σ - δ₀/2, σ]`, so it cannot stop before `σ - δ`.
Estimated 150–250 lines (maximal solutions, length–distance bound, escape from compacts). -/
def ChartGradientFlowUniformStatement : Prop :=
  ∀ ρ δ₀ V : ℝ, 0 < ρ → 0 < δ₀ → 0 < V → ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
      (σ ε₀ : ℝ), 0 < ε₀ → MetricFamilyLocallySmoothOn g (σ - δ₀) (σ + ε₀) →
      ∀ F : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2)
        (Ioo (σ - δ₀) (σ + ε₀) ×ˢ univ) →
      ∀ p : M, IsCompact (closure (riemannianBallOf (g σ) p ρ)) →
      (∀ s ∈ Ioc (σ - δ₀) σ, ∀ q ∈ riemannianBallOf (g σ) p ρ,
        (g σ).inner q (gradientFun (g s) (F s) q) (gradientFun (g s) (F s) q) ≤ V ^ 2) →
      ∃ ε > 0, ∃ β : ℝ → M, β σ = p ∧
        ∀ s ∈ Ioo (σ - δ) (σ + ε), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g s) (F s) (β s)))

/-! ## Glue (FL-c) -/

/-- **A chart solution of `β' = -∇f` is a flow line of `∂_𝔱 - ∇f`** (the chart-change argument
of `thm1569LocalFlowLine'`): on an open set `K` of negative interior chart times of `c`, the
curve `s ↦ c(β s, s)` is a flow line. -/
theorem thm1569IsFlowLine_of_chartCurve {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (n : ℕ) {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0) (c : R.flow.RegularChart)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : K ⊆ interior c.times) (hKs : K ⊆ Iio 0)
    {β : ℝ → c.Carrier}
    (hβ : ∀ s ∈ K, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) β s ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) (β s))))
    (x : R.flow.SpaceTime) :
    ∃ γ : ℝ → R.flow.SpaceTime, (∀ s (h : s ∈ c.times), γ s = c.toSpaceTime (β s, ⟨s, h⟩)) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ K := by
  classical
  let γ : ℝ → R.flow.SpaceTime := fun s =>
    if h : s ∈ c.times then c.toSpaceTime (β s, ⟨s, h⟩) else x
  have hγ : ∀ s (h : s ∈ c.times), γ s = c.toSpaceTime (β s, ⟨s, h⟩) :=
    fun s h => by simp only [γ, dite_eq_left h]
  refine ⟨γ, hγ, fun s hs => ?_⟩
  have hsI := hKc hs
  have hs0 : s < 0 := hKs hs
  have hsO := thm1569_mem_openTimes hsI
  refine ⟨by rw [hγ s hsO.1]; rfl, by rw [hγ s hsO.1]; exact c.isRegularPoint _ hsO.2, ?_⟩
  intro c' hσ' p' hp'
  have hsO' := thm1569_mem_openTimes hσ'
  have hpp : c.toSpaceTime (β s, ⟨s, hsO.1⟩) = c'.toSpaceTime (p', ⟨s, hsO'.1⟩) :=
    (hγ s hsO.1).symm.trans hp'.symm
  obtain ⟨χ, U, Jt, hU, hβU, hχp, hJt, hJc, hJc', hdiff, hiso, htr⟩ :=
    hcompat c c' (β s, ⟨s, hsO⟩) (p', ⟨s, hsO'⟩) (Subtype.ext hpp)
  have hJt' : Jt ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0)]
    exact hJt
  have hsJt : s ∈ Jt := mem_of_mem_nhds hJt'
  have htr' : ∀ y ∈ U, ∀ s' (h1 : s' ∈ c.openTimes) (h2 : s' ∈ c'.openTimes), s' ∈ Jt →
      c.toSpaceTime (y, ⟨s', h1.1⟩) = c'.toSpaceTime (χ y, ⟨s', h2.1⟩) :=
    fun y hy s' h1 h2 h3 => congrArg Subtype.val (htr y hy s' h1 h2 h3)
  have hβs := hβ s hs
  let χ₀ : c.Carrier → c'.Carrier := χ
  refine ⟨χ₀ ∘ β, hχp, ?_, ?_⟩
  · have hU' : β ⁻¹' U ∈ 𝓝 s := hβs.continuousAt.preimage_mem_nhds (hU.mem_nhds hβU)
    filter_upwards [hJt', hU', hKo.mem_nhds hs] with s' h1 h2 h3 hs'c'
    rw [hγ s' (interior_subset (hKc h3))]
    exact (htr' (β s') h2 s' (hJc h1) (hJc' h1) h1).symm
  · have hd : IsLocalDiffeomorphAt (𝓡 c.dim) (𝓡 c'.dim) ∞ χ₀ (β s) := hdiff ⟨β s, hβU⟩
    have hmd : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) := hd.mdifferentiableAt (by simp)
    have hf' := (thm1569_potential_slice_contMDiff hT n x₀ c' hσ'
      (by rw [hx₀]; exact hs0)).mdifferentiableAt (by simp) (x := χ₀ (β s))
    have hff : c.chartValue (thm1569Potential R.flow n x₀) s =ᶠ[𝓝 (β s)]
        (fun q => thm1569Potential R.flow n x₀ (c'.toSpaceTime (q, ⟨s, interior_subset hσ'⟩)))
          ∘ χ₀ := by
      filter_upwards [hU.mem_nhds hβU] with y hy
      rw [c.chartValue_of_mem _ hsO.1]
      exact congrArg (thm1569Potential R.flow n x₀) (htr' y hy s hsO hsO' hsJt)
    have hnat := mfderiv_gradientFun_eq_of_isometry (c.metric s) (c'.metric s) hd
      (hiso s hsJt (β s) hβU) hf' hff
    refine (HasMFDerivAt.comp s hmd.hasMFDerivAt hβs).congr_mfderiv ?_
    have key : ∀ (r : ℝ) (v : TangentSpace (𝓡 c.dim) (β s)),
        mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) (r • -v) =
          r • -(mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) v) := fun r v => by
      rw [map_smul, map_neg]
    exact ContinuousLinearMap.ext fun (r : ℝ) =>
      (key r _).trans (congrArg (fun v => r • -v) hnat)

/-- **(FL-ab) over (FL-a) and (FL-b)**: uniform backward existence of flow lines of `∂_𝔱 - ∇f`
where `r̃ ≥ r`. The chart of (FL-a) is smooth on `[𝔱(z) - δ₀/2, 𝔱(z) + ε₁]`, the potential is
jointly smooth there, (FL-b) solves the ODE on `(𝔱(z) - δ, 𝔱(z) + ε)` with `δ = δ(ρ, δ₀/2, V)`,
and `thm1569IsFlowLine_of_chartCurve` reads the solution as a flow line. -/
theorem thm1569SlabRadiusBackwardExistence'_of_children {n Δ : ℕ}
    (hA : Thm1569SlabRadiusChartBoundStatement'.{u} E n Δ)
    (hB : ChartGradientFlowUniformStatement.{u}) :
    Thm1569SlabRadiusBackwardExistenceStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr a b F₀ hb
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨ρ, δ₀, V, hρ, hδ₀, hV, hA'⟩ := hA hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol
    hsc hK hI hIn hcompat ψ Rad hRad r hr a b F₀ hb
  obtain ⟨δ, hδ, hδδ₀, hU⟩ := hB ρ (δ₀ / 2) V hρ (by positivity) hV
  refine ⟨δ, hδ, fun z hz hza hzb hzr hzf => ?_⟩
  obtain ⟨c, p, ε₀, hε₀, hwin, hp, hcpt, hspeed⟩ := hA' z hz hza hzb hzr hzf
  set σ : ℝ := (z.time : ℝ) with hσ
  have hσ0 : σ < 0 := lt_of_le_of_lt hzb hb
  have hε₁0 : 0 < min (ε₀ / 2) (-σ / 2) := lt_min (by linarith) (by linarith)
  have hε₁le : min (ε₀ / 2) (-σ / 2) ≤ ε₀ / 2 := min_le_left _ _
  have hε₁σ : min (ε₀ / 2) (-σ / 2) ≤ -σ / 2 := min_le_right _ _
  have hO : Ioo (σ - δ₀ / 2) (σ + min (ε₀ / 2) (-σ / 2)) ⊆ interior c.times :=
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans hwin
  have hamem : σ - δ₀ / 2 ∈ interior c.times := hwin ⟨by linarith, by linarith⟩
  have hbmem : σ + min (ε₀ / 2) (-σ / 2) ∈ interior c.times :=
    hwin ⟨by linarith, by linarith⟩
  have hsm : MetricFamilyLocallySmoothOn c.metric (σ - δ₀ / 2)
      (σ + min (ε₀ / 2) (-σ / 2)) :=
    c.isRicciFlowOn.locallySmooth _ (interior_subset hamem) _ (interior_subset hbmem)
      (by linarith)
  have hk : ∀ s ∈ interior c.times, s < 0 → s ∈ c.kernelTimes x₀.time := fun s hs hs0 =>
    thm1569_mem_kernelTimes hT x₀ c hs (by rw [hx₀]; exact hs0)
  have hF := thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hk _ hamem (by linarith))
    (hk _ hbmem (by linarith)) (by linarith) fun s hs => thm1569_mem_openTimes (hO hs)
  obtain ⟨ε, hε, β, hβ0, hβ⟩ := hU c.dim c.Carrier c.metric σ (min (ε₀ / 2) (-σ / 2)) hε₁0
    hsm (c.chartValue (thm1569Potential R.flow n x₀)) hF p hcpt
    (fun s hs q hq => hspeed s ⟨by linarith [hs.1], hs.2⟩ q hq)
  have hε₂0 : 0 < min ε (min (ε₀ / 2) (-σ / 2)) := lt_min hε hε₁0
  have hε₂l : min ε (min (ε₀ / 2) (-σ / 2)) ≤ ε := min_le_left _ _
  have hε₂r : min ε (min (ε₀ / 2) (-σ / 2)) ≤ min (ε₀ / 2) (-σ / 2) := min_le_right _ _
  have hKO : Ioo (σ - δ) (σ + min ε (min (ε₀ / 2) (-σ / 2))) ⊆
      Ioo (σ - δ₀ / 2) (σ + min (ε₀ / 2) (-σ / 2)) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hKs : Ioo (σ - δ) (σ + min ε (min (ε₀ / 2) (-σ / 2))) ⊆ Iio 0 := fun s hs => by
    have := hs.2
    rw [mem_Iio]
    linarith
  obtain ⟨γ, hγ, hfl⟩ := thm1569IsFlowLine_of_chartCurve hT hcompat n hx₀ c isOpen_Ioo
    (hKO.trans hO) hKs (β := β)
    (fun s hs => hβ s (Ioo_subset_Ioo le_rfl (by linarith) hs)) z
  refine ⟨min ε (min (ε₀ / 2) (-σ / 2)), hε₂0, γ, ?_, hKs, hfl⟩
  have hσc : σ ∈ c.times := interior_subset (hO ⟨by linarith, by linarith⟩)
  rw [hγ σ hσc, hβ0]
  exact hp hσc

end RicciFlow.Bamler.Structure
