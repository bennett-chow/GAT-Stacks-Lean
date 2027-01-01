/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformStage

/-!
# Examples for UC-H, the uniform stage bounds of Lemma 9.23's atlas member

Consumers of `Lemma923ChartUniformStage` (Bamler 2023, Section 9.4, Definition 9.20, Theorem 9.21
and Lemma 9.23; lane UC-H of the route-A′ contract, the related development), with every
exported conjunct used as the bounded uniform chart clause will use it:

- `toChartFlow_rebase`: re-basing the chart flow of a regular chart at a new point and time is the
  chart flow there, by `rfl` (the form in which L-SH's conclusion is read in UC-H).
- `exists_shiftBounds_toChartFlow`: L-SH in the regular-chart form, at every small scale, for
  charts of any metric flow of one dimension (`exists_shiftBounds_of_le`, `ShiftBounds.of_eq`).
- `exists_nhds_uniform_stageBounds`: the shape of the bounded uniform chart clause, up to the
  assembly of the atlas member: ONE neighbourhood `W` of `x_∞` and ONE scale `ρ`, both fixed
  before the subsequence, such that along every subsequence there is a chart realization with
  `MassPos` whose member triples, for every limit map and kernel extension, have their image
  containing `W` and below a time of `I^∞`, and the stage bounds on `W` at scale `ρ`
  (`Witness.exists_uniform_chartRealization_stageBounds` with `MetricFlow.parabolicBall_mem_nhds`).

Labels: as in `Lemma923ChartUniformStage` (the stage bounds are C given their hypotheses, on the
statement-level grounds of `φ_∞`, on `MassPos` through `Φ`; the shift lemmas are P). No K.
-/

open Set Filter Topology
open DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.UniformStageExamples

open ChartFlow Lemma923Map

/-- **Re-basing a regular chart's chart flow** at the point `z` and the time `s` gives its chart
flow at `(z, s)`, by `rfl`. -/
theorem toChartFlow_rebase {I' : Set ℝ} {F : MetricFlow.{u} I'} (ψ : F.RegularChart)
    (y z : ψ.Carrier) (t s : ℝ) :
    ({ ψ.toChartFlow y t with point := z, time := s } : ChartFlow.{u} ψ.dim) =
      ψ.toChartFlow z s :=
  rfl

/-- **L-SH for regular charts at every small scale**: for `r, α > 0` there is `r₀ > 0` such that
for every `ρ ∈ (0, r₀]` some `α' > 0` works for every regular chart of dimension `n` of every
metric flow: the bounds of Definition 9.20 at `(r, α)` at `(y, t)` give the bounds at `(ρ, α')` at
every `(z, s)` with `d_{g_t}(y, z) < ρ` and `|s - t| ≤ ρ²`. -/
theorem exists_shiftBounds_toChartFlow (n : ℕ) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ ∈ Ioc 0 r₀, ∃ α' : ℝ, 0 < α' ∧
      ∀ {I' : Set ℝ} (F : MetricFlow.{u} I') (ψ : F.RegularChart), ψ.dim = n →
        ∀ (y z : ψ.Carrier) (t s : ℝ), (ψ.toChartFlow y t).Bounds r α →
          riemannianEDistOf (ψ.metric t) y z < ENNReal.ofReal ρ → |s - t| ≤ ρ ^ 2 →
            (ψ.toChartFlow z s).Bounds ρ α' := by
  obtain ⟨r₀, hr₀, h⟩ := exists_shiftBounds_of_le.{u} n hr hα
  refine ⟨r₀, hr₀, fun ρ hρ => ?_⟩
  obtain ⟨α', hα', hs⟩ := h ρ hρ
  refine ⟨α', hα', fun F ψ hψ y z t s hb hz hst => ?_⟩
  have hst' : s ∈ Icc (t - ρ ^ 2) (t + ρ ^ 2) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hst
    exact ⟨by linarith, by linarith⟩
  exact (hs.of_eq hψ) (ψ.toChartFlow y t) hb z hz s hst'

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The shape of the bounded uniform chart clause** (up to the assembly of the atlas member): in
the setting of Section 9.4, for a witness of smooth convergence at `x_∞` with
`t(x_∞) < sup I^∞`, there are ONE neighbourhood `W` of `x_∞` and ONE scale `ρ > 0` such that along
EVERY subsequence `σ` there is a chart realization `D` with `MassPos` (so limit maps exist) such
that for every limit map `Φ` and every kernel extension `X` with the heat and conjugate fields, the
image of `φ_∞` contains `W` and lies below a time of `I^∞`, and the member triple has the stage
bounds of Definition 9.20 at scale `ρ` over every chart point of `W`. -/
theorem exists_nhds_uniform_stageBounds (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ W ∈ 𝓝 xInf, ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (φ₀ : ℕ → ℕ)
        (ψ : ∀ k, (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
        (yk : ∀ k, (ψ k).Carrier)
        (L : ChartFlowLimit
          (fun k => ((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k))
          hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)))
        (D : Realization (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J H L
          (fun k => ((w.point (σ (φ₀ k))).time : ℝ)) xInf (fun k => w.point (σ k))),
        D.MassPos ∧
        ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs) (hheat : X.HeatField)
          (hconj : X.ConjugateField),
          W ⊆ range (X.toRegularChart hheat hconj).toSpaceTime ∧
          (∀ z ∈ range (X.toRegularChart hheat hconj).toSpaceTime,
            ∃ s ∈ I none, (z.time : ℝ) < s) ∧
          ∀ (p : (X.toRegularChart hheat hconj).Carrier)
            (t : (X.toRegularChart hheat hconj).times),
            (X.toRegularChart hheat hconj).toSpaceTime (p, t) ∈ W →
              ∃ α' : ℝ, 0 < α' ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
                ((D.chart (Φ.d y.2)).toChartFlow (D.toCarrier (Φ.d y.2) y.1.1.down.1)
                    y.1.2).Bounds ρ α' ∧
                  Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart (Φ.d y.2)).openTimes := by
  obtain ⟨r, hr, α, δu, ρu, A', ρ, ρW₀, -, -, -, -, hρ, hρW₀, htimes, h⟩ :=
    w.exists_uniform_chartRealization_stageBounds hS hlt
  set ρW : ℝ≥0 := ⟨ρW₀, hρW₀.le⟩ with hρWdef
  have hρW : 0 < ρW := hρW₀
  have hbW := htimes ρW hρW le_rfl
  refine ⟨(P none).flow.parabolicBall xInf ρW hbW,
    (P none).flow.parabolicBall_mem_nhds xInf ρW hρW hbW, ρ, hρ, fun σ hσ => ?_⟩
  obtain ⟨n, -, φ₀, -, ψ, hn, yk, -, -, -, L, D, -, hmp, -, hX⟩ := h σ hσ
  refine ⟨n, r, hr, φ₀, ψ, hn, yk, L, D, hmp, fun Φ Cs X hheat hconj => ?_⟩
  obtain ⟨hbelow, hball⟩ := hX Φ Cs X hheat hconj
  obtain ⟨hsub, hstage⟩ := hball ρW hρW le_rfl hbW
  exact ⟨hsub, hbelow, hstage⟩

end Bamler.MetricFlow.SmoothConvergence.UniformStageExamples

end
