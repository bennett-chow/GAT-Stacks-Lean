/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSegmentPathGenSplit
import RicciFlow.Bamler.Structure.WindowChartLiftDisplacementGenProof
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkRowCoordSupGenPort

/-! # (P-a-Gen) the flat level segment over one chart-level child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (P-a) `CentredWindowLevelFlatSegmentStatementGen E n`
(`CentredWindowLevelSegmentPathGenSplit.lean:123`), job J413.

`centredWindowLevelFlatSegmentGen_of_chartSegment` proves (P-a) over one child,

* (P-a-1) `WindowChartLevelFlatSegmentStatement`: in a regular chart `c` at an open time
  `τ < -1/2` where `Rm(g(τ)) = 0`, each point has a neighbourhood in which two level points of
  the splitting coordinates `u'` are joined by a level chart path of length `< 1`.

The glue picks a chart `c_w` through `w'`, proves `c_w.dim = n` from a flow-out point of its open
image (`hw'cl`), takes `Rm = 0` from `hRm`, and sets `U = c_w(V × c_w.times)`. Then (ST-a) follows
by `centredWindowLevelSegmentPathGen_of_flatSegment` and (SL-1) by
`centredWindowLevelSegmentStepGen_of_children` with the proved (ST-b)
`windowChartLiftDisplacementGen` and the proved time link `centredWindowTimeLinkGen` (J411).

## Truth check of (P-a) (J404's risk)

`IsPastSpacetimeSplittingGen` gives no `C²` field: `identities` gives orthonormal `gradientFun`
(`metricSharp` of `mvfderiv`, junk `0` off differentiability, so for `n ≥ 3` each `u'_a ∘ c(·, τ)`
is differentiable everywhere with `|∇u'_a| = 1`) and a `hessTensorAt = 0` that may be junk.
(P-a) is nevertheless TRUE, by the action route of (P-a-1) (no second derivatives). Without the
gradient identity it would fail: `u = z + f(x, y)` on `ℝ³` with `Ψ_v` the `z`-translation satisfies
`shift`, `lipschitz` and `chart`, and its level sets are graphs, not convex.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **Child (P-a-1): the flat level segment in one chart** (Bamler III lines 7137–7143, line 7140:
`{y∞ = 0}` is totally geodesic and flat). Let `(u', Ψ)` be a past spacetime splitting of a metric
flow, `c` a regular chart, `τ` an open time of `c` with `τ < -1/2` and `Rm(g_c(τ)) = 0`. Every
`b` has a neighbourhood `V` such that two points `b₀, b₁ ∈ V` with `u'(c(bᵢ, τ)) = 0` are joined
by a continuous `β` with `u'(c(β t, τ)) = 0` and `d_{g_c(τ)}(β t, β s) ≤ |s - t| ℓ` on `[0, 1]`,
for some `0 ≤ ℓ < 1`.

*TeX.* The segment `[x₀, x]` of a flat ball inside the totally geodesic level set (line 7140).

*Why true (no `C²` needed).* `flatChartDistance` gives a flat chart `Φ` at `b` with convex
target in which `d_{g_c(τ)}` is Euclidean; let `V` be the preimage of a ball of radius `< 1/2`.
`k = 0`: take the segment. `k ≥ 1`: (i) `identities` (`gradientFun` is junk `0` off
differentiability) makes `u'_a ∘ c(·, τ)` differentiable with `|∇u'_a| = 1`, hence `1`-Lipschitz
in `Φ`-coordinates on the ball. (ii) Near `x`, the orbit `o(s) = Ψ_{s eₐ} x` lies in the chart
(`continuousOn`), is `1`-Lipschitz (`lipschitz`, with `localIsometry`) and `u'_a(o s) = u'_a x + s`
(`shift`), so `|o s - o s'| = |s - s'|` in `Φ`-coordinates: `o(s) = x + s e(x)`, `|e(x)| = 1`, and
`e(x) = ∇u'_a(x)` (equality in Cauchy–Schwarz). (iii) `Ψ_{s eₐ}` preserves chart distances
(`chart`, `localIsometry`), so `|x - y + s (e(x) - e(y))| = |x - y|` for small `s` and nearby
`x, y`, forcing `e(x) = e(y)`. So `∇u'_a` is constant on the ball, `u'_a` is affine there, the
level set in the ball is convex, and `β t = Φ⁻¹((1 - t)Φ b₀ + tΦ b₁)` (clamped to `[0, 1]`) with
`ℓ = |Φ b₁ - Φ b₀|` works. (Steps (ii)–(iii) are the Killing-field computation of
`FlatChartKillingAffineStatement` with `localMazurUlam`, done on the orbit directly.)
*Paper check.* `n = 2` (`k = 0`): the segment in a flat disc. `n = 4`: lines 7137–7143.
*Size.* 250–400 (flat ball and segment 60–80, eikonal Lipschitz 60–80, straight orbits 60–100,
isometry step 60–100). -/
def WindowChartLevelFlatSegmentStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {k : ℕ} (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t),
    IsPastSpacetimeSplittingGen F u' Ψ →
    ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.times), τ ∈ c.openTimes → τ < -1 / 2 →
    (∀ q, metricRm04At (c.metric τ) q = 0) →
    ∀ b : c.Carrier, ∃ V ∈ 𝓝 b, ∀ b₀ ∈ V, ∀ b₁ ∈ V,
      (∀ a, u' a (c.toSpaceTime (b₀, ⟨τ, hτ⟩)) = 0) →
      (∀ a, u' a (c.toSpaceTime (b₁, ⟨τ, hτ⟩)) = 0) →
      ∃ (β : ℝ → c.Carrier) (ℓ : ℝ), Continuous β ∧ 0 ≤ ℓ ∧ ℓ < 1 ∧ β 0 = b₀ ∧ β 1 = b₁ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ a, u' a (c.toSpaceTime (β t, ⟨τ, hτ⟩)) = 0) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          riemannianEDistOf (c.metric τ) (β t) (β s) ≤ ENNReal.ofReal (|s - t| * ℓ)

/-! ## The glue -/

/-- **(P-a) over (P-a-1)** (Bamler III lines 7137–7143). A chart `c_w` through `w'` has
dimension `n` (its open image meets a flow-out point, whose chart meets `c` at `-1/2`), so it is
flat at `τ` (`hRm`); (P-a-1) at the base point gives `V`, and `U = c_w(V × c_w.times)`. -/
theorem centredWindowLevelFlatSegmentGen_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CentredWindowLevelFlatSegmentStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨cw, hcwt, ⟨bw, σw⟩, hbw⟩ := w'.2
  have hσw : (σw : ℝ) = ((w' : R.flow.SpaceTime).time : ℝ) := by rw [← hbw]; rfl
  have hτw : ((w' : R.flow.SpaceTime).time : ℝ) ∈ cw.times := by rw [← hσw]; exact σw.2
  have hτo : ((w' : R.flow.SpaceTime).time : ℝ) ∈ cw.openTimes := ⟨hτw, hcwt⟩
  -- the dimension of `c_w`
  obtain ⟨z, hzw, x', ⟨hx'F, -⟩, rfl⟩ :=
    mem_closure_iff.1 hw'cl _ cw.isOpen_range_toSpaceTime ⟨_, hbw⟩
  obtain ⟨⟨bz, σz⟩, hbz⟩ := hzw
  obtain ⟨-, c', b', τ', h₁, q', -, hb', hbase, -, -⟩ := hx'F
  have hcwd : cw.dim = n :=
    ((RegularChart.dim_eq_of_toSpaceTime_eq_of_mem cw c' σz.2 τ'.2 (hbz.trans hb'.symm)).trans
      (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c' c h₁ hq hbase)).trans hcd
  have hflat := hRm cw _ hτw hw't.2 hcwd
  obtain ⟨V, hV, hpath⟩ := hseg R.flow u' Ψ hS cw _ hτw hτo hw't.2 hflat bw
  refine ⟨cw.toSpaceTime '' (V ×ˢ univ), ?_, fun x₀ x hx₀U hxU hx₀t hxt hx₀l hxl => ?_⟩
  · rw [← hbw]
    exact cw.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds hV univ_mem)
  have hchart : ∀ x₁ : R.flow.regularPart,
      (x₁ : R.flow.SpaceTime) ∈ cw.toSpaceTime '' (V ×ˢ univ) →
      (x₁ : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
      ∃ b₁ ∈ V, (x₁ : R.flow.SpaceTime) = cw.toSpaceTime (b₁, ⟨_, hτw⟩) := by
    intro x₁ hx₁U hx₁t
    obtain ⟨⟨b₁, σ₁⟩, ⟨hb₁V, -⟩, hb₁⟩ := hx₁U
    refine ⟨b₁, hb₁V, ?_⟩
    have hσ : σ₁ = ⟨_, hτw⟩ := Subtype.ext (by
      have h1 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hb₁
      simp only [RegularChart.toSpaceTime_time] at h1
      rw [h1, hx₁t])
    rw [← hb₁, hσ]
  obtain ⟨b₀, hb₀V, hx₀e⟩ := hchart x₀ hx₀U hx₀t
  obtain ⟨b₁, hb₁V, hxe⟩ := hchart x hxU hxt
  obtain ⟨β, ℓ, hβ, hℓ0, hℓ1, hβ0, hβ1, hβl, hβd⟩ :=
    hpath b₀ hb₀V b₁ hb₁V (fun a => hx₀e ▸ hx₀l a) (fun a => hxe ▸ hxl a)
  have hreg : ∀ b : cw.Carrier, cw.toSpaceTime (b, ⟨_, hτw⟩) ∈ R.flow.regularPart :=
    fun b => ⟨cw, hcwt, _, rfl⟩
  refine ⟨cw, hτw, β, fun t => ⟨cw.toSpaceTime (β t, ⟨_, hτw⟩), hreg (β t)⟩, ℓ, hβ, hℓ0, hℓ1,
    ?_, ?_, fun t => rfl, hβl, hβd⟩
  · exact Subtype.ext ((congrArg (fun b => cw.toSpaceTime (b, ⟨_, hτw⟩)) hβ0).trans hx₀e.symm)
  · exact Subtype.ext ((congrArg (fun b => cw.toSpaceTime (b, ⟨_, hτw⟩)) hβ1).trans hxe.symm)

/-- **(ST-a) over (P-a-1)** (Bamler III lines 7137–7143). -/
theorem centredWindowLevelSegmentPathGen_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CentredWindowLevelSegmentPathStatementGen.{u} E n :=
  centredWindowLevelSegmentPathGen_of_flatSegment
    (centredWindowLevelFlatSegmentGen_of_chartSegment hseg)

/-- **(SL-1) over (P-a-1)** (Bamler III lines 7137–7143; (ST-b) is the proved
`windowChartLiftDisplacementGen`, the time link the proved `centredWindowTimeLinkGen`). -/
theorem centredWindowLevelSegmentStepGen_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CentredWindowLevelSegmentStepStatementGen.{u} E n :=
  centredWindowLevelSegmentStepGen_of_children
    (centredWindowLevelSegmentPathGen_of_chartSegment hseg) (windowChartLiftDisplacementGen n)
    (centredWindowTimeLinkGen n)

end RicciFlow.Bamler.Structure
