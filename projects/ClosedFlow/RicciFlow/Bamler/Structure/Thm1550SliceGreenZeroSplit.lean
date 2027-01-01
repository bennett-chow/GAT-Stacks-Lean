/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenLeavesProof

/-! # Theorem 15.50 (v): leaf 8, the slice Green identity, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (`∫ ⟨∇η_r, ∇y∞_l⟩ … = -∫ … Δy∞_l … = 0` on `ℛ_u`). Leaf 8 of the Thm 15.50 (v)
frontier, `Thm1550SliceGreenZeroStatement` (`Thm1550LineSliceGreenIdentityChildren.lean`), is
proved here (`thm1550SliceGreenZero_of_children`) over three children:

* (8a) `Thm1550ManifoldGreenHessZeroStatement`: on one Riemannian manifold, for `Φ` smooth with
  compact support and `Y` smooth with `∇²Y = 0`, `∫ ⟨∇Φ, ∇Y⟩ dvol_g = 0`.
* (8b-1) `Thm1550SliceGreenChartStatement`: if the test function is supported (on the slice) in
  one chart slice `c(·, s)`, with compact support in `M'`, then the slice integrand
  `⟨∇Φ, ∇Y⟩ / K` is `ν_{x;s}`-integrable and its integral is the chart integral
  `∫_{M'} ⟨∇(Φ ∘ c_s), ∇(Y ∘ c_s)⟩ dg'_s`.
* (8b-2) `Thm1550SliceGreenPartitionStatement`: a test function supported on a compact subset of
  `ℛ_s` splits as finitely many test functions, each supported in one chart slice, vanishing
  where the original does, with the pairing additive on the slice.

The glue sums (8b-1) over the pieces of (8b-2) and kills each chart integral with (8a).
`thm1550Completeness_of_greenZeroChildren_pointBound`: Theorem 15.50 (v) over (8a), (8b-1),
(8b-2) and (b-i-2-P).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (8a): Green's identity against a Hessian-free function on one manifold.** On a
Hausdorff σ-compact smooth manifold `M` without boundary with a smooth Riemannian metric `g`, if
`Φ` is smooth with compact support and `Y` is smooth with `∇²Y = 0`, then
`∫_M ⟨∇Φ, ∇Y⟩ dvol_g = 0`.

TeX: proof of Theorem 15.50 (v), lines 5398–5430 (`Δy∞_l = 0` since `∇²y∞_l = 0`).

*Why true.* Take a smooth compactly supported cutoff `χ` with `χ = 1` on a neighbourhood `U` of
`tsupp Φ`. Then `⟨∇Φ, ∇Y⟩ = ⟨∇Φ, ∇(χY)⟩` pointwise (on `U` the two gradients agree; off
`tsupp Φ`, `∇Φ = 0`), and Green's first identity with the compactly supported `χY`
(`green_first_integral_inner_grad_eq_neg_integral_smul_laplacian`, `gradG = gradientFun`) gives
`∫ ⟨∇Φ, ∇(χY)⟩ = -∫ Φ Δ(χY)`. On `U`, `Δ(χY) = ΔY = tr ∇²Y = 0`
(`laplacian_eq_chart_hessian_trace`, locality of `ΔG`), and off `U`, `Φ = 0`.

*Refute check.* Flat `ℝ`, `Y = y`: `∫ Φ' = 0`. Without compact support it fails
(`Φ = Y = y` on `ℝ`, integrand `1`).

*Size.* 80–150 lines (cutoff, locality of the Laplacian, trace of the Hessian). -/
def Thm1550ManifoldGreenHessZeroStatement : Prop :=
  ∀ {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (Φ Y : M → ℝ),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ Φ → ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ Y → HasCompactSupport Φ →
    (∀ p, hessTensorAt g Y p = 0) →
    ∫ p, g.inner p (gradientFun g Φ p) (gradientFun g Y p)
      ∂(riemannianVolumeMeasure (𝓡 d) M g) = 0

/-- **Child (8b-1): the slice integral of a test function supported in one chart slice.** In the
setting of leaf 8, let `c` be a regular chart with `s ∈ openTimes c`, and let `Φ` vanish on the
slice off `c(M', s)`, with `Φ ∘ c_s` compactly supported in `M'`, and vanish where `K(x; ·) < ε`.
Then `y ↦ ⟨∇Φ, ∇Y⟩(s, y) / K(x; (s, y))` is `ν_{x;s}`-integrable and its integral is
`∫_{M'} ⟨∇(Φ ∘ c_s), ∇(Y ∘ c_s)⟩_{g'_s} dg'_s`.

TeX: proof of Theorem 15.50 (v), lines 5398–5430 (`dν = K dg` on `ℛ_u`).

*Why true.* `Φ ∘ c_s` is supported in a compact `C ⊆ M'`, so `Φ = 0` on the slice off the
compact (hence closed) `c_s(C)`; there the pairing vanishes (in any chart `Φ` is `0` near the
point; off `ℛ_s` the pairing is junk `0`). On `c_s(M')` the pairing is the chart pairing
(`thm1550LinePairingChartEq`), and `c_s^* ν = K(x; c_s ·) dg'_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`; `c_s` is an open embedding). So the
integral is `∫_{M'} P(q) / k(q) · k(q) dg'_s` with `P` the chart pairing and `k = K ∘ c_s`;
where `k < ε` (an open set, `k` continuous), `Φ ∘ c_s = 0` nearby so `P = 0`, and elsewhere
`P / k · k = P`. The integrand is continuous on the slice (zero off `c_s(C)`, continuous on the
open `c_s(M')`), bounded by `sup |P| / ε`, and `ν` is a probability measure.

*Size.* 150–250 lines. -/
def Thm1550SliceGreenChartStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (a : ℝ) (x : F.SpaceTime) (s : I) (hsx : (s : ℝ) ≤ x.time), (s : ℝ) < x.time →
      a < s → (s : ℝ) < 0 →
    ∀ (Φ Y : F.SpaceTime → ℝ) (ε : ℝ), 0 < ε →
      (∀ y : F.Slice s, F.regularPartHeatKernel x ⟨s, y⟩ < ε → Φ ⟨s, y⟩ = 0) →
      (∀ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes),
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩)))) →
    ∀ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes),
      HasCompactSupport (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) →
      (∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∉
        range (fun q => c.toSpaceTime (q, ⟨s, hc.1⟩)) → Φ ⟨s, y⟩ = 0) →
      Integrable (fun y => thm1550LinePairing F a Φ Y s ⟨s, y⟩ /
          F.regularPartHeatKernel x ⟨s, y⟩) (F.kernel s x.time hsx x.point) ∧
        ∫ y, thm1550LinePairing F a Φ Y s ⟨s, y⟩ / F.regularPartHeatKernel x ⟨s, y⟩
            ∂(F.kernel s x.time hsx x.point) =
          ∫ q, (c.metric s).inner q
              (gradientFun (c.metric s) (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) q)
              (gradientFun (c.metric s) (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩))) q)
            ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s))

/-- **Child (8b-2): a chart partition of a slice test function.** For `a < s < 0` and `Φ`
smooth on every chart slice at time `s`, vanishing on the slice off a compact `Kset ⊆ ℛ`, there
are finitely many regular charts `c_i` with `s ∈ openTimes c_i` and functions `Ψ_i` such that
each `Ψ_i` is smooth on every chart slice at time `s`, vanishes on the slice wherever `Φ` does,
vanishes on the slice off `c_i(M'_i, s)` with `Ψ_i ∘ c_{i,s}` compactly supported, and
`⟨∇Φ, ∇Y⟩ = Σ_i ⟨∇Ψ_i, ∇Y⟩` on the slice.

TeX: proof of Theorem 15.50 (v), lines 5398–5430 (the identity is local on `ℛ_u`).

*Why true.* Cover the compact `Kset ∩ 𝒳_s` by finitely many open chart pieces `c_i(U_i, s)`
with `U_i` relatively compact (every regular point of the slice is `c(p, s)` with
`s ∈ openTimes c`, as in `regularSliceVolumeDensity`). Take a smooth partition of unity `ρ_i` on
the slice near `Kset` subordinate to this cover, smooth in every chart (chart transitions are
diffeomorphisms of the slices, `Compatible`), and put `Ψ_i = ρ_i Φ`. Then `Σ Ψ_i = Φ` on the
slice, each `Ψ_i` vanishes where `Φ` does and off `c_i(closure U_i, s)`, and the pairing is
additive (`gradientFun_add` in the chosen chart, all `Ψ_i` differentiable there).

*Size.* 200–300 lines; split first (cover, chart-smooth partition of unity, additivity). -/
def Thm1550SliceGreenPartitionStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (a : ℝ) (s : I), a < s → (s : ℝ) < 0 →
    ∀ (Φ Y : F.SpaceTime → ℝ) (Kset : Set F.SpaceTime), IsCompact Kset →
      Kset ⊆ F.regularPart →
      (∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∉ Kset → Φ ⟨s, y⟩ = 0) →
      (∀ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes),
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩)))) →
      ∃ (N : ℕ) (Ψ : Fin N → F.SpaceTime → ℝ) (c : Fin N → F.RegularChart)
        (hc : ∀ i, (s : ℝ) ∈ (c i).openTimes),
        (∀ i (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes),
          ContMDiff (𝓡 c'.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Ψ i (c'.toSpaceTime (q, ⟨s, hc'.1⟩)))) ∧
        (∀ i (y : F.Slice s), Φ ⟨s, y⟩ = 0 → Ψ i ⟨s, y⟩ = 0) ∧
        (∀ i, HasCompactSupport (fun q => Ψ i ((c i).toSpaceTime (q, ⟨s, (hc i).1⟩)))) ∧
        (∀ i (y : F.Slice s), (⟨s, y⟩ : F.SpaceTime) ∉
          range (fun q => (c i).toSpaceTime (q, ⟨s, (hc i).1⟩)) → Ψ i ⟨s, y⟩ = 0) ∧
        ∀ y : F.Slice s, thm1550LinePairing F a Φ Y s ⟨s, y⟩ =
          ∑ i, thm1550LinePairing F a (Ψ i) Y s ⟨s, y⟩

/-- **Leaf 8, `Thm1550SliceGreenZeroStatement`, over (8a), (8b-1) and (8b-2).** Split `Φ` by
(8b-2); each piece has slice integral equal to a chart integral (8b-1), which vanishes by (8a);
the pairing is additive, so the integrand is a finite sum of integrable functions. -/
theorem thm1550SliceGreenZero_of_children
    (hA : Thm1550ManifoldGreenHessZeroStatement.{u})
    (hB : Thm1550SliceGreenChartStatement.{u})
    (hP : Thm1550SliceGreenPartitionStatement.{u}) :
    Thm1550SliceGreenZeroStatement.{u} := by
  intro I F hI hIl hcompat a x s hsx hsxl has hs0 Φ Y Kset ε hK hKR hε hΦK hΦε hsm
  obtain ⟨N, Ψ, c, hc, hΨsm, hΨ0, hΨcs, hΨr, hsum⟩ := hP F hI hIl hcompat a s has hs0 Φ Y Kset
    hK hKR hΦK (fun c' hc' => (hsm c' hc').1)
  have hpiece : ∀ i, Integrable (fun y => thm1550LinePairing F a (Ψ i) Y s ⟨s, y⟩ /
        F.regularPartHeatKernel x ⟨s, y⟩) (F.kernel s x.time hsx x.point) ∧
      ∫ y, thm1550LinePairing F a (Ψ i) Y s ⟨s, y⟩ / F.regularPartHeatKernel x ⟨s, y⟩
        ∂(F.kernel s x.time hsx x.point) = 0 := by
    intro i
    obtain ⟨hint, heq⟩ := hB F hI hIl hcompat a x s hsx hsxl has hs0 (Ψ i) Y ε hε
      (fun y hy => hΨ0 i y (hΦε y hy)) (fun c' hc' => ⟨hΨsm i c' hc', (hsm c' hc').2.1⟩)
      (c i) (hc i) (hΨcs i) (hΨr i)
    refine ⟨hint, heq.trans ?_⟩
    exact hA ((c i).metric s) _ _ (hΨsm i (c i) (hc i)) (hsm (c i) (hc i)).2.1 (hΨcs i)
      (hsm (c i) (hc i)).2.2
  have hfun : (fun y => thm1550LinePairing F a Φ Y s ⟨s, y⟩ /
        F.regularPartHeatKernel x ⟨s, y⟩) =
      fun y => ∑ i, thm1550LinePairing F a (Ψ i) Y s ⟨s, y⟩ /
        F.regularPartHeatKernel x ⟨s, y⟩ := by
    funext y
    rw [hsum y, Finset.sum_div]
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ => (hpiece i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hpiece i).1]
  exact Finset.sum_eq_zero fun i _ => (hpiece i).2

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over (8a), (8b-1), (8b-2) and
(b-i-2-P).** -/
theorem thm1550Completeness_of_greenZeroChildren_pointBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hkp : Thm1550LineKernelDerivPointBoundStatement.{u})
    (hA : Thm1550ManifoldGreenHessZeroStatement.{u})
    (hB : Thm1550SliceGreenChartStatement.{u})
    (hP : Thm1550SliceGreenPartitionStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenZero_pointBound hkp (thm1550SliceGreenZero_of_children hA hB hP)

end RicciFlow.Bamler.Structure
