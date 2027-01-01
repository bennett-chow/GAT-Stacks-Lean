/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartsProof

/-! # Good row points with a common limit are close, over named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430) and `Thm_conv_parab_nbhd` (Theorem 9.58, l.6202); Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGoodPointsCloseStatementGen'_of_children` proves `RowSliceGoodPointsCloseStatementGen'`
(`RowSliceGenChartsProof.lean`) over two children:

* `RowSliceGoodLimitRegularStatementGen'` (existing sibling, Theorem 9.58): the common limit
  `p` of the good points `x` (curvature radius `≥ ρ` along `κ ∘ σ`) is a regular point of `R`;
* `RowSliceRegularPointsCloseStatementGen'` (new, Theorem 9.31(c)): two sequences of row points
  along `κ` and `κ ∘ σ` converging within `C` to the same **regular** point of `R` have row
  distance tending to `0`. No curvature floor is assumed in it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (row points with a common regular limit are close, Bamler II Theorem 9.31(c)),
dimension `n`.** In the row setting, let `x'` be row points along `κ` and `x` row points
along a further subsequence `κ ∘ σ`, at the slices `t (φ ·)`, both converging within `C` to
the same regular point `p ∈ ℛ` of `R`. Then their row distance at the slice tends to `0`.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (l.5430), part (c):
`x_k → x_∞ ∈ ℛ*` within `C` iff `x_k ∈ V_k` for large `k` and `ψ_k⁻¹(x_k) → x_∞`; with
`ℛ* = ℛ` (Bamler III, `Cor_RRstar_RR`, l.5264, used in the paper's sense). Why it is true:
apply (c) along `κ` (and its restriction along `κ ∘ σ`): `ψ_{σ i}⁻¹(x'_{σ i})` and
`ψ_{σ i}⁻¹(x_i)` both converge to `p` in the space-time `ℛ`, at the common time
`t (φ (κ (σ i)))`. On a fixed compact parabolic neighbourhood of `p` in `U_{σ i}`,
`ψ^* g → g^∞` in `C⁰`, so the row distance at that time between the two image points is at
most `2` times the `g^∞`-length of a short coordinate segment between the preimages, which
tends to `0`. -/
def RowSliceRegularPointsCloseStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ σ : ℕ → ℕ, StrictMono σ →
  ∀ (x' : ∀ i, (X (φ (κ i))).data.M) (x : ∀ i, (X (φ (κ (σ i)))).data.M)
    (p : R.flow.SpaceTime), p ∈ R.flow.regularPart →
    RowPointsConvergeWithin C κ (fun i => t (φ (κ i))) x' p →
    RowPointsConvergeWithin C (fun i => κ (σ i)) (fun i => t (φ (κ (σ i)))) x p →
    ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      riemannianEDistOf ((X (φ (κ (σ i)))).data.S.base.metric (t (φ (κ (σ i)))))
        (x' (σ i)) (x i) < ENNReal.ofReal r

/-- **Good row points with a common limit are close, over two children.** The good points
`x` (curvature radius `≥ ρ` along `κ ∘ σ`) have a regular limit `p` (Theorem 9.58, applied
along `κ ∘ σ`), and two sequences with a common regular limit are close (Theorem 9.31(c)). -/
theorem rowSliceGoodPointsCloseStatementGen'_of_children {n k Δ : ℕ}
    (hreg : RowSliceGoodLimitRegularStatementGen'.{u} E n k Δ)
    (hclose : RowSliceRegularPointsCloseStatementGen'.{u} E n k Δ) :
    RowSliceGoodPointsCloseStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA κ hκ σ hσ ρ hρ x' x p _ hx hx'p hxp
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hp : p ∈ R.flow.regularPart :=
    hreg hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
      ha hA (fun i => κ (σ i)) (hκ.comp hσ) ρ hρ x p hx hxp
  exact hclose hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t
    hage a ha hA κ hκ σ hσ x' x p hp hx'p hxp

end RicciFlow.Bamler.Structure
