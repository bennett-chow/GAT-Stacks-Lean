/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGradSqChartAlgebraProof
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient
import DifferentialGeometry.Geometry.Metric.FamilySectionPairing

/-! # (G-2s): `|∇f|²` is `C¹` on the smooth slab of every row (job J481)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level.

Target: (G-2s) `SliceJetGradSqAtomRowC1Statement` (`LimitRowGradSqChartAlgebraProof.lean`).

Proof. On the open slab `(splittingStart T tol 1, T)` of a row:

* the metric family is smooth (`LimitRow.metricFamilySmoothOn_slab`, the restriction of the
  solution's `MetricFamilySmoothOn` to the open slab, which lies in the regular times);
* the kernel potential `f(t, y) = -log K(p, T; y, t) - (n/2) log(4π(T - t))` is jointly `C^∞`
  (`LimitRow.potential_joint_contMDiffOn`: `contMDiffOn_fixed_pole`, `positive`, `log`);
* hence the gradient `∇_{g(t)} f(t, ·)` is a jointly `C^∞` section
  (`MetricFamilySmoothOn.gradient_joint_contMDiffOn`) and `|∇f|²_{g(t)}` is jointly `C^∞`
  (`contMDiffAt_metricFamilySectionPairing`): `LimitRow.gradSq_joint_contMDiffAt`.

The atom is this function at `t = T + u`; joint differentiability at `(σ, x)` and the spatial
`C¹` slice both follow. Consumer: `limitRowGradSqChartAlgebra_of_readChild`, (KJ-g′) over (G-2b)
alone. No hypothesis; no `NashRowStarCover`, `NashRowOriginalRadius*`,
`Box216BridgeTransport`, CurvBall hypothesis or `hessTensorAt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- **The row metric family is smooth on the open slab** `(splittingStart T tol 1, T)`: the
restriction of the solution's `MetricFamilySmoothOn` (the slab lies in the regular times). -/
theorem metricFamilySmoothOn_slab (Z : LimitRow.{u} E Y) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T) :
    MetricFamilySmoothOn (I := 𝓘(ℝ, E)) (M := Z.M)
      (RealTimeInterval.openInterval (splittingStart Z.T Z.tolerance 1) Z.T t₀ ht₀)
      Z.S.base.metric := by
  have hS := Z.isSolutionOn.smoothMetric
  simp only [SolutionOn.family_metric] at hS
  have hreg : Ioo (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.regular := Z.regularSlab
  have hcar : Ioo (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.carrier :=
    hreg.trans Z.D.regular_subset
  exact
    { coeff := fun x X X' => (hS.coeff x X X').mono hreg
      coeff_cont := fun x X X' => (hS.coeff_cont x X X').mono hcar
      metricTensor_cont := hS.metricTensor_cont.mono hcar
      frameCompSmooth := by
        intro _ _ frame _ hu i j
        exact (hS.frameCompSmooth frame hu i j).mono (prod_mono hreg subset_rfl) }

/-- **The kernel potential is jointly `C^∞` on the open slab**:
`(t, y) ↦ -log K(p, T; y, t) - (n/2) log(4π(T - t))`. -/
theorem potential_joint_contMDiffOn (Z : LimitRow.{u} E Y) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Z.M => kernelPotential Z.S.base.metric Z.K q.1 Z.T Z.p q.2)
      (Ioo (splittingStart Z.T Z.tolerance 1) Z.T ×ˢ univ) := by
  have hK := Z.heatKernel
  have hKs := hK.smooth.contMDiffOn_fixed_pole le_rfl Z.p
  intro q hq
  have hpos : 0 < Z.K Z.p Z.T q.2 q.1 :=
    hK.positive q.1 Z.T hq.1.1.le hq.1.2 le_rfl Z.p q.2
  have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Z.M => Z.K Z.p Z.T q.2 q.1)
      (Ioo (splittingStart Z.T Z.tolerance 1) Z.T ×ˢ univ) q :=
    (hKs q ⟨Ioo_subset_Ico_self hq.1, trivial⟩).mono (prod_mono Ioo_subset_Ico_self subset_rfl)
  have hlog := ContDiffAt.comp_contMDiffWithinAt
    (f := fun q : ℝ × Z.M => Z.K Z.p Z.T q.2 q.1) (x := q) (Real.contDiffAt_log.mpr hpos.ne') h1
  have hT : 0 < 4 * Real.pi * (Z.T - q.1) := by
    have := hq.1.2
    have : 0 < Z.T - q.1 := by linarith
    positivity
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log (4 * Real.pi * (Z.T - t))) q.1 :=
    (Real.contDiffAt_log.mpr hT.ne').comp q.1
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
  have hlin' : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Z.M => Real.log (4 * Real.pi * (Z.T - q.1)))
      (Ioo (splittingStart Z.T Z.tolerance 1) Z.T ×ˢ univ) q :=
    (hlin.contMDiffAt.comp q contMDiffAt_fst).contMDiffWithinAt
  exact hlog.neg.sub (contMDiffWithinAt_const.mul hlin')

/-- **`|∇f|²` is jointly `C^∞` on the open slab**: `(t, y) ↦ |∇_{g(t)} f(t, ·)|²_{g(t)}(y)`,
`f` the kernel potential of the pole. -/
theorem gradSq_joint_contMDiffAt (Z : LimitRow.{u} E Y) {t : ℝ}
    (ht : t ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T) (x : Z.M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Z.M => normGradSqFun (Z.S.base.metric q.1)
        (kernelPotential Z.S.base.metric Z.K q.1 Z.T Z.p) q.2) (t, x) := by
  have hG := Z.metricFamilySmoothOn_slab ht
  have hgrad := hG.gradient_joint_contMDiffOn Z.potential_joint_contMDiffOn
  have hreg : (RealTimeInterval.openInterval (splittingStart Z.T Z.tolerance 1) Z.T t
      ht).regular ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hW := hgrad.contMDiffAt (x := (t, x)) (prod_mem_nhds hreg univ_mem)
  exact Geometry.contMDiffAt_metricFamilySectionPairing hG contMDiffAt_fst contMDiffAt_snd hreg
    hW hW

end LimitRow

/-- **(G-2s) holds: `|∇f|²` is `C¹` on the smooth slab of every row.** At a slab time
`σ ∈ (shiftStart, 0)`, `T + σ` lies in the open slab, where `(t, y) ↦ |∇f|²_{g(t)}(y)` is jointly
`C^∞` (`LimitRow.gradSq_joint_contMDiffAt`); compose with `(u, y) ↦ (T + u, y)`. -/
theorem sliceJetGradSqAtomRowC1 : SliceJetGradSqAtomRowC1Statement.{u} E := by
  intro Y Z₀ σ hσ1 hσ0
  have ht : Z₀.T + σ ∈ Ioo (splittingStart Z₀.T Z₀.tolerance 1) Z₀.T := by
    rw [LimitRow.shiftStart_eq] at hσ1
    constructor <;> linarith
  have hJ : ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ × Z₀.M => sliceJetGradSqAtom Y Z₀ s.2 s.1) (σ, x) := by
    intro x
    have h := Z₀.gradSq_joint_contMDiffAt ht x
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun s : ℝ × Z₀.M => (Z₀.T + s.1, s.2)) (σ, x) :=
      ((contMDiffAt_const (c := Z₀.T)).add contMDiffAt_fst).prodMk contMDiffAt_snd
    exact h.comp (σ, x) hmap
  refine ⟨fun x => (hJ x).mdifferentiableAt (by simp), fun x => ?_⟩
  exact ((hJ x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)

/-- **(KJ-g′) over (G-2b) alone**: (G-1) and (G-2s) are proved. -/
theorem limitRowGradSqChartAlgebra_of_readChild
    (hb : LimitRowGradSqChartReadC1Statement.{u} E) :
    LimitRowGradSqChartAlgebraStatement.{u} E :=
  limitRowGradSqChartAlgebra_of_gradSqChildren sliceJetGradSqAtomRowC1 hb

end RicciFlow.Bamler.Structure
