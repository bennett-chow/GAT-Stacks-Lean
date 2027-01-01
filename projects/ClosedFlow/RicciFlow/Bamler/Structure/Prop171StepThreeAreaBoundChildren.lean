/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeChildren
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoCone

/-! # Children of the cone-link area bound `ConeLinkThreeAreaBoundStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_reg_codim_4`, lines
6038–6043 (`vol N = e^{W∞} vol S²`; only `≤` is needed). The frozen
`ConeLinkThreeAreaBoundStatement` (`Prop171StepThreeChildren.lean`) is closed by
`coneLinkThreeAreaBound_of_children` over:

* (a) `ConeLinkThreeConeMassStatement`: the Gaussian cone measure of the cone limit has mass
  `≤ 1` on `{r > 0}`. **Proved here** (`coneLinkThreeConeMass_proved`) from the existing
  `SplitConeLimitGen.coneMass_le_one` (`LemWeakBckwdsPseudoCone.lean`), so the bound rests on
  (b) alone: `coneLinkThreeAreaBound_of_gaussianArea`.
* (b) `ConeLinkThreeGaussianAreaStatement` (generic measure theory): for a `2`-dimensional
  link and `k = n - 3`, mass `≤ 1` gives `μ(N) ≤ 4π e^{W}`.

## Refutation pass

* (a) is a theorem (above). The frozen slab hypothesis has `t i < time`; the lemma needs `≤`.
* (b): by Tonelli the mass is `μ(N) e^{-W} (4πτ)^{-n/2} · (4πτ)^{(n-3)/2} · τ √(4τ) √π
  = μ(N) e^{-W} / (4π)` (the radial moment is `integral_Ioi_sq_mul_exp_neg_div`, the
  `ℝ^{n-3}` factor `lintegral_exp_neg_div_sq_norm_euclidean`). So (b) is an identity read
  one way. Edge cases: `μ(N) = ⊤` makes the mass `⊤`, so the hypothesis fails; `μ = 0` is
  trivial. Equality case: flat `ℝⁿ`, `N = S²`, `W = 0`, `4π = 4π`. `τ > 0` is needed (at
  `τ ≤ 0` the Gaussian factor is not integrable) and is supplied by `S.age_pos`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The children -/

/-- **Child (a): the cone mass is at most one** (`RF-30-arxiv-2.tex` lines 6038–6043; the row
conjugate measures are probability measures on the kernel slabs). For a cone limit with a
`2`-dimensional link and `n - 3` split coordinates, at slices inside the kernel slabs, the
Gaussian cone measure on `{r > 0}` has mass `≤ 1`.

*Route.* `SplitConeLimitGen.coneMass_le_one` (proved): the compact-test limit of probability
measures (`measure_univ_le_of_tendsto_compact_tests`), moved to the cone by `S.cone_measure`.
Proved below (`coneLinkThreeConeMass_proved`).

*Refute verdict.* True (a theorem). -/
def ConeLinkThreeConeMassStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (X : ℕ → ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)))
    (y : ∀ i, Fin (n - 3) → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ)
    (S : SplitConeLimitGen n (n - 3) 2 X y t),
    (∀ i, (X i).kernelStart ≤ t i ∧ t i < (X i).time) →
    letI : MeasurableSpace S.Link := borel S.Link
    (((riemannianVolumeMeasure (𝓡 2) S.Link S.linkMetric).prod
        (volume.prod volume)).withDensity
          (fun p => ENNReal.ofReal
            (splitConeDensityGen n 2 (n - 3) S.entropy S.age p.2.1 p.2.2))).restrict
            {p | 0 < p.2.1} univ ≤ 1

/-- **Child (b, generic): the Gaussian half.** On `Z × ℝ × ℝ^{n-3}`, `n ≥ 3`, if the Gaussian
cone density `max r 0 ² (4πτ)^{-n/2} e^{-W-(r²+|y|²)/(4τ)}` of `μ` has mass `≤ 1` on `{r > 0}`,
then `μ(Z) ≤ 4π e^{W}`.

*Route.* As `lintegral_splitConeDensityGen_one` (`LemWeakBckwdsPseudoCone.lean`) with the
radial factor `max r 0 ^ 2`: factor the density as `c · F(r) · G(y)`, Tonelli
(`lintegral_prod_mul` twice), the radial moment `∫_0^∞ r² e^{-r²/(4τ)} = τ √(4τ) √π`
(`integral_Ioi_sq_mul_exp_neg_div`, converted to a lintegral by
`ofReal_integral_eq_lintegral_ofReal` on `Ioi 0`), the axial factor
`lintegral_exp_neg_div_sq_norm_euclidean (n - 3)`, and
`(4πτ)^{-n/2} (4πτ)^{(n-3)/2} = (4πτ)^{-3/2}` (`Real.rpow_add`, `n = (n - 3) + 3`). The mass is
`μ(Z) e^{-W} / (4π)`; then the arithmetic of `linkVolume_le`. Size: 120–180.

*Refute verdict.* True; see the module docstring (an identity read one way; the `⊤` and `0`
cases; equality on flat `ℝⁿ`). -/
def ConeLinkThreeGaussianAreaStatement : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] (μ : Measure Z) [SFinite μ] (n : ℕ), 3 ≤ n →
    ∀ (W : ℝ) {τ : ℝ}, 0 < τ →
    ((μ.prod (volume.prod volume)).withDensity
        fun p : Z × ℝ × EuclideanSpace ℝ (Fin (n - 3)) =>
          ENNReal.ofReal (splitConeDensityGen n 2 (n - 3) W τ p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1} univ ≤ 1 →
    μ univ ≤ ENNReal.ofReal (Real.exp W * (4 * Real.pi))

/-! ## Child (a) is proved -/

/-- **Child (a)** from `SplitConeLimitGen.coneMass_le_one`. -/
theorem coneLinkThreeConeMass_proved : ConeLinkThreeConeMassStatement.{u} := by
  intro n _ X y t S hslab
  exact S.coneMass_le_one (Eventually.of_forall fun i => ⟨(hslab i).1, (hslab i).2.le⟩)

/-! ## The assembly -/

/-- **`ConeLinkThreeAreaBoundStatement` over (a) and (b).** The link volume is finite (compact
link), so (b) applies with `τ = S.age > 0`. -/
theorem coneLinkThreeAreaBound_of_children
    (ha : ConeLinkThreeConeMassStatement.{u})
    (hb : ConeLinkThreeGaussianAreaStatement.{u}) :
    ConeLinkThreeAreaBoundStatement.{u} := by
  intro n hn X y t S hslab
  let : MeasurableSpace S.Link := borel S.Link
  have : BorelSpace S.Link := ⟨rfl⟩
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := 𝓡 2) (M := S.Link) S.linkMetric
  exact hb S.Link (riemannianVolumeMeasure (𝓡 2) S.Link S.linkMetric) n hn S.entropy S.age_pos
    (ha n hn X y t S hslab)

/-- **`ConeLinkThreeAreaBoundStatement` over the Gaussian half (b) alone.** -/
theorem coneLinkThreeAreaBound_of_gaussianArea
    (hb : ConeLinkThreeGaussianAreaStatement.{u}) :
    ConeLinkThreeAreaBoundStatement.{u} :=
  coneLinkThreeAreaBound_of_children coneLinkThreeConeMass_proved hb

end RicciFlow.Bamler.Structure
