/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTen
import RicciFlow.Bamler.Structure.PickedPoleRadiusAmplification

/-! # The factor-ten improvement from near-vanishing entropy at a large scale

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_improve_rrm_10`
(line 7078) and its proof (lines 7101–7150). The last step of the proof
(line 7150) shows that the pointed Nash entropy at `(x₀, t₀)` tends to zero at
scales `r' ≫ r` along any sequence of the lemma's configurations with `ε → 0`
and `D → ∞`, and then applies Bamler I's entropy ε-regularity. Nothing in that
derivation uses the failure of `r_Rm ≥ 10 r`.

This file proves the frozen `FactorTenImprovementStatement` over one child,
`FactorTenEntropyScaleStatement`: under the lemma's hypotheses, for a given
target `η > 0` and ratio `Λ ≥ 1`, the entropy at scale `Λ r` is `≥ -η` once
`ε` is small and `D` large. The proved ε-regularity bound
`exists_picked_original_radius_bound_of_regular_slab_entropy` then gives the
two-sided radius `10 r` on the supplied regular slab `[t₀ - ε⁻¹ r², t₀ + 100 r²]`.

The child is the limit argument of the source: the split static limit of the
slices `t₀` pointed at the later pole `t₀ + r²/2`, the complete flat fiber
component, the flat `ℝ⁴` component (non-collapsing), pseudolocality, and the
blow-down (`Prop_NN_almost_constant_selfsimilar`, `Lem_weak_bckwds_pseudo`).
By monotonicity of the Nash entropy in the scale, one scale `r' ≥ Λ r` with
entropy `≥ -η` suffices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Child (`Lem_improve_rrm_10`, line 7150: entropy at large scales).** For an
entropy bound `Y`, a target `η > 0` and a ratio `Λ ≥ 1` there are `D` and `εbar`
(with `εbar ≤ 1/100` and `εbar Λ² ≤ 1`, so that the scale `Λ r` lies in the
splitting slab) such that, for `ε ≤ εbar`, under exactly the hypotheses of
`FactorTenImprovementStatement` the pointed Nash entropy of `(q, t)` at scale
`Λ r` is at least `-η`. -/
def FactorTenEntropyScaleStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ Y η Λ : ℝ, 0 < η → 1 ≤ Λ →
  ∃ D εbar : ℝ, 0 < D ∧ 0 < εbar ∧ εbar ≤ 1 / 100 ∧ εbar * Λ ^ 2 ≤ 1 ∧
  ∀ ε ∈ Ioc (0 : ℝ) εbar,
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : Fin 2 → ℝ → X.data.M → ℝ) (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞),
    let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g (y 0) (y 1) w T₀ L,
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : X.data.M // y 0 z.time x = z.first} => y 1 z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ (q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second})
      (r : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
    0 < r → B.det ≠ 0 →
    Icc (splittingStart z.time ε r) (z.time + 100 * r ^ 2) ⊆ X.domain.regular →
    X.kernelStart ≤ splittingStart z.time ε r → z.time + 100 * r ^ 2 ≤ X.time →
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart z.time ε r) (z.time + r ^ 2) ×ˢ univ)) →
    (∀ j, ∀ s ∈ Icc (splittingStart z.time ε r) (z.time + r ^ 2), ∀ x,
      HasDerivWithinAt (fun s => y j s x) (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart z.time ε r) (z.time + r ^ 2)) s) →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart z.time ε r)
      z.time q.1.1 →
    ENNReal.ofReal r ≤ curvatureRadius X.data.S q.1.1 z.time →
    IsStrongSplittingMap X.data.S.base.metric X.kernel z.time ε r q.1.1
      (splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1)) →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel z.time ε r q.1.1 →
    (∀ p : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
      riemannianEDistOf gFiber q p < ENNReal.ofReal (D * r) →
      ENNReal.ofReal (r / 2) ≤ curvatureRadius X.data.S p.1.1 z.time) →
    -η ≤ pointedNashEntropy X.data.S.base.metric X.kernel (z.time - (Λ * r) ^ 2)
      z.time q.1.1

/-- **`Lem_improve_rrm_10`** over the entropy-scale child: near-vanishing entropy
at scale `Λ r` with `10 r < ε₀ Λ r` gives the radius `10 r` by Bamler I's
entropy ε-regularity on the supplied regular slab. -/
theorem factorTenImprovement_of_children
    (hEnt : FactorTenEntropyScaleStatement.{u} E) :
    FactorTenImprovementStatement.{u} E := by
  intro hdim Y
  obtain ⟨ε₀, hε₀, _, hbound⟩ := exists_picked_original_radius_bound_of_regular_slab_entropy
    (E := E) hdim
  set Λ : ℝ := 10 / ε₀ + 1 with hΛdef
  have hΛ1 : 1 ≤ Λ := by
    have : 0 < 10 / ε₀ := by positivity
    linarith
  obtain ⟨D, εbar, hD, hεbar, hεbar100, hεbarΛ, hchild⟩ := hEnt hdim Y ε₀ Λ hε₀ hΛ1
  refine ⟨D, εbar, hD, hεbar, hεbar100, ?_⟩
  intro ε hε X e y w T₀ L g z _ _ gL hhL _ _ gFiber q r B hr hB hreg hstart htime hsmooth
    hheat hN hrad hsplit hstatic hfloor
  have hN' := hchild ε hε X e y w T₀ L z q r B hr hB hreg hstart htime hsmooth hheat hN hrad
    hsplit hstatic hfloor
  have hΛr : 0 < Λ * r := mul_pos (by linarith) hr
  have hεpos : 0 < ε := hε.1
  -- the scale `Λ r` lies in the splitting slab
  have hslab : splittingStart z.time ε r ≤ z.time - (Λ * r) ^ 2 := by
    have hεΛ : ε * Λ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hε.2 (sq_nonneg Λ)).trans hεbarΛ
    have hinv : Λ ^ 2 ≤ ε⁻¹ := by
      calc Λ ^ 2 = (ε * Λ ^ 2) * ε⁻¹ := by field_simp
        _ ≤ 1 * ε⁻¹ := by gcongr
        _ = ε⁻¹ := one_mul _
    simp only [splittingStart]
    nlinarith [sq_nonneg r]
  have hsmall : 10 * r < ε₀ * (Λ * r) := by
    have : ε₀ * Λ = 10 + ε₀ := by rw [hΛdef]; field_simp
    nlinarith
  have hreg' : Icc (z.time - (Λ * r) ^ 2) (z.time + (10 * r) ^ 2) ⊆ X.domain.regular :=
    (Icc_subset_Icc hslab (by nlinarith)).trans hreg
  exact hbound X q.1.1 z.time (Λ * r) (10 * r) hΛr (by positivity) hsmall hreg'
    (by nlinarith [sq_nonneg r]) (hstart.trans hslab) hN'

end RicciFlow.Bamler.Structure
