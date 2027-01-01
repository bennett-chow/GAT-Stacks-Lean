/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities

/-! # Time-window convergence and the radial limit identities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). The three children
`RadialHessianLimitStatement`, `RadialEnergyTestStatement` and
`RadialPairingTestStatement` of `ConeLimitRadialIdentities.lean` are closed here over
two named children:

* `RadialWindowConvergenceStatement` (compactness): around every compact set `K` of
  every chart of a static split limit there is an open neighbourhood `U ⊇ K`, a time
  window `(-η, η)` with `η ≤ 1/2` and a further subsequence along which the pulled back
  row metrics converge in every `C^p` on `[-η, η] × K'` (`K' ⊆ U` compact), and the
  pulled back conjugate kernel potentials `f_i(t_i + σ)` and splitting coordinates
  `y_i(t_i + σ)` converge in `C^∞` on compacts of `(-η, η) × U` to jointly smooth limits
  that equal `f∞` and `y∞` at `σ = 0`. (The conjugate density `(4πτ)^{-2} e^{-f}` is a
  function of the potential.) This is the interior parabolic regularity step: the
  conjugate heat equation with mass `≤ 1`, the mean value inequality, interior
  estimates, Poincaré for the coordinates, and Arzelà–Ascoli.
* `RadialWindowTransferStatement` (limit passage): on every such window the limit
  radial potential `q∞(σ) = 4(τ∞ - σ)(f∞(σ) - W∞) - |y∞(σ)|²` satisfies the Hessian,
  energy and pairing identities. These are the limits of the row bounds
  `IsStrongSplittingMap.almostRadial_hessian_energy_small`,
  `IsStrongSplittingMap.almostRadial_energy_defect_small` and
  `IsStrongSplittingMap.almostRadial_pairing_l1_small`, whose bands contain the window
  for small `ε`, using the positive limit density and continuity of the defects.

The closure evaluates the window at `σ = 0` around the singleton of a chart point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A time window of smooth convergence around a compact set `K` of a chart `c` of a
static split limit, along a further subsequence: row metrics, conjugate kernel
potentials and splitting coordinates at the times `t i + σ`, pulled back by the
limit charts. -/
structure RadialWindow {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4)))
    (K : Set (EuclideanSpace ℝ (Fin 4))) where
  /-- The further subsequence (of `L.subsequence`). -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The half width `η` of the time window. -/
  width : ℝ
  /-- The window is nondegenerate. -/
  width_pos : 0 < width
  /-- The window stays well inside the slab before the poles. -/
  width_le : width ≤ 1 / 2
  /-- The open chart neighbourhood `U` of `K`. -/
  nbhd : Set (EuclideanSpace ℝ (Fin 4))
  /-- The neighbourhood is open. -/
  nbhd_open : IsOpen nbhd
  /-- It contains `K`. -/
  subset_nbhd : K ⊆ nbhd
  /-- It lies in the chart target. -/
  nbhd_subset : nbhd ⊆ c.target
  /-- The limit potentials `f∞(σ)`. -/
  potential : ℝ → L.Limit → ℝ
  /-- The limit coordinates `y∞(σ)`. -/
  coordinate : Fin k → ℝ → L.Limit → ℝ
  /-- At `σ = 0` the potential is the slice potential. -/
  potential_zero : potential 0 = L.potential
  /-- At `σ = 0` the coordinates are the slice coordinates. -/
  coordinate_zero : ∀ a, coordinate a 0 = L.coordinate a
  /-- Joint smoothness of the limit potentials in the chart. -/
  potential_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => potential p.1 (c.symm p.2))
    (Ioo (-width) width ×ˢ nbhd)
  /-- Joint smoothness of the limit coordinates in the chart. -/
  coordinate_smooth : ∀ a, ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => coordinate a p.1 (c.symm p.2))
    (Ioo (-width) width ×ˢ nbhd)
  /-- The pulled back row metrics converge to the static limit metric on the window. -/
  metric_converges : ∀ K' ⊆ nbhd, IsCompact K' → ∀ p : ℕ,
    MapCPConvergenceOn
      (Icc (-width) width ×ˢ (K' ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
      (fun i => rowMetricCoord (X (L.subsequence (subsequence i))).data.S.base.metric
        (t (L.subsequence (subsequence i))) (L.chart (subsequence i)) c)
      (limitMetricCoord L.metric c)
  /-- Smooth convergence of the conjugate kernel potentials on the window. -/
  potential_converges : MapCInfConvergenceOnCompacts (Ioo (-width) width ×ˢ nbhd)
    (fun i (p : ℝ × EuclideanSpace ℝ (Fin 4)) =>
      kernelPotential (X (L.subsequence (subsequence i))).data.S.base.metric
        (X (L.subsequence (subsequence i))).kernel (t (L.subsequence (subsequence i)) + p.1)
        (X (L.subsequence (subsequence i))).time
        (X (L.subsequence (subsequence i))).data.basepoint
        (L.chart (subsequence i) (c.symm p.2)))
    (fun p => potential p.1 (c.symm p.2))
  /-- Smooth convergence of the splitting coordinates on the window. -/
  coordinate_converges : ∀ a : Fin k, MapCInfConvergenceOnCompacts
    (Ioo (-width) width ×ˢ nbhd)
    (fun i (p : ℝ × EuclideanSpace ℝ (Fin 4)) =>
      y (L.subsequence (subsequence i)) a (t (L.subsequence (subsequence i)) + p.1)
        (L.chart (subsequence i) (c.symm p.2)))
    (fun p => coordinate a p.1 (c.symm p.2))

namespace RadialWindow
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
  {K : Set (EuclideanSpace ℝ (Fin 4))}

/-- The limit almost radial potential `q∞(σ) = 4(τ∞ - σ)(f∞(σ) - W∞) - |y∞(σ)|²`. -/
def radialPotential (R : RadialWindow L c K) (σ : ℝ) (x : L.Limit) : ℝ :=
  4 * (L.age - σ) * (R.potential σ x - L.entropy) - ∑ a : Fin k, R.coordinate a σ x ^ 2

/-- At `σ = 0` the window radial potential is the slice radial potential. -/
theorem radialPotential_zero (R : RadialWindow L c K) :
    R.radialPotential 0 = L.radialPotential := by
  funext x
  simp only [radialPotential, SplitStaticLimit.radialPotential, sub_zero, R.potential_zero,
    R.coordinate_zero]

end RadialWindow

/-- **Child (time-window convergence).** Around every compact set of every chart of a
static split limit of the rows there is a time window of smooth convergence. -/
def RadialWindowConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → K ⊆ c.target →
    Nonempty (RadialWindow L c K)

/-- **Child (row-bound transfer).** On every window of smooth convergence the limit
radial potential satisfies the Hessian, energy and pairing identities: the limits of
the row bounds, whose splitting bands contain the window for small `ε`. -/
def RadialWindowTransferStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin 4))) (R : RadialWindow L c K),
  ∀ σ ∈ Ioo (-R.width) R.width, ∀ z ∈ R.nbhd,
    hessTensorAt L.metric (R.radialPotential σ) (c.symm z) =
        (2 : ℝ) • (metricTensor0S L.metric (c.symm z) - ∑ a : Fin k,
          (differential1FormFun (I := 𝓡 4) (R.coordinate a σ) (c.symm z)).product
            (differential1FormFun (I := 𝓡 4) (R.coordinate a σ) (c.symm z))) ∧
      normGradSqFun L.metric (R.radialPotential σ) (c.symm z) =
        4 * R.radialPotential σ (c.symm z) ∧
      ∀ a : Fin k, L.metric.inner (c.symm z) (gradFun L.metric (R.radialPotential σ) (c.symm z))
        (gradFun L.metric (R.coordinate a σ) (c.symm z)) = 0

/-- The three slice identities at every point, from the two window children. -/
theorem radialSliceIdentities_of_window {k : ℕ}
    (hW : RadialWindowConvergenceStatement.{u} E k)
    (hT : RadialWindowTransferStatement.{u} E k) (hdim : Module.finrank ℝ E = 4)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (x : L.Limit) :
    hessTensorAt L.metric L.radialPotential x =
        (2 : ℝ) • (metricTensor0S L.metric x - ∑ a : Fin k,
          (differential1FormFun (I := 𝓡 4) (L.coordinate a) x).product
            (differential1FormFun (I := 𝓡 4) (L.coordinate a) x)) ∧
      normGradSqFun L.metric L.radialPotential x = 4 * L.radialPotential x ∧
      ∀ a : Fin k, L.metric.inner x (gradFun L.metric L.radialPotential x)
        (gradFun L.metric (L.coordinate a) x) = 0 := by
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit := chart_mem_atlas _ x
  have hxs : x ∈ c.source := mem_chart_source _ x
  have hx : c x ∈ c.target := c.map_source hxs
  obtain ⟨R⟩ := hW hdim A X δ y hrows hself t hage L c hc {c x} isCompact_singleton
    (singleton_subset_iff.mpr hx)
  have hz : c x ∈ R.nbhd := R.subset_nbhd rfl
  have h0 : (0 : ℝ) ∈ Ioo (-R.width) R.width := ⟨by linarith [R.width_pos], R.width_pos⟩
  have h := hT hdim A X δ y hrows hself t hage L c hc {c x} R 0 h0 (c x) hz
  rw [c.left_inv hxs, R.radialPotential_zero] at h
  simp only [R.coordinate_zero] at h
  exact h

/-- **Hessian identity**, closed over the two window children. -/
theorem radialHessianLimit_of_children {k : ℕ}
    (hW : RadialWindowConvergenceStatement.{u} E k)
    (hT : RadialWindowTransferStatement.{u} E k) :
    RadialHessianLimitStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L x
  exact (radialSliceIdentities_of_window hW hT hdim hrows hself hage L x).1

/-- **Energy identity, integral form**, closed over the two window children. -/
theorem radialEnergyTest_of_children {k : ℕ}
    (hW : RadialWindowConvergenceStatement.{u} E k)
    (hT : RadialWindowTransferStatement.{u} E k) :
    RadialEnergyTestStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L h _ _
  have hpt (x : L.Limit) :
      h x * |normGradSqFun L.metric L.radialPotential x - 4 * L.radialPotential x| = 0 := by
    rw [(radialSliceIdentities_of_window hW hT hdim hrows hself hage L x).2.1, sub_self,
      abs_zero, mul_zero]
  simp only [hpt, integral_zero]

/-- **Pairing identity, integral form**, closed over the two window children. -/
theorem radialPairingTest_of_children {k : ℕ}
    (hW : RadialWindowConvergenceStatement.{u} E k)
    (hT : RadialWindowTransferStatement.{u} E k) :
    RadialPairingTestStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L a h _ _
  have hpt (x : L.Limit) :
      h x * |L.metric.inner x (gradFun L.metric L.radialPotential x)
        (gradFun L.metric (L.coordinate a) x)| = 0 := by
    rw [(radialSliceIdentities_of_window hW hT hdim hrows hself hage L x).2.2 a, abs_zero,
      mul_zero]
  simp only [hpt, integral_zero]

end RicciFlow.Bamler.Structure
