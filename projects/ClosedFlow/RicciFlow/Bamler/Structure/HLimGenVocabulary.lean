/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplitProof
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudo

/-! # hLim general-`n` port, row 1: the chart vocabulary in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7147). Plan `the project notes`, §2 row 1.

Add-only general-`n` siblings of the four chart predicates of
`CentredFlatCoreSplitProof.lean`:

* `CentredChartsRegularGen X n` (sibling of `CentredChartsRegular`): model `ℝⁿ`;
* `FlatWindowConvergesGen X n` (sibling of `FlatWindowConverges`);
* `FlatSliceConvergesGen X n` (sibling of `FlatSliceConverges`);
* `LinearCoordinatesConvergeGen X n k` (sibling of `LinearCoordinatesConverge`): `k`
  coordinates `Y i : Fin k → …` and limit vectors `u : Fin k → ℝⁿ`.

The dimension enters only as the model type `EuclideanSpace ℝ (Fin n)`, so each sibling is
the n=4 body with `Fin 4` replaced by `Fin n` (and `Fin 2` by `Fin k`). The argument order
follows the already `n`-generic `EuclideanChartsConverge X n` and
`SplitCoordinatesConverge X n` (`LemWeakBckwdsPseudo.lean`), which are reused as they are.

Proved here:

* the `_four` bridges: at `n = 4` (and `k = 2`) each sibling is the n=4 predicate
  (`Iff.rfl`);
* `CentredChartsRegularGen.of_euclideanChartsConverge`: the first three clauses of
  `EuclideanChartsConverge`;
* `linearCoordinatesConvergeGen_of_splitCoordinatesConverge`: `SplitCoordinatesConverge` is
  `LinearCoordinatesConvergeGen` with `k = n - 2` and the coordinate vectors `e_{j+2}`.

The n=4 file is unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Chart vocabulary in dimension `n` -/

/-- Centred charts from `ℝⁿ`: open domains containing `0` and exhausting `ℝⁿ`, smooth
injective maps with open image, and `χ i 0 = p i` (the first three clauses of
`EuclideanChartsConverge`). The dimension-four form is `CentredChartsRegular`. -/
def CentredChartsRegularGen (X : ℕ → ClosedUnitRicciSource.{u} E) (n : ℕ)
    (p : ∀ i, (X i).data.M) (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) : Prop :=
  (∀ i, IsOpen (U i) ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U i ∧ χ i 0 = p i) ∧
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i) (U i) ∧
    InjOn (χ i) (U i) ∧ IsOpen (χ i '' U i))

/-- Joint smooth convergence of the pulled-back metrics `g(S i + σ)` to the Euclidean inner
product of `ℝⁿ`, for `σ ∈ [a, b]`, on every compact set, in the time, the point and both
vectors. The dimension-four form is `FlatWindowConverges`. -/
def FlatWindowConvergesGen (X : ℕ → ClosedUnitRicciSource.{u} E) (n : ℕ) (S : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) (a b : ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ q : ℕ,
    MapCPConvergenceOn (Icc a b ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
      (fun i => rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))))
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) => inner ℝ q.2.2.1 q.2.2.2)

/-- Smooth convergence of the time-`S i` metrics to the Euclidean metric of `ℝⁿ`, read on any
pair of vectors of norm at most one. The dimension-four form is `FlatSliceConverges`. -/
def FlatSliceConvergesGen (X : ℕ → ClosedUnitRicciSource.{u} E) (n : ℕ) (S : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ v w : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun z => ((X i).data.S.base.metric (S i)).inner (χ i z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) z w) - inner ℝ v w) x‖ ≤ ε

/-- The time-`S i` coordinates `Y i j` (`j : Fin k`) read in the charts from `ℝⁿ` converge
smoothly on compact sets to the linear functions `z ↦ ⟪u j, z⟫`. The dimension-four form
(`n = 4`, `k = 2`) is `LinearCoordinatesConverge`. -/
def LinearCoordinatesConvergeGen (X : ℕ → ClosedUnitRicciSource.{u} E) (n k : ℕ)
    (S : ℕ → ℝ) (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (Y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (u : Fin k → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j : Fin k,
      ‖iteratedFDeriv ℝ m (fun z => Y i j (S i) (χ i z) - inner ℝ (u j) z) x‖ ≤ ε

/-! ## Bridges to dimension four -/

/-- At `n = 4` the Gen centred charts are `CentredChartsRegular`. -/
theorem centredChartsRegularGen_four {X : ℕ → ClosedUnitRicciSource.{u} E}
    {p : ∀ i, (X i).data.M} {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M} :
    CentredChartsRegularGen X 4 p U χ ↔ CentredChartsRegular X p U χ :=
  Iff.rfl

/-- At `n = 4` the Gen flat window is `FlatWindowConverges`. -/
theorem flatWindowConvergesGen_four {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ}
    {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M} {a b : ℝ} :
    FlatWindowConvergesGen X 4 S χ a b ↔ FlatWindowConverges X S χ a b :=
  Iff.rfl

/-- At `n = 4` the Gen flat slice is `FlatSliceConverges`. -/
theorem flatSliceConvergesGen_four {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ}
    {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M} :
    FlatSliceConvergesGen X 4 S χ ↔ FlatSliceConverges X S χ :=
  Iff.rfl

/-- At `n = 4`, `k = 2` the Gen linear coordinates are `LinearCoordinatesConverge`. -/
theorem linearCoordinatesConvergeGen_four {X : ℕ → ClosedUnitRicciSource.{u} E}
    {S : ℕ → ℝ} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}
    {Y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {u : Fin 2 → EuclideanSpace ℝ (Fin 4)} :
    LinearCoordinatesConvergeGen X 4 2 S χ Y u ↔ LinearCoordinatesConverge X S χ Y u :=
  Iff.rfl

/-! ## Links to the `n`-generic predicates of `Lem_weak_bckwds_pseudo` -/

/-- The first three clauses of `EuclideanChartsConverge` are the centred charts. -/
theorem CentredChartsRegularGen.of_euclideanChartsConverge
    {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ} {T : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : EuclideanChartsConverge X n T p U ψ) : CentredChartsRegularGen X n p U ψ :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- `SplitCoordinatesConverge` is `LinearCoordinatesConvergeGen` with `k = n - 2` and the
limit vectors the coordinate vectors `e_{j+2}` of `ℝⁿ`. -/
theorem linearCoordinatesConvergeGen_iff_splitCoordinatesConverge
    {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ} {T : ℕ → ℝ}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} :
    LinearCoordinatesConvergeGen X n (n - 2) T ψ y
        (fun j => EuclideanSpace.single ⟨j.1 + 2, by omega⟩ 1) ↔
      SplitCoordinatesConverge X n T ψ y := by
  have hin : ∀ (j : Fin (n - 2)) (z : EuclideanSpace ℝ (Fin n)),
      inner ℝ (EuclideanSpace.single (⟨j.1 + 2, by omega⟩ : Fin n) (1 : ℝ)) z =
        z ⟨j.1 + 2, by omega⟩ := by
    intro j z
    simp [EuclideanSpace.inner_single_left]
  unfold LinearCoordinatesConvergeGen SplitCoordinatesConverge
  simp only [hin]

end RicciFlow.Bamler.Structure
