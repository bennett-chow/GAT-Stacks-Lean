/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreProof

/-! # hLim general-`n` port, row 19: the flat model `ℝⁿ = ℝ^{n-(n-2)} × ℝ^{n-2}`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX line 7146: the limit component is the constant flow on flat space). Plan
`the project notes`, §2 row 19.

Add-only general-`n` siblings of `flatCoordinate`, `FlatFourModel` and
`FlatFourModelStatement` (`CentredFlatCoreProof.lean`):

* `flatCoordinateGen n ι a = ι · ⟨a + 2⟩` for `a : Fin (n - 2)`, the last `n - 2` coordinates,
  as in `SplitCoordinatesConverge X n` and `linearCoordinatesConvergeGen_iff_…`;
* `FlatModelGen n`: flat `ℝⁿ` in the universe `u`, splitting off `ℝ^{n-2}` along the last
  `n - 2` coordinates, with fiber factor `ℝ^{n-(n-2)}`. The `local_split` field is the field
  of the row-20 structures with `k := n - 2` (fiber `Fin (n - k)`, split `Fin k`).

The number of split coordinates is fixed to `n - 2` (codimension two): the coordinate index
`⟨a + 2⟩` used by every Gen consumer is not definitionally `⟨(n - k) + a⟩` for a variable `k`.

The `_four` bridges: `FlatModelGen.{u} 4` and `FlatFourModel.{u}` have the same fields up to
`4 - 2 = 2` and `4 - (4 - 2) = 4 - 2` (by evaluation), so the conversions copy the fields.
The proof of `FlatModelGenStatement n` for every `n` is in `HLimGenFlatModelProof.lean`.
The n=4 files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- The last `n - 2` coordinates of a map to `ℝⁿ`: `a ↦ ι · ⟨a + 2⟩`. The dimension-four form
is `flatCoordinate`. -/
def flatCoordinateGen (n : ℕ) {N : Type*} (ι : N → EuclideanSpace ℝ (Fin n)) :
    Fin (n - 2) → N → ℝ :=
  fun a x => ι x ⟨a.1 + 2, by omega⟩

/-- **Flat `ℝⁿ` in the universe `u`**, with a smooth map `ι` to `ℝⁿ` inverting every chart,
the Euclidean metric in every chart, and the geometric facts used for the fiber limit, with
splitting coordinates the last `n - 2` coordinates of `ι`: Ricci flatness, the local
isometric splitting `ℝ^{n-(n-2)} × ℝ^{n-2}`, completeness of every fiber component and the
curvature floor. The dimension-four form is `FlatFourModel`. -/
structure FlatModelGen (n : ℕ) where
  /-- The carrier. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) carrier]
  [smooth : IsManifold (𝓡 n) ∞ carrier]
  [t2 : T2Space carrier]
  [sigmaCompact : SigmaCompactSpace carrier]
  /-- The metric. -/
  metric : SmoothRiemannianMetric (𝓡 n) carrier
  /-- The identification with `ℝⁿ`. -/
  toEuclidean : carrier → EuclideanSpace ℝ (Fin n)
  /-- It is smooth. -/
  toEuclidean_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ toEuclidean
  /-- A point over the origin. -/
  origin : carrier
  /-- It lies over the origin. -/
  origin_spec : toEuclidean origin = 0
  /-- `ι` inverts every chart. -/
  atlas_symm : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) carrier, ∀ z, toEuclidean (c.symm z) = z
  /-- The metric is Euclidean in every chart. -/
  metric_coord : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) carrier,
    limitMetricCoord metric c =
      fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => inner ℝ q.2.2.1 q.2.2.2
  /-- Ricci flatness. -/
  ricci_flat : ∀ x : carrier, metricRicciAt metric x = 0
  /-- Local isometric splitting off `ℝ^{n-2}` along the last `n - 2` coordinates. -/
  local_split : ∀ x : carrier, ∃ V : Set (EuclideanSpace ℝ (Fin (n - (n - 2))) ×
      EuclideanSpace ℝ (Fin (n - 2))), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)) → carrier,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
        (𝓡 n) ∞ ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n)
          ψ z)) ∧
      (∀ z ∈ V, ∀ a, flatCoordinateGen n toEuclidean a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)),
        metric.inner (ψ z)
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z (0, v.2))
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z (v.1, 0))
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (n - (n - 2))),
        metric.inner (ψ z)
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z (v, 0))
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z' (v, 0))
            (mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (n - 2))) × EuclideanSpace ℝ (Fin (n - 2)))
              (𝓡 n) ψ z' (w, 0)))
  /-- Every fiber component is complete for the Riemannian distance. -/
  fiber_complete : ∀ b : carrier, ∀ x : ℕ → carrier,
    (∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, flatCoordinateGen n toEuclidean a z = flatCoordinateGen n toEuclidean a b} b) →
    (∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf metric (x i) (x j) < ENNReal.ofReal η) →
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, flatCoordinateGen n toEuclidean a z = flatCoordinateGen n toEuclidean a b} b,
      Tendsto x atTop (𝓝 xlim)
  /-- The curvature floor along every fiber component. -/
  fiber_curvature : ∀ b : carrier, ∀ x ∈ connectedComponentIn
      {z | ∀ a, flatCoordinateGen n toEuclidean a z = flatCoordinateGen n toEuclidean a b} b,
    ∀ z, riemannianEDistOf metric x z < ENNReal.ofReal (1 / 2) →
      Real.sqrt (normSq0S metric z 4 (metricRm04At metric z)) ≤ 4

attribute [instance] FlatModelGen.topology FlatModelGen.charts FlatModelGen.smooth
  FlatModelGen.t2 FlatModelGen.sigmaCompact

/-- **Flat `ℝⁿ` in every universe** (TeX line 7146). The dimension-four form is
`FlatFourModelStatement`. -/
def FlatModelGenStatement (n : ℕ) : Prop := Nonempty (FlatModelGen.{u} n)

/-! ## Bridges to dimension four -/

/-- At `n = 4` the Gen coordinates are `flatCoordinate`. -/
theorem flatCoordinateGen_four {N : Type*} (ι : N → EuclideanSpace ℝ (Fin 4)) :
    flatCoordinateGen 4 ι = flatCoordinate ι :=
  rfl

/-- A Gen model in dimension four is a `FlatFourModel` (the same fields). -/
def FlatModelGen.toFour (G : FlatModelGen.{u} 4) : FlatFourModel.{u} where
  carrier := G.carrier
  topology := G.topology
  charts := G.charts
  smooth := G.smooth
  t2 := G.t2
  sigmaCompact := G.sigmaCompact
  metric := G.metric
  toEuclidean := G.toEuclidean
  toEuclidean_smooth := G.toEuclidean_smooth
  origin := G.origin
  origin_spec := G.origin_spec
  atlas_symm := G.atlas_symm
  metric_coord := G.metric_coord
  ricci_flat := G.ricci_flat
  local_split := G.local_split
  fiber_complete := G.fiber_complete
  fiber_curvature := G.fiber_curvature

/-- A `FlatFourModel` is a Gen model in dimension four (the same fields). -/
def FlatFourModel.toGen (F : FlatFourModel.{u}) : FlatModelGen.{u} 4 where
  carrier := F.carrier
  topology := F.topology
  charts := F.charts
  smooth := F.smooth
  t2 := F.t2
  sigmaCompact := F.sigmaCompact
  metric := F.metric
  toEuclidean := F.toEuclidean
  toEuclidean_smooth := F.toEuclidean_smooth
  origin := F.origin
  origin_spec := F.origin_spec
  atlas_symm := F.atlas_symm
  metric_coord := F.metric_coord
  ricci_flat := F.ricci_flat
  local_split := F.local_split
  fiber_complete := F.fiber_complete
  fiber_curvature := F.fiber_curvature

/-- At `n = 4` the Gen flat-model statement is `FlatFourModelStatement`. -/
theorem flatModelGenStatement_four : FlatModelGenStatement.{u} 4 ↔ FlatFourModelStatement.{u} :=
  ⟨fun ⟨G⟩ => ⟨G.toFour⟩, fun ⟨F⟩ => ⟨F.toGen⟩⟩

end RicciFlow.Bamler.Structure
