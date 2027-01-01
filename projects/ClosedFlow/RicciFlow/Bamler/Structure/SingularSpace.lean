import RicciFlow.Topology.MetricSpace.LengthSpace
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-!
# Singular spaces (Bamler III, Definition 2.15)

Source: Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv v2
(`RF-30-arxiv-2.tex`, l.683-705; the definition is unlabelled).

Let `(X, d)` be a metric space and `n ≥ 0`. A point `x ∈ X` is **regular** if there are an
`n`-dimensional Riemannian manifold `(M, g)` and a local isometry `φ : (M, d_g) → (X, d)` with
`x ∈ φ(M)`. The **regular part** `R_X` is the set of regular points; it is open and carries a
natural Riemannian structure `(R_X, g_X)` for which the inclusion `(R_X, d_{g_X}) → (X, d)` is a
local isometry. `(X, d)` is a **singular space of dimension `n`** if

1. `(X, d)` is a complete metric length space;
2. `R_X` is dense in `X`;
3. the restriction of `d` to `R_X` is the length metric `d_{g_X}`;
4. for every compact `K ⊆ X` and `D < ∞` there are `0 < κ₁ < κ₂ < ∞` with
   `κ₁ r^n < |B(x, r) ∩ R_X|_{g_X} < κ₂ r^n` for all `x ∈ K`, `0 < r < D`.

## Representation

The dimension is that of the model space `E` (`n = finrank ℝ E`), as for the rows
`ClosedPointedRicciSequence E` of the `𝔽`-limits. The regular part is given as data: a smooth
`E`-manifold `R` with a smooth Riemannian metric `g` and a map `ι : R → X`. The predicate
`SingularSpaceStructure E X R g ι` says that `ι` is an open embedding (the source's "`R_X` is
open"), that its range is exactly the set of regular points (`regular_subset_range`; the reverse
inclusion holds because `ι` is itself a local isometry), and clauses 1-4. For a time slice of an
`𝔽`-limit one takes `R` the regular part of the slice (a subtype) and `ι = Subtype.val`; for a
model `R = X`, `ι = id`. `IsSingularSpace E X` is the property of `(X, d)` alone.

The natural structure `g_X` is unique (a distance-preserving local homeomorphism between
Riemannian manifolds is a smooth isometry, Myers-Steenrod), so any data satisfying the predicate
is isometric to the source's `(R_X, g_X)`; the predicate does not depend on that choice.

## Refutation pass (by hand)

* **Non-vacuity.** `isSingularSpace_self` proves that every finite-dimensional real inner
  product space `E` (Euclidean `ℝⁿ`, with `R = E`) is a singular space of dimension
  `finrank ℝ E`; all clauses are used nontrivially there (the volume bounds by
  `vol B(x, r) = ω_n rⁿ`).
* **Junk.** `D ≤ 0` and `K = ∅` make clause 4 vacuous, as in the source. A Lean `MetricSpace`
  has finite distances, as the source's metric space. For `n = 0` (`E` trivial) a model is a
  point, of ball volume `1 = r⁰`, again as in the source.
* **Interpretation of "local isometry".** Read literally, a distance-preserving map of a
  hyperplane `ℝⁿ → ℝⁿ⁺¹` is a local isometry, so every point of `ℝⁿ⁺¹` would be "regular of
  dimension `n`", contradicting the source's claim that `R_X` is an `n`-manifold. The intended
  notion (Bamler, *Structure theory of singular spaces*) is a local isometry onto open sets; we
  require `φ` to be an open map. The manifolds `M` range over the universe of `X`: an image of a
  small ball of `M` is a subset of `X`, so this loses nothing.
* **Clause 3 is global, not local.** `edist_eq` asks `d(ι a, ι b) = d_g(a, b)` for *all*
  `a, b ∈ R`, where `d_g` (`riemannianEDistOf`) is the infimum of lengths of paths inside `R`.
  Local agreement already follows from `ι` being a local isometry and would not suffice: the
  wedge `ℝ² ∨ ℝ²` of two planes at a point, with `R` the complement of the wedge point, has
  local agreement but `d_g = ∞` between the two sheets while `d < ∞`; it is correctly excluded.
* **A boundary is allowed, as in the source.** The half-line `[0, ∞)` (`n = 1`) has
  `R_X = (0, ∞)`: the point `0` is not regular, since an open local isometry from an interval
  would map a neighbourhood homeomorphically onto an open set `[0, ε)`, which a point does not
  separate. Clauses 1-3 hold and `r ≤ |B(x, r) ∩ R_X| ≤ 2r`, so `[0, ∞)` is a singular space
  of dimension 1. Definition 2.15 itself does not exclude boundaries; the later theorems do.
* **The cone `ℝ⁴/ℤ₂`** (`n = 4`, `X = C(ℝP³)` with the cone metric, `R = X \ {o}`) satisfies the
  definition: `X` is complete and a length space (a quotient of `ℝ⁴` by isometries, with
  `d([x], [y]) = min(|x - y|, |x + y|)`); `R` is open dense; a path through `o` can be pushed
  off `o` at arbitrarily small extra length since `n ≥ 2`, so `d|_R = d_g` globally; and
  `|B(x, r) ∩ R| = |B(x̃, r) ∪ B(-x̃, r)| / 2` lies in `[ω₄ r⁴ / 2, ω₄ r⁴]`, so
  `κ₁ = ω₄ / 4`, `κ₂ = 2 ω₄` work. The vertex is not regular: small punctured balls about `o`
  are `ℝP³ × (0, ε)`, with fundamental group `ℤ₂`, while a point of a 4-manifold has
  arbitrarily small punctured neighbourhoods `S³ × (0, ε)`; so `R_X = R` and maximality
  holds.
-/

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

universe u v uE

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `φ : (M, d_h) → (X, d)` is a **local isometry**: every point of `M` has a neighbourhood on
which `φ` preserves the (extended) distance, `d_h` being the Riemannian length distance of `M`. -/
def IsLocalRiemannianIsometry {X : Type u} [MetricSpace X]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : M → X) : Prop :=
  ∀ p : M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, edist (φ a) (φ b) = riemannianEDistOf h a b

/-- A point `x` of a metric space is **regular of dimension `finrank ℝ E`** (Bamler III,
l.685): it lies in the image of an open local isometry from a Riemannian `E`-manifold. -/
def IsRegularPoint {X : Type u} [MetricSpace X] (x : X) : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
    (_ : IsManifold 𝓘(ℝ, E) ∞ M) (_ : T2Space M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : M → X), IsOpenMap φ ∧ IsLocalRiemannianIsometry E h φ ∧ x ∈ range φ

/-- **Singular space structure** (Bamler III, Definition 2.15) on `(X, d)` with regular part
`(R, g)` embedded by `ι`: the range of `ι` is exactly the set of regular points, and clauses
1-4 of the definition hold. The dimension is `n = finrank ℝ E`. -/
structure SingularSpaceStructure (X : Type u) [MetricSpace X]
    (R : Type v) [TopologicalSpace R] [ChartedSpace E R] [IsManifold 𝓘(ℝ, E) ∞ R]
    [T2Space R] [SigmaCompactSpace R]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) R) (ι : R → X) : Prop where
  /-- Clause 1: `(X, d)` is complete. -/
  complete : CompleteSpace X
  /-- Clause 1: `(X, d)` is a length space. -/
  isLengthSpace : IsLengthSpace X
  /-- The regular part is open, with its manifold topology the subspace topology. -/
  isOpenEmbedding : Topology.IsOpenEmbedding ι
  /-- Every regular point lies in the range of `ι` (so the range is the regular part). -/
  regular_subset_range : ∀ x : X, IsRegularPoint E x → x ∈ range ι
  /-- Clause 2: the regular part is dense. -/
  denseRange : DenseRange ι
  /-- Clause 3: the restriction of `d` to the regular part is the length metric `d_g`. -/
  edist_eq : ∀ a b : R, edist (ι a) (ι b) = riemannianEDistOf g a b
  /-- Clause 4: two-sided volume bounds for the regular part of balls. -/
  volume_bounds : ∀ K : Set X, IsCompact K → ∀ D : ℝ, ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ κ₁ < κ₂ ∧
    ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < D →
      ENNReal.ofReal (κ₁ * r ^ Module.finrank ℝ E) <
          riemannianVolumeMeasure 𝓘(ℝ, E) R g (ι ⁻¹' ball x r) ∧
        riemannianVolumeMeasure 𝓘(ℝ, E) R g (ι ⁻¹' ball x r) <
          ENNReal.ofReal (κ₂ * r ^ Module.finrank ℝ E)

/-- `(X, d)` is a **singular space of dimension `finrank ℝ E`** (Bamler III, Definition 2.15). -/
def IsSingularSpace (X : Type u) [MetricSpace X] : Prop :=
  ∃ (R : Type u) (_ : TopologicalSpace R) (_ : ChartedSpace E R)
    (_ : IsManifold 𝓘(ℝ, E) ∞ R) (_ : T2Space R) (_ : SigmaCompactSpace R)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) R) (ι : R → X), SingularSpaceStructure E X R g ι

/-- Every point of the regular part `ι(R)` is regular, so `range ι` is exactly the set of
regular points. -/
theorem SingularSpaceStructure.isRegularPoint {X : Type u} [MetricSpace X]
    {R : Type u} [TopologicalSpace R] [ChartedSpace E R] [IsManifold 𝓘(ℝ, E) ∞ R]
    [T2Space R] [SigmaCompactSpace R] {g : SmoothRiemannianMetric 𝓘(ℝ, E) R} {ι : R → X}
    (h : SingularSpaceStructure E X R g ι) (a : R) : IsRegularPoint E (ι a) :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, g, ι,
    h.isOpenEmbedding.isOpenMap, fun _ => ⟨univ, Filter.univ_mem, fun a _ b _ => h.edist_eq a b⟩,
    mem_range_self a⟩

/-! ## Model test: Euclidean space -/

omit [FiniteDimensional ℝ E] in
/-- The Euclidean length distance of `E` is its norm distance. -/
theorem riemannianEDistOf_euclideanMetric (a b : E) :
    riemannianEDistOf (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) a b = edist a b :=
  (IsRiemannianManifold.out (I := 𝓘(ℝ, E)) a b).symm

/-- Euclidean balls have volume between `c rⁿ / 2` and `2 c rⁿ`, `c` the unit-ball volume. -/
theorem euclidean_volume_bounds : ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ κ₁ < κ₂ ∧
    ∀ x : E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ₁ * r ^ Module.finrank ℝ E) <
          riemannianVolumeMeasure 𝓘(ℝ, E) E euclideanMetric (id ⁻¹' ball x r) ∧
        riemannianVolumeMeasure 𝓘(ℝ, E) E euclideanMetric (id ⁻¹' ball x r) <
          ENNReal.ofReal (κ₂ * r ^ Module.finrank ℝ E) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hvol : riemannianVolumeMeasure 𝓘(ℝ, E) E euclideanMetric = (volume : Measure E) :=
    riemannianVolumeMeasure_euclideanMetric
  have hpos : 0 < (volume : Measure E) (ball (0 : E) 1) := measure_ball_pos _ _ one_pos
  have htop : (volume : Measure E) (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (volume : Measure E) (ball (0 : E) 1) = ENNReal.ofReal c ∧
      0 < c :=
    ⟨_, (ENNReal.ofReal_toReal htop).symm, ENNReal.toReal_pos hpos.ne' htop⟩
  refine ⟨c / 2, 2 * c, by positivity, by linarith, fun x r hr => ?_⟩
  have hrn : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  rw [hvol, preimage_id, Measure.addHaar_ball_of_pos _ _ hr, hc,
    ← ENNReal.ofReal_mul hrn.le]
  constructor
  · rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    nlinarith
  · rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    nlinarith

/-- **Model test.** Euclidean space (with regular part itself) is a singular space. -/
theorem singularSpaceStructure_self :
    SingularSpaceStructure E E E (euclideanMetric (E := E)) id := by
  obtain ⟨κ₁, κ₂, h₁, h₁₂, hb⟩ := euclidean_volume_bounds E
  refine
    { complete := inferInstance
      isLengthSpace := NormedSpace.isLengthSpace E
      isOpenEmbedding := Topology.IsOpenEmbedding.id
      regular_subset_range := fun x _ => mem_range_self (f := id) x
      denseRange := denseRange_id
      edist_eq := fun a b => (riemannianEDistOf_euclideanMetric E a b).symm
      volume_bounds := fun _ _ _ => ⟨κ₁, κ₂, h₁, h₁₂, fun x _ r hr _ => hb x r hr⟩ }

/-- **Model test.** Every finite-dimensional real inner product space is a singular space of
dimension `finrank ℝ E`. -/
theorem isSingularSpace_self : IsSingularSpace E E :=
  ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    euclideanMetric, id, singularSpaceStructure_self E⟩

end RicciFlow.Bamler.Structure
