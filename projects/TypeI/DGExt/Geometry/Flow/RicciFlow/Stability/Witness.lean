module

public import DGExt.Geometry.Flow.RicciFlow.Stability.Comparison
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Restriction
public import DifferentialGeometry.Geometry.Metric.OnDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Stability

/-! ## Witnesses and audits for Bamler--Kleiner Black Box 3

This file supplies the non-definitional evidence required before Black Box 3
(Bamler--Kleiner, *Uniqueness and stability of Ricci flow through
singularities*, Acta Math. 228 (2022), Theorem 1.5; arXiv:1709.04122v2,
Theorem 1.7) can be promoted to `GenericTypeI/Blackbox/`:

* the algebraic curvature bound `BKCurvatureBound` of Definition 6.1
  (arXiv v2 line 1186), proved for `c_0 = 1/10` in
  `DGExt/Geometry/Flow/RicciFlow/Stability/Spacetime.lean`
  (`BKCurvatureBound_one_tenth`) and carried as the certified field
  `BKCurvatureConstant.c0_bound`; the whole Black Box API uses the single
  constant `BKCurvatureConstant.oneTenth`;
* the genuine slice-level order-zero metric-closeness predicate
  `MetricCloseOnCE`, stating the pointwise tensor-norm bound
  `|g(t) - phiHat^* g'(t)| <= delta r^{2E} (|Rm| + 1)^E` and replacing the
  ambient supremum predicate `MetricCloseOn`;
* the sharpened strong-stability statement
  `BKStrongStabilityFullStatement`, using `MetricCloseOnCE`, BK's
  orientability convention of §4.1, relatively open comparison domains in the
  closed slabs `{x | timeOn x <= T}` (hence covering the terminal slice
  `timeOn = T`), and the Q3 reading of the harmonic map heat flow equation for
  the inverse `phiHat.symm` (Definition 6.19).

The file deliberately does not restate the source theorem as an unproved assumption.
-/

/-! ### The algebraic curvature constant `c_0` -/

/-- Existence of Bamler--Kleiner's curvature constant `c_0` (Definition 6.1);
`c_0 = 1/10` is one admissible value. -/
theorem BKCurvatureBound_exists : ∃ c0 : ℝ, 0 < c0 ∧ BKCurvatureBound c0 :=
  ⟨1 / 10, by norm_num, BKCurvatureBound_one_tenth⟩

/-! ### The slice-level `C^E` metric closeness predicate -/

/-- The sum of the pointwise `C^j` norms of the metric difference `g - h`, for
`0 <= j <= k`, in the reference metric `h`.  This is the pointwise form of
the paper's `C^k` norm `|g - h|_{C^k}`.  It is the slice analogue of
`RicciFlowSpacetime.metricCkClosenessSupOn`; the latter takes a supremum over
a set and is used for the `C^0` ambient predicate `MetricCloseOn`.

The Bamler--Kleiner estimate of Theorem 1.5 is *not* a `C^k` estimate for
`k >= 1`: it bounds only the order-zero pointwise tensor norm
(`metricDerivNorm 0`), which is why `MetricCloseOnCE` below uses
`metricDerivNorm 0` and not `ckNormAt`.  This definition is retained to state
the (strictly stronger, and not claimed) higher-order estimate
`ckNormAt ... (Nat.floor E) <= ...` in the separation lemmas of
`GenericTypeI/Defs/Blackbox3Witness.lean`. -/
def ckNormAt {N : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [T2Space N]
    (g h : SmoothRiemannianMetric BKI3 N) (k : ℕ) (x : N) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm j g h h x

/-- The inclusion of the time-`t` slice into the spacetime `S.Space`. -/
def sliceToSpace (S : RicciFlowSpacetime) (t : ℝ) (ht : 0 ≤ t)
    (x : S.Slice t) : S.Space :=
  ⟨x.1, by
    change -S.time x.1 ≤ 0
    rw [x.2]
    linarith⟩

/-- The genuine slice-level order-zero metric-closeness conclusion of
Bamler--Kleiner Theorem 1.5 (published p. 13; arXiv v2 Theorem 1.7,
`sources/BK/src-1709.04122v2/uniqueness.tex` line 587), sharpening the
ambient supremum predicate `MetricCloseOn`.

For every time `t >= 0` there is a partial diffeomorphism `Φt` between the
time-`t` slices which agrees with the four-dimensional `Φ` on every slice
point of `U`, and on the source of `Φt` the *order-zero pointwise spatial
pullback tensor norm* of `Φt^* g'_t - g_t` is at most
`δ r^{2E} (|Rm_t| + 1)^E`, i.e.

`metricDerivNorm 0 (Φt^* g'_t) g_t g_t x <= δ r^{2E} (|Rm_t| x + 1)^E`.

Here `metricDerivNorm 0 g h h x = sqrt (normSq0S h x 2 (g - h))` is the exact
pointwise tensor norm `|g(t) - Φt^* g'(t)|` with no higher derivatives
(`DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm`,
`DGprod/DifferentialGeometry/Geometry/Metric/Convergence/Defs.lean:41`), the
same norm that the initial hypothesis `InitialMetricClose` uses
(`Comparison.lean:611-625`).  This matches BK Theorem 1.5 (published p. 13;
arXiv v2 line 587), whose conclusion is the pointwise bound
`|φHat^* g' - g| <= δ r^{2E} (|Rm| + 1)^E` with no derivatives of the metric
difference; it is *not* the stronger `C^{floor E}` bound
`ckNormAt ... (Nat.floor E) <= ...` for `floor E >= 1`.

The family `Φt` is existentially quantified with the agreement condition
because the current `PartialDiffeomorph` API has no constructor for the
restriction of a four-dimensional partial diffeomorphism to a level set; the
agreement condition forces `Φt` to be exactly that restriction. -/
def MetricCloseOnCE (S S' : RicciFlowSpacetime) (U : Set S.Space)
    (Φ : PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) S.Space S'.Space ∞)
    (δ r E : ℝ) : Prop :=
  ∃ _hU : U ⊆ Φ.source,
    ∀ (t : ℝ) (ht : 0 ≤ t) [T2Space (S.Slice t)] [T2Space (S'.Slice t)],
      letI := S.sliceChartedSpace t ht
      letI := S.sliceIsManifold t ht
      letI := S'.sliceChartedSpace t ht
      letI := S'.sliceIsManifold t ht
      ∃ Φt : PartialDiffeomorph BKI3 BKI3 (S.Slice t) (S'.Slice t) ∞,
        (∀ x : S.Slice t, sliceToSpace S t ht x ∈ U →
          sliceToSpace S' t ht (Φt x) = Φ (sliceToSpace S t ht x)) ∧
        (∀ (x : S.Slice t) (_hxU : sliceToSpace S t ht x ∈ U),
          ∃ hx : x ∈ Φt.source,
            let Uop : TopologicalSpace.Opens (S.Slice t) := ⟨Φt.source, Φt.open_source⟩
            let scaled := DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn Φt Uop
              (fun _ hx => hx) (S'.sliceMetric t ht)
            let src := (S.sliceMetric t ht).restrictOpen Uop
            DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 scaled src src
                ⟨x, hx⟩
              ≤ δ * r ^ (2 * E) * (rmNorm (S.sliceMetric t ht) x + 1) ^ E)

namespace RicciFlowSpacetime

/-- The closed time slab `{x : S.Space | S.timeOn x <= T}` of a Ricci flow
spacetime.  Bamler--Kleiner Theorem 1.7 (arXiv v2 lines 575--592) constructs
`phiHat` between subsets of the closed slabs `M_[0,T]` and `M'_[0,T]`, so
comparison domains are relatively open in these closed slabs, including the
terminal slice `timeOn = T` (arXiv v2 line 586). -/
def Slab (S : RicciFlowSpacetime) (T : ℝ) : Set S.Space :=
  {x | S.timeOn x ≤ T}

end RicciFlowSpacetime

/-! ### The sharpened strong-stability statement -/

/-- Bamler--Kleiner's strong stability statement, Theorem 1.5 (published
p. 13; arXiv v2 Theorem 1.7, lines 575--592), with:

* comparison domains `Uhat` and `Uhat'` that are relatively open in the closed
  time slabs `S.Slab T = {x | S.timeOn x <= T}` and `S'.Slab T`, so that the
  terminal slice `timeOn = T` is covered (arXiv v2 line 586);
* the slice-level order-zero pointwise tensor-norm conclusion
  `MetricCloseOnCE` (in place of the ambient supremum predicate
  `MetricCloseOn`), matching BK's estimate `|phiHat^* g' - g| <=
  δ r^{2E} (|Rm| + 1)^E` at order zero only;
* the orientability convention of §4.1, encoded by
  `RicciFlowSpacetime.IsOrientableSpacetime` on both spacetimes;
* the Q3 reading of the harmonic map heat flow: the conclusion asserts
  `EvolvesByHarmonicMapHeatFlow S S' (fun y => phiHat.symm y) Uhat'`, i.e. the
  inverse `φ̂⁻¹ : Û' → 𝓜` evolves by the harmonic map heat flow in the sense of
  BK Definition 6.19 (arXiv v2 `def_RF_spacetime_harm_map_hf`, lines
  1411--1419), with the equation `dχ(∂t') = ∂t + Δχₜ`; this predicate tests the
  equation on `interior Uhat'`, matching BK's "on the interior of `Y`";
* low-curvature coverage through time `T` on both sides, i.e. on the closed
  slabs `timeOn <= T`, not only on the open slab `timeOn < T`;
* the single certified curvature constant `BKCurvatureConstant.oneTenth`, used
  by both spacetimes and by every canonical-neighborhood model; there is no
  per-spacetime `c₀` field and no model-local constant. -/
def BKStrongStabilityFullStatement : Prop :=
  ∃ E_min : ℝ, 0 ≤ E_min ∧
  ∀ (E : ℝ), E_min ≤ E →
  ∃ εcan : ℝ, ∃ hεcan : 0 < εcan,
  (∀ (δ : ℝ), 0 < δ → ∀ (T : ℝ), 0 < T →
    ∃ ε : ℝ, ∃ _hε : 0 < ε,
    ∀ (r : ℝ), 0 < r → r ≤ 1 →
    ∀ (S S' : RicciFlowSpacetime),
      RicciFlowSpacetime.IsOrientableSpacetime S →
        RicciFlowSpacetime.IsOrientableSpacetime S' →
      IsComplete S (ε * r) T → IsComplete S' (ε * r) T →
      SatisfiesCanonicalNeighborhood S εcan hεcan (ε * r) 1 Set.univ →
      SatisfiesCanonicalNeighborhood S' εcan hεcan (ε * r) 1 Set.univ →
      ∀ (U0 : Set (S.Slice 0)) (U0' : Set (S'.Slice 0))
        (phi0 : PartialDiffeomorph BKI3 BKI3 (S.Slice 0) (S'.Slice 0) ∞),
        IsOpen U0 →
        IsOpen U0' →
        U0 = phi0.source →
        U0' = phi0.target →
        phi0 '' U0 = U0' →
        (∀ x : S.Slice 0, x ∉ U0 →
          ((ε * r) ^ 2)⁻¹ ≤ rmNorm (S.sliceMetric 0 le_rfl) x) →
        InitialMetricClose S S' U0 phi0 ε r E →
        (∀ y : S'.Slice 0, y ∈ U0' →
          0 < curvatureScaleAt (N := S'.Slice 0) (S'.sliceMetric 0 le_rfl) y →
          curvatureScaleAt (N := S'.Slice 0) (S'.sliceMetric 0 le_rfl) y < 1 →
          SatisfiesCanonicalNeighborhoodAt εcan hεcan
            (S'.sliceMetric 0 le_rfl) y) →
        ∃ (Uhat : Set S.Space) (Uhat' : Set S'.Space)
          (phiHat : PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
            (modelWithCornersEuclideanHalfSpace 4) S.Space S'.Space ∞),
          Uhat ⊆ S.Slab T ∧
          (∃ W : Set S.Space, IsOpen W ∧ Uhat = W ∩ S.Slab T) ∧
          Uhat' ⊆ S'.Slab T ∧
          (∃ W' : Set S'.Space, IsOpen W' ∧ Uhat' = W' ∩ S'.Slab T) ∧
          Uhat ⊆ phiHat.source ∧
          Uhat' ⊆ phiHat.target ∧
          phiHat '' Uhat = Uhat' ∧
          phiHat.symm '' Uhat' = Uhat ∧
          (∀ x ∈ Uhat, S'.timeOn (phiHat x) = S.timeOn x) ∧
          (∀ x : S.Slice 0, x ∈ U0 → ∀ hx : 0 ≤ S.time x.1,
            (⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩ : S.Space) ∈ Uhat →
              (phiHat ⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩).1 =
                (phi0 x).1) ∧
          MetricCloseOnCE S S' Uhat phiHat δ r E ∧
          EvolvesByHarmonicMapHeatFlow S S'
            (fun y => phiHat.symm y) Uhat' ∧
          (∀ x : S.Space, S.timeOn x ≤ T → x ∉ Uhat →
            (r ^ 2)⁻¹ ≤ S.sliceRmNormAt x) ∧
          ((∀ y : S'.Space, S'.timeOn y = 0 →
              y ∉ sliceSetToSpace S' 0 U0' →
              ((ε * r) ^ 2)⁻¹ ≤ S'.sliceRmNormAt y) →
            ∀ y : S'.Space, S'.timeOn y ≤ T → y ∉ Uhat' →
              (r ^ 2)⁻¹ ≤ S'.sliceRmNormAt y))

end DifferentialGeometry.RicciFlow.Stability
