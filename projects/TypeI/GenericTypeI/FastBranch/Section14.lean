/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section14
public import GenericTypeI.FastBranch.FixedSourceCategory
public import DGExt.Analysis.Measure.Wasserstein.Basic
public import GenericTypeI.Category.Access
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.LocallyPathConnected
public import DifferentialGeometry.Topology.ProjectiveSpace.AntipodalCylinderOrientation
public import DifferentialGeometry.Topology.Manifold.OrientationCoverCanonical
public import DifferentialGeometry.Topology.Manifold.OrientationCoverComponents

/-!
# Section 14: audit and proof of the fast-meagre reduction

This file audits the four numbered statements of Section 14 of
`paper/generic-type-i.tex` (lines 14564--15407) and proves the parts that are
available from the published snapshot.

## What is proved here

* `markedMetricSet_isMeagre`: for a marking with nonzero tensor, the fixed-source
  exclusion hypothesis makes the marked set meagre.  This is exactly the
  conclusion of `GenericTypeI.sec15_fixed_source_category` (already proved in
  `GenericTypeI/FastBranch/FixedSourceCategory.lean`).
* `thm_fast_meagre_of_countable_cover`: the reduction in `thm:fast-meagre`.
  If the fast-endpoint metric set is covered by countably many marked sets with
  nonzero tensor and the fixed-source exclusion hypothesis holds, then it is
  meagre in `Met`.
* `wassersteinOne_le_dist_add_two_mul_of_lintegral`,
  `lintegral_dist_le_sqrt_lintegral_dist_sq`,
  `wassersteinOne_le_dist_add_two_mul_sqrt_of_second_moment`,
  `isH3Center_lintegral_dist_sq_le`, and
  `wassersteinOneReal_sub_two_mul_le_dist`: the metric/measure core of the first
  assertion of `prop:distinct-reflected-kernels` (the triangle inequality for
  `W₁`, Cauchy--Schwarz for the second moment of an `H₃`-center, and the
  resulting lower bound).
* `ne_of_center_separation` and `disjoint_ball_of_center_separation`: the metric
  separation step used for the disjoint chart regions of
  `prop:distinct-reflected-kernels`.
* `linearIndependent_of_dual_pairing`, `finrank_ge_of_linearIndependent`,
  `exists_projection_section_of_linearIndependent`, and
  `direct_summand_of_linearIndependent_of_equiv`: the linear-algebra core of the
  linear-independence and direct-summand assertions.
* `not_injective_linearIndependent_counterexample`: only an abstract counterexample to the
  implication "injective family of vectors is linearly independent".  The repaired
  `PropDistinctReflectedKernelsStatement` no longer contains that implication; the example
  documents why clause 3 is stated directly for classes of distinct reflected endpoints.
* `graphDerivEquiv`, `exists_local_graph_of_contDiffOn`, and
  `lem_free_material_graph_local_ift`: the finite-dimensional
  implicit-function-theorem graph core of `lem:free-material-graph`, proved from
  the project's `FiniteDimensionalIFT.exists_contDiffOn_right_inverse_ball`.
  This constructs a local `C^∞` graph `x = φ(q)` from a scalar equation with
  nonzero axial derivative.
* No theorem for `lem:reflected-plane-class` is claimed.  The missing normal-Euler/Thom
  and homotopy-invariance theorems are listed in `the project notes`; no dead `Prop` placeholder is
  retained.
* `prop_distinct_reflected_kernels_W1_solution_fixed`: the displayed `W₁` inequality over
  the actual `SolutionOn`, `TerminalKernel` and `IsH3Center` objects.  The first-moment
  step is now proved (`wassersteinOne_dirac_le_of_secondMoment`,
  `h3CenterW1Bound_of_isH3Center`); only the cross-time CRT contraction remains a
  hypothesis.
* `chart_tube_disjoint_of_center_estimates`: the metric/triangle core of the disjointness
  assertion, with the chart-to-centre and centre-separation estimates explicit.
* No object-level `Fixed` theorem for the third or fourth assertion remains: the generic
  `linearIndependent_of_dual_pairing` and
  `direct_summand_of_linearIndependent_of_equiv` are algebra cores only, and the missing
  identity-pairing, Poincaré-duality and connected-sum inputs are listed in `the project notes`.
* `isConnectedSumOfProjectivePlanes_zero`: the `n = 0` sanity case of the old predicate.

No `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `nolint` or heartbeat
option is used.  All analytic and topological inputs that are not in the
snapshot are hypotheses of the stated theorems, never axioms.

## Fidelity audit (summary)

See `the project notes` for the per-statement, per-quantifier table.  The main points are:

1. `LemFreeMaterialGraphStatement` assumes only `HasCoherentChartFamilyData`; the global
   material graph, its `C²`/forced-axis bounds, the intrinsic limsup criterion, smooth
   embedding, deck equivariance and reflected plane need the contraction/ODE argument.
   Only the local IFT graph core is proved here.
2. The repaired `PropDistinctReflectedKernelsStatement` states linear independence directly
   for classes of distinct reflected endpoints, so it no longer contains the false abstract
   implication `Injective κ → LinearIndependent κ`.  The theorem
   `not_injective_linearIndependent_counterexample` remains as the record of why that
   implication was removed.  The geometric clauses are still unproved here.
3. `HasCoherentChartFamilyData` does contain `IntrinsicCenterBounds F S K z J C₀`, so the
   chart family is tied to its kernel.  The earlier claim that it is not tied is retracted.
4. `IsConnectedSumOfProjectivePlanes` records only disjoint planes with connected
   complement; no faithful disk-bundle/capped-complement predicate or `n > 0` existence
   theorem is formalized.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

/-! ## The fast-meagre reduction -/

section Section14Reduction

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance sec14AuditOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance sec14AuditMeas : MeasurableSpace M := borel M

local instance sec14AuditBorel : BorelSpace M := ⟨rfl⟩

/-- The marked set of a marking with nonzero tensor is meagre under the fixed-source
exclusion hypothesis.  This is a direct application of the already proved
`sec15_fixed_source_category` (`paper/generic-type-i.tex`, lines 17842--17922). -/
theorem markedMetricSet_isMeagre (X : CylinderExponents)
    (L : Marking (M := M) X)
    (hv : L.tensor ≠ 0) (hexcl : PropFixedSourceExclusionStatement.{u}) :
    IsMeagre (markedMetricSet (M := M) X L) := by
  classical
  have hseq : ∀ w : MarkedWitness X L,
      ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ), IsSourceSequence X L w w_i Li := by
    intro w
    exact hexcl M X L hv w
  obtain ⟨W, _hclosed, _hsub, _hvol, _hcount, hmeagre⟩ :=
    sec15_fixed_source_category (M := M) X L hv hseq
  exact hmeagre

/-- `thm:fast-meagre`, reduction form.  Let `X` be the exponent choice of the marking
definition.  If every metric with a fast cylindrical endpoint is covered by countably many
marked sets `markedMetricSet X (L n)` whose tensors are nonzero, and the fixed-source
exclusion hypothesis holds, then the fast-endpoint set is meagre
(`paper/generic-type-i.tex`, lines 14565--14571). -/
theorem thm_fast_meagre_of_countable_cover
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (L : ℕ → Marking (M := M) (defaultExponents ECyl betaCyl EUnder hbeta))
    (hL : ∀ n, (L n).tensor ≠ 0)
    (hcover : fastEndpointMetricSet (M := M) ECyl betaCyl EUnder hbeta ⊆
      ⋃ n, markedMetricSet (M := M) (defaultExponents ECyl betaCyl EUnder hbeta) (L n))
    (hexcl : PropFixedSourceExclusionStatement.{u}) :
    IsMeagre (fastEndpointMetricSet (M := M) ECyl betaCyl EUnder hbeta) := by
  classical
  refine isMeagre_iUnion (fun n => ?_) |>.mono hcover
  exact markedMetricSet_isMeagre
    (defaultExponents ECyl betaCyl EUnder hbeta) (L n) (hL n) hexcl

end Section14Reduction

/-! ## The Wasserstein and first-moment core of the separation estimate -/

section WassersteinCore

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- If the first moments of `μ` about `o` and of `ν` about `o'` are at most `A` (in
`lintegral` form), then `W₁(μ,ν) ≤ d(o,o') + 2A`.  This is the triangle inequality for
`W₁` with the two Dirac measures at `o` and `o'`; it is the estimate used in the proof of
`prop:distinct-reflected-kernels` (`paper/generic-type-i.tex`, lines 14775--14790). -/
theorem wassersteinOne_le_dist_add_two_mul_of_lintegral
    (μ ν : ProbabilityMeasure X) (o o' : X) {A : ℝ} (hA : 0 ≤ A)
    (hμ : ∫⁻ x, ENNReal.ofReal (dist o x) ∂(μ : Measure X) ≤ ENNReal.ofReal A)
    (hν : ∫⁻ x, ENNReal.ofReal (dist o' x) ∂(ν : Measure X) ≤ ENNReal.ofReal A) :
    (wassersteinOne μ ν).toReal ≤ dist o o' + 2 * A := by
  have hWμ : wassersteinOne μ (diracProba o) ≤ ENNReal.ofReal A := by
    refine (wassersteinOne_le_firstMoment μ (diracProba o)).trans ?_
    have hinner : ∀ x : X,
        (∫⁻ y, ENNReal.ofReal (dist x y) ∂(diracProba o : Measure X)) =
          ENNReal.ofReal (dist x o) := by
      intro x
      have hmeas : Measurable (fun y : X => ENNReal.ofReal (dist x y)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.dist measurable_id)
      simpa only [diracProba, ProbabilityMeasure.coe_mk] using lintegral_dirac' o hmeas
    simp_rw [hinner]
    simpa only [dist_comm] using hμ
  have hWν : wassersteinOne (diracProba o') ν ≤ ENNReal.ofReal A := by
    refine (wassersteinOne_le_firstMoment (diracProba o') ν).trans ?_
    have hmeas : Measurable (fun x : X =>
        ∫⁻ y, ENNReal.ofReal (dist x y) ∂(ν : Measure X)) :=
      Measurable.lintegral_prod_right (f := fun x y : X => ENNReal.ofReal (dist x y))
        (by fun_prop)
    simpa only [diracProba, ProbabilityMeasure.coe_mk] using
      (lintegral_dirac' o' (f := fun x : X =>
        ∫⁻ y, ENNReal.ofReal (dist x y) ∂(ν : Measure X)) hmeas).trans_le hν
  have htri : wassersteinOne μ ν ≤
      wassersteinOne μ (diracProba o) + wassersteinOne (diracProba o) ν :=
    wassersteinOne_triangle μ (diracProba o) ν
  have htri2 : wassersteinOne (diracProba o) ν ≤
      wassersteinOne (diracProba o) (diracProba o') + wassersteinOne (diracProba o') ν :=
    wassersteinOne_triangle (diracProba o) (diracProba o') ν
  have hsum : wassersteinOne μ ν ≤
      ENNReal.ofReal A + (ENNReal.ofReal (dist o o') + ENNReal.ofReal A) := by
    calc
      wassersteinOne μ ν ≤
          wassersteinOne μ (diracProba o) + wassersteinOne (diracProba o) ν := htri
      _ ≤ wassersteinOne μ (diracProba o) +
          (wassersteinOne (diracProba o) (diracProba o') +
            wassersteinOne (diracProba o') ν) := by gcongr
      _ ≤ ENNReal.ofReal A + (ENNReal.ofReal (dist o o') + ENNReal.ofReal A) := by
        gcongr
        exact wassersteinOne_diracProba o o' ▸ le_rfl
  have hsum' : wassersteinOne μ ν ≤ ENNReal.ofReal (A + dist o o' + A) := by
    refine hsum.trans (le_of_eq ?_)
    rw [← add_assoc]
    rw [show A + dist o o' + A = A + (dist o o' + A) by ring,
      ENNReal.ofReal_add hA (by positivity),
      ENNReal.ofReal_add (by positivity) hA, add_assoc]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum'
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

/-- Cauchy--Schwarz for the first and second moments of the distance, in `lintegral`
form: the first moment is at most the square root of the second moment. -/
theorem lintegral_dist_le_sqrt_lintegral_dist_sq
    (μ : Measure X) [IsProbabilityMeasure μ] (o : X) :
    ∫⁻ x, ENNReal.ofReal (dist o x) ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (dist o x ^ 2) ∂μ) ^ ((1 : ℝ) / 2) := by
  have hf : AEMeasurable (fun x : X => ENNReal.ofReal (dist o x)) μ :=
    (ENNReal.measurable_ofReal.comp (measurable_const.dist measurable_id)).aemeasurable
  have hg : AEMeasurable (fun _ : X => (1 : ℝ≥0∞)) μ := aemeasurable_const
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two,
    lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ,
    mul_one, one_pow, ENNReal.one_rpow] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  exact lintegral_congr fun (x : X) =>
    (ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ dist o x) 2).symm

/-- The second-moment form of the preceding estimate: if the second moments about `o` and
`o'` are at most `A²`, then `W₁(μ,ν) ≤ d(o,o') + 2A`. -/
theorem wassersteinOne_le_dist_add_two_mul_sqrt_of_second_moment
    (μ ν : ProbabilityMeasure X) (o o' : X) {A : ℝ} (hA : 0 ≤ A)
    (hμ : ∫⁻ x, ENNReal.ofReal (dist o x ^ 2) ∂(μ : Measure X) ≤
      ENNReal.ofReal (A ^ 2))
    (hν : ∫⁻ x, ENNReal.ofReal (dist o' x ^ 2) ∂(ν : Measure X) ≤
      ENNReal.ofReal (A ^ 2)) :
    (wassersteinOne μ ν).toReal ≤ dist o o' + 2 * A := by
  have hμ1 : ∫⁻ x, ENNReal.ofReal (dist o x) ∂(μ : Measure X) ≤ ENNReal.ofReal A := by
    refine (lintegral_dist_le_sqrt_lintegral_dist_sq (μ : Measure X) o).trans ?_
    refine (ENNReal.rpow_le_rpow hμ (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg A) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hA]
  have hν1 : ∫⁻ x, ENNReal.ofReal (dist o' x) ∂(ν : Measure X) ≤ ENNReal.ofReal A := by
    refine (lintegral_dist_le_sqrt_lintegral_dist_sq (ν : Measure X) o').trans ?_
    refine (ENNReal.rpow_le_rpow hν (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg A) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hA]
  exact wassersteinOne_le_dist_add_two_mul_of_lintegral μ ν o o' hA hμ1 hν1

/-- `W₁(μ,δ_o) ≤ A` from the second-moment bound `∫ d(o,x)² dμ ≤ A²`.  This combines
`wassersteinOne_le_firstMoment` with the Cauchy--Schwarz estimate
`lintegral_dist_le_sqrt_lintegral_dist_sq`. -/
theorem wassersteinOne_dirac_le_of_secondMoment
    (μ : ProbabilityMeasure X) (o : X) {A : ℝ} (hA : 0 ≤ A)
    (h2 : ∫⁻ x, ENNReal.ofReal (dist o x ^ 2) ∂(μ : Measure X) ≤
      ENNReal.ofReal (A ^ 2)) :
    wassersteinOne μ (diracProba o) ≤ ENNReal.ofReal A := by
  have hfirst := wassersteinOne_le_firstMoment μ (diracProba o)
  have hinner : ∀ x : X,
      (∫⁻ y, ENNReal.ofReal (dist x y) ∂(diracProba o : Measure X)) =
        ENNReal.ofReal (dist x o) := by
    intro x
    have hmeas : Measurable (fun y : X => ENNReal.ofReal (dist x y)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.dist measurable_id)
    simpa only [diracProba, ProbabilityMeasure.coe_mk] using lintegral_dirac' o hmeas
  rw [show (∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y) ∂(diracProba o : Measure X)
      ∂(μ : Measure X)) = ∫⁻ x, ENNReal.ofReal (dist x o) ∂(μ : Measure X) by
    simp_rw [hinner]] at hfirst
  have hcs := lintegral_dist_le_sqrt_lintegral_dist_sq (μ : Measure X) o
  have hcomm : (∫⁻ x, ENNReal.ofReal (dist x o) ∂(μ : Measure X)) =
      ∫⁻ x, ENNReal.ofReal (dist o x) ∂(μ : Measure X) := by
    simp_rw [dist_comm]
  rw [hcomm] at hfirst
  refine hfirst.trans (hcs.trans ?_)
  refine (ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg A) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hA]

omit [SecondCountableTopology X] in
/-- The triangle-inequality core of the first assertion of
`prop:distinct-reflected-kernels`: if `δ` is a lower bound for the `W₁`-distance of the
two measures, and each measure is within `A` of the Dirac measure at its centre in `W₁`,
then `δ - 2A ≤ d(o,o')`. -/
theorem wassersteinOneReal_sub_two_mul_le_dist
    (μ ν : ProbabilityMeasure X) (o o' : X) {A δ : ℝ} (hA : 0 ≤ A)
    (hμ : wassersteinOne μ (diracProba o) ≤ ENNReal.ofReal A)
    (hν : wassersteinOne (diracProba o') ν ≤ ENNReal.ofReal A)
    (hδ : δ ≤ (wassersteinOne μ ν).toReal) :
    δ - 2 * A ≤ dist o o' := by
  have htri2 : wassersteinOne (diracProba o) ν ≤
      wassersteinOne (diracProba o) (diracProba o') + wassersteinOne (diracProba o') ν :=
    wassersteinOne_triangle (diracProba o) (diracProba o') ν
  have hsum : wassersteinOne μ ν ≤
      ENNReal.ofReal A + (ENNReal.ofReal (dist o o') + ENNReal.ofReal A) := by
    calc
      wassersteinOne μ ν ≤
          wassersteinOne μ (diracProba o) + wassersteinOne (diracProba o) ν :=
        wassersteinOne_triangle μ (diracProba o) ν
      _ ≤ wassersteinOne μ (diracProba o) +
          (wassersteinOne (diracProba o) (diracProba o') +
            wassersteinOne (diracProba o') ν) := by
        gcongr
      _ ≤ ENNReal.ofReal A + (ENNReal.ofReal (dist o o') + ENNReal.ofReal A) := by
        gcongr
        exact wassersteinOne_diracProba o o' ▸ le_rfl
  have hsum' : wassersteinOne μ ν ≤ ENNReal.ofReal (A + dist o o' + A) := by
    refine hsum.trans (le_of_eq ?_)
    rw [← add_assoc]
    rw [show A + dist o o' + A = A + (dist o o' + A) by ring,
      ENNReal.ofReal_add hA (by positivity),
      ENNReal.ofReal_add (by positivity) hA, add_assoc]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum'
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

omit [SecondCountableTopology X] in
/-- The first assertion of `prop:distinct-reflected-kernels` in its faithful metric form:
if `δ` is a lower bound for `W₁(μ,ν)` and the two measures are within `A` of the Dirac
measures at `o` and `o'`, then `δ - 2A ≤ d(o,o')`.  The cross-time contraction that produces
`δ` from an earlier slice is a separate missing hypothesis; this theorem proves the
triangle-inequality/metric core exactly. -/
theorem prop_distinct_reflected_kernels_W1_fixed
    (μ ν : ProbabilityMeasure X) (o o' : X) {A δ : ℝ} (hA : 0 ≤ A)
    (hμ : wassersteinOne μ (diracProba o) ≤ ENNReal.ofReal A)
    (hν : wassersteinOne (diracProba o') ν ≤ ENNReal.ofReal A)
    (hδ : δ ≤ (wassersteinOne μ ν).toReal) :
    δ - 2 * A ≤ dist o o' :=
  wassersteinOneReal_sub_two_mul_le_dist μ ν o o' hA hμ hν hδ

end WassersteinCore

/-! ## The `H₃`-centre second-moment bound -/

section H3Moment

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance sec14H3One : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance sec14H3Meas : MeasurableSpace M := borel M

local instance sec14H3Borel : BorelSpace M := ⟨rfl⟩

/-- The second-moment bound of an `H₃`-center (`paper/generic-type-i.tex`, line 1122 and
the proof of `prop:distinct-reflected-kernels`, lines 14775--14782), in `lintegral` form.
The Riemannian distance is written explicitly, so no auxiliary `MetricSpace` instance is
needed. -/
theorem isH3Center_lintegral_dist_sq_le {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) {t : ℝ}
    (o : M) (ho : IsH3Center z t o) :
    ∫⁻ y, ENNReal.ofReal
        ((riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S.base.metric t) o y).toReal ^ 2) ∂(z.measureVal t : Measure M)
      ≤ ENNReal.ofReal (H3Const * (T - t)) := by
  have hcontReal : Continuous (fun y : M =>
      (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S.base.metric t) o y).toReal) :=
    continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal
        (riemannianEDistOf_ne_top (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S.base.metric t) o y)).comp
        (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
          (S.base.metric t) o).continuousAt
  have hcont : Continuous (fun y : M =>
      (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S.base.metric t) o y).toReal ^ 2) := hcontReal.pow 2
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_bound_of_continuousOn
      hcont.continuousOn
  have hint : Integrable (fun y : M =>
      (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S.base.metric t) o y).toReal ^ 2) (z.measureVal t : Measure M) :=
    Integrable.of_bound hcont.aestronglyMeasurable C
      (ae_of_all _ fun y => hC y (mem_univ y))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ho

end H3Moment

/-! ## The first assertion over the actual solution and terminal kernels -/

section ActualW1

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance sec14W1One : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance sec14W1Meas : MeasurableSpace M := borel M

local instance sec14W1Borel : BorelSpace M := ⟨rfl⟩

/-- `W₁` at the slice `u`, in the induced metric of the flow. -/
def W1At {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (u : ℝ) (z z' : TerminalKernel S K) : ℝ :=
  letI : MetricSpace M := inducedMetricSpace (S.base.metric u)
  (wassersteinOne (z.measureVal u) (z'.measureVal u)).toReal

/-- The `W₁`-to-Dirac bound at an `H₃`-centre, as a named `Prop` used by the actual-object
`W₁` theorem. -/
def H3CenterW1Bound {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (t A : ℝ) (z : TerminalKernel S K) (o : M) : Prop :=
  letI : MetricSpace M := inducedMetricSpace (S.base.metric t)
  wassersteinOne (z.measureVal t) (diracProba o) ≤ ENNReal.ofReal A

/-- The first-moment/Cauchy--Schwarz step from an `H₃`-centre to a `W₁` bound, proved from
the second-moment estimate `isH3Center_lintegral_dist_sq_le` and
`wassersteinOne_dirac_le_of_secondMoment`. -/
theorem h3CenterW1Bound_of_isH3Center {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) {t : ℝ} (ht : t < T)
    (o : M) (ho : IsH3Center z t o) :
    H3CenterW1Bound S K t (Real.sqrt (H3Const * (T - t))) z o := by
  let A : ℝ := Real.sqrt (H3Const * (T - t))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hnonneg : 0 ≤ H3Const * (T - t) := mul_nonneg H3Const_pos.le (by linarith)
  have h2 := isH3Center_lintegral_dist_sq_le (T := T) (hT := hT) S K z o ho
  let m : MetricSpace M := inducedMetricSpace (S.base.metric t)
  have h := @wassersteinOne_dirac_le_of_secondMoment M m.toPseudoMetricSpace
    (borel M) sec14W1Borel (by infer_instance : SecondCountableTopology M)
    (z.measureVal t) o (A := A) hA (by
      simpa [A, m, inducedMetricSpace_dist, Real.sq_sqrt hnonneg] using h2)
  simpa [H3CenterW1Bound, m] using h

/-- The first assertion of `prop:distinct-reflected-kernels` over the actual solution and
terminal kernels, with the cross-time contraction as an explicit hypothesis.  This is the
displayed inequality `d_{g(t)}(o,o') ≥ W₁(ν_{z;u},ν_{z';u}) - 2√(H₃(T-t))`
(`paper/generic-type-i.tex`, lines 14775--14782). -/
theorem prop_distinct_reflected_kernels_W1_solution_fixed {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z z' : TerminalKernel S K)
    {u t : ℝ} (_hu : u ∈ Set.Ico 0 T) (ht : t ∈ Set.Ioo u T)
    (o o' : M) (ho : IsH3Center z t o) (ho' : IsH3Center z' t o')
    (hcontract : W1At S K u z z' ≤ W1At S K t z z') :
    W1At S K u z z' - 2 * Real.sqrt (H3Const * (T - t)) ≤
      (riemannianEDistOf (S.base.metric t) o o').toReal := by
  let A : ℝ := Real.sqrt (H3Const * (T - t))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hμ : H3CenterW1Bound S K t A z o := h3CenterW1Bound_of_isH3Center S K z ht.2 o ho
  have hν : H3CenterW1Bound S K t A z' o' := h3CenterW1Bound_of_isH3Center S K z' ht.2 o' ho'
  let m : MetricSpace M := inducedMetricSpace (S.base.metric t)
  have hν' : @wassersteinOne M m.toPseudoMetricSpace (borel M)
      (diracProba o') (z'.measureVal t) ≤ ENNReal.ofReal A := by
    simpa [H3CenterW1Bound, m, wassersteinOne_comm] using hν
  have h := @wassersteinOneReal_sub_two_mul_le_dist M m.toPseudoMetricSpace
    (borel M) sec14W1Borel
    (z.measureVal t) (z'.measureVal t) o o' (A := A) (δ := W1At S K u z z')
    hA hμ hν' hcontract
  simpa [A, W1At, m, inducedMetricSpace_dist] using h

/-- The first conjunct of `prop:distinct-reflected-kernels` as encoded, including the
`z ≠ z'` and measure-difference hypotheses, conditional on the CRT contraction. -/
theorem prop_distinct_reflected_kernels_W1_conjunct_fixed {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z z' : TerminalKernel S K)
    {u t : ℝ} (hu : u ∈ Set.Ico 0 T) (ht : t ∈ Set.Ioo u T)
    (_hne : z ≠ z') (_hmeas : z.measureVal u ≠ z'.measureVal u)
    (hcontract : W1At S K u z z' ≤ W1At S K t z z') :
    ∀ o o' : M, IsH3Center z t o → IsH3Center z' t o' →
      W1At S K u z z' - 2 * Real.sqrt (H3Const * (T - t)) ≤
        (riemannianEDistOf (S.base.metric t) o o').toReal := by
  intro o o' ho ho'
  exact prop_distinct_reflected_kernels_W1_solution_fixed S K z z' hu ht o o' ho ho'
    hcontract

end ActualW1

/-! ## Metric separation of the tube regions -/

section MetricSeparation

variable {X : Type*} [PseudoMetricSpace X]

/-- A metric separation lemma: if two centres are at distance at least `δ - 2A` and two
points are within `A` of their respective centres, then the points are distinct whenever
`4A < δ`.  This is the metric step in the disjointness assertion of
`prop:distinct-reflected-kernels` (lines 14783--14790). -/
theorem ne_of_center_separation {o o' p q : X} {δ A : ℝ}
    (hcenters : δ - 2 * A ≤ dist o o') (hp : dist p o ≤ A) (hq : dist q o' ≤ A)
    (hδ : 4 * A < δ) : p ≠ q := by
  intro hpq
  subst hpq
  have h1 : dist o o' ≤ dist o p + dist p o' := dist_triangle o p o'
  have h2 : dist o p = dist p o := dist_comm o p
  have h3 : dist p o ≤ A := hp
  linarith [dist_nonneg (x := o) (y := o')]

/-- The set form of `ne_of_center_separation`: the two balls of radius `A` about `o` and
`o'` are disjoint when `4A < δ ≤ d(o,o') + 2A`. -/
theorem disjoint_ball_of_center_separation {o o' : X} {δ A : ℝ}
    (hcenters : δ - 2 * A ≤ dist o o') (hδ : 4 * A < δ) :
    Disjoint (Metric.ball o A) (Metric.ball o' A) := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact ne_of_center_separation hcenters hp.le hq.le hδ rfl

/-- The disjointness assertion of `prop:distinct-reflected-kernels` in its faithful metric
form: if the two chart centres are separated by `δ - 2A` on a late tail, the two chart
points are within `A` of their respective centres on the tube `|x| ≤ s^m`, and `4A < δ`,
then the two chart regions are disjoint.  This is exactly the metric step of the paper's
argument (lines 14783--14790), with the chart-to-centre bounds as explicit hypotheses. -/
theorem prop_distinct_reflected_kernels_disjoint_fixed
    {m : ℕ} {c₁ c₂ : ℝ → X} {F₁ F₂ : ℝ → Cylinder → X} {S₀ A δ : ℝ}
    (hδ : 4 * A < δ)
    (hsep : ∀ s : ℝ, S₀ ≤ s → δ - 2 * A ≤ dist (c₁ s) (c₂ s))
    (h₁ : ∀ s : ℝ, S₀ ≤ s → ∀ q : Cylinder, |axial q| ≤ s ^ m →
      dist (F₁ s q) (c₁ s) ≤ A)
    (h₂ : ∀ s : ℝ, S₀ ≤ s → ∀ q : Cylinder, |axial q| ≤ s ^ m →
      dist (F₂ s q) (c₂ s) ≤ A) :
    ∀ s : ℝ, S₀ ≤ s → ∀ q q' : Cylinder,
      |axial q| ≤ s ^ m → |axial q'| ≤ s ^ m → F₁ s q ≠ F₂ s q' := by
  intro s hs q q' hq hq'
  exact ne_of_center_separation (hsep s hs) (h₁ s hs q hq) (h₂ s hs q' hq') hδ

end MetricSeparation

/-! ## The disjointness assertion over the actual chart families -/

section ActualDisjoint

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance sec14DisjOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance sec14DisjMeas : MeasurableSpace M := borel M

local instance sec14DisjBorel : BorelSpace M := ⟨rfl⟩

/-- The chart-to-centre estimate on the tube `|x| ≤ s^m`: every chart point is within `A`
of the kernel's centre at the rescaled slice `s`. -/
def ChartTubeCenterBound (X : CylinderExponents)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 1 one_pos))
    (F : ℝ → Cylinder → M) (center : ℝ → M) (S₀ A : ℝ) : Prop :=
  ∀ s : ℝ, S₀ ≤ s → ∀ q : Cylinder, |axial q| ≤ s ^ X.m →
    (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (rescaledMetric (fun t => S.base.metric t) s) (F s q) (center s)).toReal ≤ A

/-- The centre-separation estimate on a late tail. -/
def ChartCenterSeparation
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 1 one_pos))
    (c₁ c₂ : ℝ → M) (S₀ δ A : ℝ) : Prop :=
  ∀ s : ℝ, S₀ ≤ s →
    δ - 2 * A ≤ (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (rescaledMetric (fun t => S.base.metric t) s) (c₁ s) (c₂ s)).toReal

omit [CompactSpace M] [T2Space M] in
/-- A metric core for the disjointness assertion of `prop:distinct-reflected-kernels`:
if the centres are separated by `δ - 2A` and each tube `|x| ≤ s^m` is within `A` of its
centre, then the two tube images are disjoint.  The chart-to-centre and centre-separation
estimates are explicit hypotheses; deriving them from `HasCoherentChartFamilyData` is the
missing analytic step.  This theorem deliberately has no unused chart arguments. -/
theorem chart_tube_disjoint_of_center_estimates
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 1 one_pos))
    (X : CylinderExponents) (F₁ F₂ : ℝ → Cylinder → M)
    (c₁ c₂ : ℝ → M) {S₀ A δ : ℝ} (hδ : 4 * A < δ)
    (hsep : ChartCenterSeparation S c₁ c₂ S₀ δ A)
    (h₁ : ChartTubeCenterBound X S F₁ c₁ S₀ A)
    (h₂ : ChartTubeCenterBound X S F₂ c₂ S₀ A) :
    ∀ s : ℝ, S₀ ≤ s → ∀ q q' : Cylinder,
      |axial q| ≤ s ^ X.m → |axial q'| ≤ s ^ X.m → F₁ s q ≠ F₂ s q' := by
  intro s hs q q' hq hq' heq
  let g := rescaledMetric (fun t => S.base.metric t) s
  have hsep' := hsep s hs
  have h1' := h₁ s hs q hq
  have h2' := h₂ s hs q' hq'
  have hne₁ : riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      g (c₁ s) (F₁ s q) ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g (c₁ s) (F₁ s q)
  have hne₂ : riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      g (F₁ s q) (c₂ s) ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g (F₁ s q) (c₂ s)
  have htri := riemannianEDistOf_toReal_triangle (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    g (c₁ s) (F₁ s q) (c₂ s) hne₁ hne₂
  have h1'' : (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      g (c₁ s) (F₁ s q)).toReal ≤ A := by
    rwa [riemannianEDistOf_comm] at h1'
  have h2'' : (riemannianEDistOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      g (F₁ s q) (c₂ s)).toReal ≤ A := by
    simpa [g, heq] using h2'
  linarith

end ActualDisjoint

/-! ## The linear-algebra core -/

section AlgebraCore

variable {V W : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- If a family has a dual family with `u i (κ j) = δ_{ij}`, then it is linearly
independent.  This is the algebraic content of the identity intersection pairing in the
proof of `prop:distinct-reflected-kernels` (lines 14800--14812). -/
theorem linearIndependent_of_dual_pairing {n : ℕ} (κ : Fin n → V)
    (u : Fin n → V →ₗ[ZMod 2] ZMod 2)
    (h : ∀ i j, u i (κ j) = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) κ := by
  rw [linearIndependent_iff']
  intro s g hsum k hk
  have hcongr := congrArg (u k) hsum
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hcongr
  have hsingle : ∑ i ∈ s, g i * (u k (κ i)) = g k := by
    rw [Finset.sum_eq_single k]
    · simp [h]
    · intro i _ hik
      have hki : k ≠ i := fun hki => hik hki.symm
      simp [h, hki]
    · intro hknot
      exact absurd hk hknot
  simpa [hsingle] using hcongr

/-- A linearly independent family of `n` vectors has `n` at most the finrank. -/
theorem finrank_ge_of_linearIndependent {n : ℕ} (κ : Fin n → V)
    [Module.Finite (ZMod 2) V] (hκ : LinearIndependent (ZMod 2) κ) :
    n ≤ Module.finrank (ZMod 2) V := by
  simpa using hκ.fintype_card_le_finrank

/-- A linearly independent family of `n` vectors in a module is the image of the standard
module under a linear map which has a left inverse: the direct-summand assertion of
`prop:distinct-reflected-kernels` (lines 14802--14812) in its algebraic form. -/
theorem exists_projection_section_of_linearIndependent {n : ℕ} (κ : Fin n → V)
    (hκ : LinearIndependent (ZMod 2) κ) :
    ∃ (proj : V →ₗ[ZMod 2] (Fin n → ZMod 2))
      (sect : (Fin n → ZMod 2) →ₗ[ZMod 2] V), proj.comp sect = LinearMap.id := by
  let sect : (Fin n → ZMod 2) →ₗ[ZMod 2] V := Fintype.linearCombination (ZMod 2) κ
  have hinj : Function.Injective sect :=
    (linearIndependent_iff_injective_fintypeLinearCombination).mp hκ
  obtain ⟨proj, hproj⟩ :=
    LinearMap.exists_leftInverse_of_injective sect (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨proj, sect, hproj⟩

/-- The direct-summand assertion transferred across a linear equivalence (the Poincaré
duality `H₂(M;F₂) ≃ H₁(M;F₂)` in the application). -/
theorem direct_summand_of_linearIndependent_of_equiv {n : ℕ} (κ : Fin n → V)
    [Module.Finite (ZMod 2) V] [Module.Finite (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (hκ : LinearIndependent (ZMod 2) κ) :
    n ≤ Module.finrank (ZMod 2) W ∧
      ∃ (proj : W →ₗ[ZMod 2] (Fin n → ZMod 2))
        (sect : (Fin n → ZMod 2) →ₗ[ZMod 2] W), proj.comp sect = LinearMap.id := by
  have hκfin : n ≤ Module.finrank (ZMod 2) V := finrank_ge_of_linearIndependent κ hκ
  obtain ⟨proj, sect, hcomp⟩ := exists_projection_section_of_linearIndependent κ hκ
  refine ⟨?_, ?_⟩
  · rw [← e.finrank_eq]
    exact hκfin
  · refine ⟨proj.comp e.symm.toLinearMap, e.toLinearMap.comp sect, ?_⟩
    apply LinearMap.ext
    intro x
    simpa [LinearMap.comp_apply] using congrArg (fun f => f x) hcomp

/-- The implication that the old encoding of the third conjunct of
`PropDistinctReflectedKernelsStatement` used ("`Function.Injective κ → LinearIndependent κ`")
is false in general: three distinct vectors in a two-dimensional `ZMod 2`-module need not
be linearly independent.  The repaired clause states linear independence directly, so this
is a counterexample to the old encoding only. -/
theorem not_injective_linearIndependent_counterexample :
    ∃ κ : Fin 3 → (Fin 2 → ZMod 2), Function.Injective κ ∧
      ¬ LinearIndependent (ZMod 2) κ := by
  let e0 : Fin 2 → ZMod 2 := ![1, 0]
  let e1 : Fin 2 → ZMod 2 := ![0, 1]
  let κ : Fin 3 → (Fin 2 → ZMod 2) := ![e0, e1, e0 + e1]
  refine ⟨κ, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [κ, e0, e1] at hij ⊢
  · intro hind
    rw [linearIndependent_iff'] at hind
    have hsum : ∑ i : Fin 3, (fun _ => (1 : ZMod 2)) i • κ i = 0 := by
      rw [Fin.sum_univ_three]
      funext j
      fin_cases j <;> decide
    have h := hind Finset.univ (fun _ => (1 : ZMod 2)) hsum 0 (Finset.mem_univ 0)
    exact one_ne_zero h

end AlgebraCore

/-! ## The finite-dimensional implicit-function graph core -/

section GraphIFT

/-- Decomposition of a linear functional on `E × ℝ` along the axial direction. -/
lemma graphDeriv_decomp {m : ℕ} (D : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ)
    (q : EuclideanSpace ℝ (Fin m)) (x : ℝ) :
    D (q, x) = D (q, 0) + x * D (0, 1) := by
  have hp : (q, x) = (q, 0) + x • ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul]
  simp

/-- The linear map `(q,x) ↦ (q, D(q,x))`. -/
def graphDerivLinearMap {m : ℕ} (D : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun p := (p.1, D p)
  map_add' p q := by
    ext <;> simp [map_add]
  map_smul' c p := by
    ext <;> simp [map_smul]

/-- The linear equivalence `(q,x) ↦ (q, D(q,x))` used by the implicit-function theorem for a
scalar equation with nonzero axial derivative. -/
def graphDerivEquiv {m : ℕ} (D : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ)
    (hD : D (0, 1) ≠ 0) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
  let L := graphDerivLinearMap D
  have hbij : Function.Bijective L := by
    constructor
    · intro p q h
      change (p.1, D p) = (q.1, D q) at h
      have h1 : p.1 = q.1 := congrArg (fun z => z.1) h
      have h2 : D (p.1, p.2) = D (q.1, q.2) := congrArg (fun z => z.2) h
      have hp := graphDeriv_decomp D p.1 p.2
      have hq := graphDeriv_decomp D q.1 q.2
      rw [hp, hq, h1] at h2
      have h2' : p.2 * D (0, 1) = q.2 * D (0, 1) := by linarith
      have h2'' : p.2 = q.2 := mul_right_cancel₀ hD h2'
      exact Prod.ext h1 h2''
    · intro r
      refine ⟨(r.1, (r.2 - D (r.1, 0)) / D (0, 1)), ?_⟩
      ext
      · rfl
      · change D (r.1, (r.2 - D (r.1, 0)) / D (0, 1)) = r.2
        rw [graphDeriv_decomp]
        field_simp [hD]
        ring
  (LinearEquiv.ofBijective L hbij).toContinuousLinearEquivOfContinuous
    (LinearMap.continuous_of_finiteDimensional L)

/-- The graph-parametrization core of the implicit-function theorem: a `C^∞` scalar equation
`Ψ(q,x) = Ψ(q₀,x₀)` with nonzero axial derivative at `(q₀,x₀)` is locally the graph of a
`C^∞` function `x = φ(q)`.  This is proved from the project's quantitative finite-dimensional
inverse-function theorem `FiniteDimensionalIFT.exists_contDiffOn_right_inverse_ball`, applied
to `(q,x) ↦ (q, Ψ(q,x))`; it is the local graph construction used by
`lem:free-material-graph` (paper lines 14618--14635). -/
theorem exists_local_graph_of_contDiffOn
    {m : ℕ} {Ψ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    {q₀ : EuclideanSpace ℝ (Fin m)} {x₀ : ℝ}
    (hU : IsOpen U) (ha : (q₀, x₀) ∈ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hderiv : HasFDerivAt Ψ (fderiv ℝ Ψ (q₀, x₀)) (q₀, x₀))
    (hx : fderiv ℝ Ψ (q₀, x₀) (0, 1) ≠ 0) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin m))) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
      IsOpen V ∧ q₀ ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ φ q₀ = x₀ ∧
        (∀ q ∈ V, (q, φ q) ∈ U) ∧
        (∀ q ∈ V, Ψ (q, φ q) = Ψ (q₀, x₀)) := by
  let c : ℝ := Ψ (q₀, x₀)
  let f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun p => (p.1, Ψ p - c)
  let D := fderiv ℝ Ψ (q₀, x₀)
  let e : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin m) × ℝ) := graphDerivEquiv D hx
  have hf_smooth : ContDiffOn ℝ ∞ f U := by
    refine ContDiffOn.prodMk contDiffOn_fst ?_
    exact hΨ.sub contDiffOn_const
  have hf_deriv : HasFDerivAt f (e : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × ℝ)) (q₀, x₀) := by
    have h : HasFDerivAt f
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).prod D) (q₀, x₀) :=
      hasFDerivAt_fst.prodMk (hderiv.sub_const c)
    have heq : (e : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin m) × ℝ)) =
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).prod D := by
      ext p <;> rfl
    rwa [heq]
  obtain ⟨δ, hδ, g, hg_smooth, hg_a, hright, hg_mem⟩ :=
    FiniteDimensionalIFT.exists_contDiffOn_right_inverse_ball
      (f := f) (U := U) (V := U) (a := (q₀, x₀)) hU ha hU ha hf_smooth e hf_deriv
  let emb : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × ℝ := fun q => (q, 0)
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun q => (g (emb q)).2
  have hemb_smooth : ContDiffOn ℝ ∞ emb (Metric.ball q₀ δ) := by
    exact ContDiffOn.prodMk
      (contDiffOn_id : ContDiffOn ℝ ∞ (id : EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m)) (Metric.ball q₀ δ)) contDiffOn_const
  have hg_emb : ContDiffOn ℝ ∞ (g ∘ emb) (Metric.ball q₀ δ) := by
    refine hg_smooth.comp hemb_smooth ?_
    intro q hq
    simpa [emb, f, c] using hq
  have hφ_smooth : ContDiffOn ℝ ∞ φ (Metric.ball q₀ δ) := hg_emb.snd
  refine ⟨Metric.ball q₀ δ, φ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    hφ_smooth, ?_, ?_, ?_⟩
  · have hga : g (emb q₀) = (q₀, x₀) := by
      simpa [emb, f, c] using hg_a
    simp [φ, hga]
  · intro q hq
    have hq' : emb q ∈ Metric.ball (f (q₀, x₀)) δ := by
      simpa [emb, f, c] using hq
    have hmem : g (emb q) ∈ U := hg_mem (emb q) hq'
    have hqeq : g (emb q) = (q, φ q) := by
      have hright' := hright (emb q) hq'
      have hfirst : (g (emb q)).1 = q := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin m) × ℝ => z.1) hright'
        simpa [f, emb] using this
      exact Prod.ext hfirst rfl
    rwa [hqeq] at hmem
  · intro q hq
    have hq' : emb q ∈ Metric.ball (f (q₀, x₀)) δ := by
      simpa [emb, f, c] using hq
    have hright' := hright (emb q) hq'
    have hfirst : (g (emb q)).1 = q := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin m) × ℝ => z.1) hright'
      simpa [f, emb] using this
    have hsecond : Ψ (g (emb q)) - c = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin m) × ℝ => z.2) hright'
      simpa [f, emb] using this
    have hgeq : g (emb q) = (q, φ q) := Prod.ext hfirst rfl
    rw [hgeq] at hsecond
    simpa [c] using sub_eq_zero.mp hsecond

/-- The dimension-`2` form of `exists_local_graph_of_contDiffOn`: the local graph
parametrization of a `C^∞` material-height equation in a spherical chart.  This is the
implicit-function-theorem core of `lem:free-material-graph`; the global material graph and
its `C²`/forced-axis bounds need the contraction argument, which is not formalized here. -/
theorem lem_free_material_graph_local_ift
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {q₀ : EuclideanSpace ℝ (Fin 2)} {x₀ : ℝ}
    (hU : IsOpen U) (ha : (q₀, x₀) ∈ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hderiv : HasFDerivAt Ψ (fderiv ℝ Ψ (q₀, x₀)) (q₀, x₀))
    (hx : fderiv ℝ Ψ (q₀, x₀) (0, 1) ≠ 0) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen V ∧ q₀ ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ φ q₀ = x₀ ∧
        (∀ q ∈ V, (q, φ q) ∈ U) ∧
        (∀ q ∈ V, Ψ (q, φ q) = Ψ (q₀, x₀)) :=
  exists_local_graph_of_contDiffOn hU ha hΨ hderiv hx

end GraphIFT

/-! ## The linear-independence conclusions of `prop:distinct-reflected-kernels` -/

section DistinctKernelsAlgebra

variable {M : Type u} [TopologicalSpace M]

/-- The linear independence of `n` reflected plane classes from the identity intersection
pairing `⟨u_i, κ_j⟩ = δ_{ij}` (`paper/generic-type-i.tex`, lines 14800--14812). -/
theorem prop_distinct_reflected_kernels_linear_independence_fixed {n : ℕ}
    (κ : Fin n → ModTwoClass M 2)
    (u : Fin n → ModTwoClass M 2 →ₗ[ZMod 2] ZMod 2)
    (hpair : ∀ i j, u i (κ j) = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) κ :=
  linearIndependent_of_dual_pairing κ u hpair

/-- The algebraic core of the direct-summand and finrank conclusion of
`prop:distinct-reflected-kernels` (`paper/generic-type-i.tex`, lines 14802--14812): under
linear independence of the plane classes and an explicit linear equivalence
`H₂(M;F₂) ≃ H₁(M;F₂)` (Poincaré duality), the finrank bound and the projection/section
follow.  The Poincaré-duality equivalence and the integral `(ℤ/2)^n` summand are not proved
here; this is deliberately labelled an algebraic core, not the full statement. -/
theorem prop_distinct_reflected_kernels_direct_summand_algebraic_core {n : ℕ}
    (κ : Fin n → ModTwoClass M 2)
    [Module.Finite (ZMod 2) (ModTwoClass M 2)]
    [Module.Finite (ZMod 2) (ModTwoClass M 1)]
    (e : ModTwoClass M 2 ≃ₗ[ZMod 2] ModTwoClass M 1)
    (hκ : LinearIndependent (ZMod 2) κ) :
    n ≤ Module.finrank (ZMod 2) (ModTwoClass M 1) ∧
      ∃ (proj : ModTwoClass M 1 →ₗ[ZMod 2] (Fin n → ZMod 2))
        (sect : (Fin n → ZMod 2) →ₗ[ZMod 2] ModTwoClass M 1),
        proj.comp sect = LinearMap.id :=
  direct_summand_of_linearIndependent_of_equiv κ e hκ

end DistinctKernelsAlgebra

/-! ## The connected-sum predicate -/

section ConnectedSum

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] in
/-- The `n = 0` case of `IsConnectedSumOfProjectivePlanes`: a connected closed manifold is
the connected sum of zero copies of `ℝP³` and itself.  This sanity lemma shows that the
predicate is not vacuous at `n = 0`. -/
theorem isConnectedSumOfProjectivePlanes_zero :
    IsConnectedSumOfProjectivePlanes (M := M) 0 := by
  refine ⟨Fin.elim0, ?_, ?_, ?_⟩
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0
  · simpa using isConnected_univ

/-- Exact deck descent of the material graph from `IsQuotientTubeEmbedding` and exact graph
characterization on the late tube (`paper/generic-type-i.tex:14640--14643`):
* on `.product`, the deck action is trivial (no antipodal parity constraint on `φ`);
* on `.projective`, `φ_s(-ω) = φ_s(ω)` (exact evenness);
* on `.reflected`, `φ_s(-ω) = -φ_s(ω)` (exact oddness). -/
theorem materialGraph_exact_deck_descent
    {M : Type u} [TopologicalSpace M]
    (X : CylinderExponents) (F : ℝ → Cylinder → M) (J c : ℝ) (kind : CylinderType)
    (SigmaSet : Set M) (φ : ℝ → SphereTensor 0)
    (hQemb : IsQuotientTubeEmbedding X F J c kind)
    (hinTube : ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere, (q, tensor0Fun (φ s) q) ∈ axialTube c X.m s)
    (hgraph_mem : ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere, F s (q, tensor0Fun (φ s) q) ∈ SigmaSet)
    (hgraph_uniq : ∀ s : ℝ, J ≤ s → ∀ p ∈ axialTube c X.m s, F s p ∈ SigmaSet →
      axial p = tensor0Fun (φ s) p.1) :
    (∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
      axial (kind.deck (q, tensor0Fun (φ s) q)) =
        tensor0Fun (φ s) (kind.deck (q, tensor0Fun (φ s) q)).1) ∧
    (kind = CylinderType.projective →
      ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
        tensor0Fun (φ s) (sphereAntipode q) = tensor0Fun (φ s) q) ∧
    (kind = CylinderType.reflected →
      ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
        tensor0Fun (φ s) (sphereAntipode q) = -tensor0Fun (φ s) q) ∧
    (kind = CylinderType.product →
      ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
        kind.deck (q, tensor0Fun (φ s) q) = (q, tensor0Fun (φ s) q)) := by
  have hdeck_graph : ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
      axial (kind.deck (q, tensor0Fun (φ s) q)) =
        tensor0Fun (φ s) (kind.deck (q, tensor0Fun (φ s) q)).1 := by
    intro s hs q
    have hp_tube : (q, tensor0Fun (φ s) q) ∈ axialTube c X.m s := hinTube s hs q
    have hdp_tube : kind.deck (q, tensor0Fun (φ s) q) ∈ axialTube c X.m s :=
      axialTube_deck_invariant kind c X.m s hp_tube
    have hdp_mem : F s (kind.deck (q, tensor0Fun (φ s) q)) ∈ SigmaSet := by
      rw [(hQemb s hs).1 (q, tensor0Fun (φ s) q) hp_tube]
      exact hgraph_mem s hs q
    exact hgraph_uniq s hs (kind.deck (q, tensor0Fun (φ s) q)) hdp_tube hdp_mem
  refine ⟨hdeck_graph, ?_, ?_, ?_⟩
  · intro hk s hs q
    have h := hdeck_graph s hs q
    subst hk
    simpa [CylinderType.deck, projectiveMap, sphereAntipode, axial] using h.symm
  · intro hk s hs q
    have h := hdeck_graph s hs q
    subst hk
    simpa [CylinderType.deck, reflectedMap, sphereAntipode, axial] using h.symm
  · intro hk s hs q
    subst hk
    rfl

/-- Exact deck descent of the material graph directly from `IsQuotientTubeEmbedding` and
uniqueness of tube-bounded material trajectories (`paper/generic-type-i.tex:14640--14643`):
for every graph point `(ω, φ_s(ω))`, the deck-transformed trajectory `t ↦ kind.deck (γ t)`
remains in `axialTube c X.m t` and projects to the same fixed physical point in `M`, so
trajectory uniqueness forces `(kind.deck (ω, φ_s(ω)))` onto the graph. -/
theorem materialGraph_exact_descent_of_trajectory_uniqueness
    {M : Type u} [TopologicalSpace M]
    (X : CylinderExponents) (F : ℝ → Cylinder → M) (J c : ℝ) (kind : CylinderType)
    (φ : ℝ → SphereTensor 0)
    (hQemb : IsQuotientTubeEmbedding X F J c kind)
    (hTrajExists : ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
      ∃ γ : ℝ → Cylinder,
        γ s = (q, tensor0Fun (φ s) q) ∧
        (∀ t : ℝ, J ≤ t → γ t ∈ axialTube c X.m t) ∧
        (∀ t : ℝ, J ≤ t → axial (γ t) = tensor0Fun (φ t) (γ t).1) ∧
        (∀ t : ℝ, J ≤ t → F t (γ t) = F s (q, tensor0Fun (φ s) q)))
    (hTrajUniq : ∀ (p : M) (γ η : ℝ → Cylinder),
      (∀ t : ℝ, J ≤ t → γ t ∈ axialTube c X.m t ∧ F t (γ t) = p ∧
        axial (γ t) = tensor0Fun (φ t) (γ t).1) →
      (∀ t : ℝ, J ≤ t → η t ∈ axialTube c X.m t ∧ F t (η t) = p) →
      ∀ t : ℝ, J ≤ t → axial (η t) = tensor0Fun (φ t) (η t).1) :
    (kind = CylinderType.projective →
      ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
        tensor0Fun (φ s) (sphereAntipode q) = tensor0Fun (φ s) q) ∧
    (kind = CylinderType.reflected →
      ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
        tensor0Fun (φ s) (sphereAntipode q) = -tensor0Fun (φ s) q) ∧
    (kind = CylinderType.product →
      ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
        kind.deck (q, tensor0Fun (φ s) q) = (q, tensor0Fun (φ s) q)) := by
  have hdeck_graph : ∀ s : ℝ, J ≤ s → ∀ q : CylinderSphere,
      axial (kind.deck (q, tensor0Fun (φ s) q)) =
        tensor0Fun (φ s) (kind.deck (q, tensor0Fun (φ s) q)).1 := by
    intro s hs q
    obtain ⟨γ, hγs, hγtube, hγgraph, hγphys⟩ := hTrajExists s hs q
    let η : ℝ → Cylinder := fun t => kind.deck (γ t)
    have hη : ∀ t : ℝ, J ≤ t →
        η t ∈ axialTube c X.m t ∧ F t (η t) = F s (q, tensor0Fun (φ s) q) := by
      intro t ht
      refine ⟨axialTube_deck_invariant kind c X.m t (hγtube t ht), ?_⟩
      rw [show η t = kind.deck (γ t) from rfl, (hQemb t ht).1 (γ t) (hγtube t ht)]
      exact hγphys t ht
    have hη_graph := hTrajUniq (F s (q, tensor0Fun (φ s) q)) γ η
      (fun t ht => ⟨hγtube t ht, hγphys t ht, hγgraph t ht⟩) hη s hs
    simpa [η, hγs] using hη_graph
  refine ⟨?_, ?_, ?_⟩
  · intro hk s hs q
    have h := hdeck_graph s hs q
    subst hk
    simpa [CylinderType.deck, projectiveMap, sphereAntipode, axial] using h.symm
  · intro hk s hs q
    have h := hdeck_graph s hs q
    subst hk
    simpa [CylinderType.deck, reflectedMap, sphereAntipode, axial] using h.symm
  · intro hk s hs q
    subst hk
    rfl

/-- Three-model regression for exact material-graph descent (`s34`):
* `.product` has trivial deck action and admits a concrete graph `φ(ω) = ω₀ + 1` that is neither
  even nor odd;
* `.projective` forces exact evenness `φ(-ω) = φ(ω)`;
* `.reflected` forces exact oddness `φ(-ω) = -φ(ω)`. -/
theorem materialGraph_descent_three_models_regression :
    (∃ f : CylinderSphere → ℝ,
      (∀ q : CylinderSphere,
        axial (CylinderType.product.deck (q, f q)) = f (CylinderType.product.deck (q, f q)).1) ∧
      (∃ q : CylinderSphere, f (sphereAntipode q) ≠ f q) ∧
      (∃ q : CylinderSphere, f (sphereAntipode q) ≠ -f q)) ∧
    (∀ f : CylinderSphere → ℝ,
      (∀ q : CylinderSphere,
        axial (CylinderType.projective.deck (q, f q)) =
          f (CylinderType.projective.deck (q, f q)).1) ↔
        ∀ q : CylinderSphere, f (sphereAntipode q) = f q) ∧
    (∀ f : CylinderSphere → ℝ,
      (∀ q : CylinderSphere,
        axial (CylinderType.reflected.deck (q, f q)) =
          f (CylinderType.reflected.deck (q, f q)).1) ↔
        ∀ q : CylinderSphere, f (sphereAntipode q) = -f q) := by
  let q0vec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  have hq0_mem : q0vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [q0vec, Fin.sum_univ_three]
  let q0 : CylinderSphere := ⟨q0vec, hq0_mem⟩
  refine ⟨⟨fun q => (q : EuclideanSpace ℝ (Fin 3)) 0 + 1, fun _ => rfl, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨q0, ?_⟩
    change (-(q0 : EuclideanSpace ℝ (Fin 3))) 0 + 1 ≠ (q0 : EuclideanSpace ℝ (Fin 3)) 0 + 1
    simp [q0, q0vec]
    norm_num
  · refine ⟨q0, ?_⟩
    change (-(q0 : EuclideanSpace ℝ (Fin 3))) 0 + 1 ≠ -((q0 : EuclideanSpace ℝ (Fin 3)) 0 + 1)
    simp [q0, q0vec]
    norm_num
  · intro f
    simp [CylinderType.deck, projectiveMap, sphereAntipode, axial, eq_comm]
  · intro f
    simp [CylinderType.deck, reflectedMap, sphereAntipode, axial, eq_comm]

/-- Regression for the certified late-tail domain of `IsMaterialPoint`, `materialSurface`, and
`ForcedAxisBound` (`s35`):
1. perturbing a chart family arbitrarily before onset `s < J` and outside the certified tube
   `axialTube cstar X.m s` leaves `IsMaterialPoint X · J cstar` and `materialSurface X · J cstar`
   strictly unchanged;
2. a concrete perturbation differing everywhere for `s < J` and everywhere outside
   `axialTube cstar X.m s` preserves `IsMaterialPoint` and `materialSurface` on `M = Bool`;
3. a path lying on or outside the boundary `|axial (z v)| = cstar * v ^ X.m` does NOT satisfy the
   tube hypothesis of `ForcedAxisBound X J cstar` (no caller-chosen `c` can inflate the tube). -/
theorem materialPoint_and_forcedAxis_domain_regression
    (X : CylinderExponents) (J cstar : ℝ) (hJ : 0 < J) (hcstar : 0 < cstar) :
    (∀ {N : Type u} (F F' : ℝ → Cylinder → N),
      (∀ s : ℝ, J ≤ s → ∀ q ∈ axialTube cstar X.m s, F s q = F' s q) →
      (∀ p : N, IsMaterialPoint X F J cstar p ↔ IsMaterialPoint X F' J cstar p) ∧
      materialSurface X F J cstar = materialSurface X F' J cstar) ∧
    (let F : ℝ → Cylinder → Bool := fun _ _ => true
     let F' : ℝ → Cylinder → Bool := fun s q =>
       if J ≤ s ∧ |axial q| < cstar * s ^ X.m then true else false
     (∀ s : ℝ, s < J → ∀ q : Cylinder, F s q ≠ F' s q) ∧
     (∀ s : ℝ, ∀ q : Cylinder, q ∉ axialTube cstar X.m s → F s q ≠ F' s q) ∧
     IsMaterialPoint X F J cstar true ∧
     IsMaterialPoint X F' J cstar true ∧
     ¬ IsMaterialPoint X F J cstar false ∧
     ¬ IsMaterialPoint X F' J cstar false) ∧
    (let q0 : CylinderSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
     let z : ℝ → Cylinder := fun v => (q0, cstar * v ^ X.m)
     ¬ ∀ v ∈ Set.Icc J (J + 1), z v ∈ axialTube cstar X.m v) := by
  refine ⟨fun F F' hEq =>
      ⟨isMaterialPoint_congr_on_certified_tube X F F' J cstar hEq,
       materialSurface_congr_on_certified_tube X F F' J cstar hEq⟩, ?_, ?_⟩
  · dsimp only
    let F : ℝ → Cylinder → Bool := fun _ _ => true
    let F' : ℝ → Cylinder → Bool := fun s q =>
      if J ≤ s ∧ |axial q| < cstar * s ^ X.m then true else false
    have hEq : ∀ s : ℝ, J ≤ s → ∀ q ∈ axialTube cstar X.m s, F s q = F' s q := by
      intro s hs q hq
      have hq' : |axial q| < cstar * s ^ X.m := hq
      simp [F, F', hs, hq']
    have hF_true : IsMaterialPoint X F J cstar true := by
      intro s hs
      let q0 : CylinderSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
      have hpos : 0 < cstar * s ^ X.m := mul_pos hcstar (pow_pos (lt_of_lt_of_le hJ hs) X.m)
      refine ⟨(q0, 0), ?_, rfl⟩
      change |(0 : ℝ)| < cstar * s ^ X.m
      simpa using hpos
    have hF_false : ¬ IsMaterialPoint X F J cstar false := by
      intro hf
      obtain ⟨_, _, hEqF⟩ := hf J le_rfl
      cases hEqF
    refine ⟨?_, ?_, hF_true,
      (isMaterialPoint_congr_on_certified_tube X F F' J cstar hEq true).mp hF_true,
      hF_false,
      fun h => hF_false ((isMaterialPoint_congr_on_certified_tube X F F' J cstar hEq false).mpr h)⟩
    · intro s hs q
      simp [not_le.mpr hs]
    · intro s q hq
      have hnot : ¬ |axial q| < cstar * s ^ X.m := hq
      simp [hnot]
  · dsimp only
    intro h
    have hJmem : J ∈ Set.Icc J (J + 1) := ⟨le_rfl, by linarith⟩
    have hlt : |cstar * J ^ X.m| < cstar * J ^ X.m := h J hJmem
    have hpos : 0 < cstar * J ^ X.m := mul_pos hcstar (pow_pos hJ X.m)
    rw [abs_of_pos hpos] at hlt
    exact lt_irrefl _ hlt

/-! ## Table (e): Lifting a reflected chart to `OrientationDoubleCover M` and applying
`lem:reflected-plane-class` (`s36`) -/

section ReflectedLiftAndClass

open DifferentialGeometry.ProjectiveSpace
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
  (ThreeSpace ThreeModel TangentOrientationSection)

/-- The canonical global `ManifoldOrientation` on `OrientationDoubleCover M` induced by
`tangentOrientationCanonical`. -/
noncomputable def orientationDoubleCover_manifoldOrientation
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] :
    ManifoldOrientation ThreeModel (OrientationDoubleCover M) 3 :=
  Classical.choose (exists_manifoldOrientation_eq_of_compatibleOrientation
    (I := ThreeModel) (M := OrientationDoubleCover M) threeSpace_finrank
    (tangentOrientationCanonical (M := M) threeSpace_finrank)
    (tangentOrientationCanonical_compatible (M := M) threeSpace_finrank))

theorem orientationDoubleCover_manifoldOrientation_eq
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] :
    (orientationDoubleCover_manifoldOrientation M).orientation =
      tangentOrientationCanonical (M := M) threeSpace_finrank :=
  Classical.choose_spec (exists_manifoldOrientation_eq_of_compatibleOrientation
    (I := ThreeModel) (M := OrientationDoubleCover M) threeSpace_finrank
    (tangentOrientationCanonical (M := M) threeSpace_finrank)
    (tangentOrientationCanonical_compatible (M := M) threeSpace_finrank))

private def realNegDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := Equiv.neg ℝ
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

private def cylinderReflectedDiffeomorph :
    Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder :=
  sphereAntipodalDiffeomorph.prodCongr realNegDiffeomorph

private theorem cylinderReflectedDiffeomorph_apply (p : Cylinder) :
    cylinderReflectedDiffeomorph p = CylinderType.reflected.deck p := rfl

private theorem cylinderReflectedDiffeomorph_mfderiv (p : Cylinder)
    (v : TangentSpace CylinderModel p) :
    mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p v =
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipodalDiffeomorph p.1 v.1, -v.2) := by
  change mfderiv CylinderModel CylinderModel
    (Prod.map sphereAntipodalDiffeomorph realNegDiffeomorph) p v = _
  rw [mfderiv_prodMap
    (sphereAntipodalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (realNegDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  have hneg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) realNegDiffeomorph p.2 v.2 = -v.2 := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⇑(-ContinuousLinearMap.id ℝ ℝ)) p.2 v.2 = -v.2
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  exact Prod.ext rfl hneg

private theorem three_orientation_eq_of_two_neg
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b₀ b₁ : Module.Basis (Fin 3) ℝ V)
    (h0 : b₁ 0 = b₀ 0) (h1 : b₁ 1 = -(b₀ 1)) (h2 : b₁ 2 = -(b₀ 2)) :
    b₁.orientation = b₀.orientation := by
  have hdet : b₀.det b₁ = 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, h0, h1, h2]
  exact ((b₀.orientation_eq_iff_det_pos b₁).mpr (by rw [hdet]; norm_num)).symm

/-- **Unconditional lift of a reflected cylindrical chart to `OrientationDoubleCover M` (`s36`)**:
given a smooth immersion `F_J : Cylinder → M` that is invariant under the orientation-preserving
reflected involution `(ω, x) ↦ (-ω, -x)` and has exact reflected deck-orbit fibers on
`centralSection`, `F_J` lifts to a smooth map `Fhat : Cylinder → OrientationDoubleCover M` that
is invariant under `CylinderType.reflected.deck` everywhere on `Cylinder`, and whose central
section `Fhat '' centralSection` is a smooth embedded projective plane in the closed orientable
3-manifold `OrientationDoubleCover M` (`paper/generic-type-i.tex:14759--14768`). -/
theorem reflectedChart_lifted_embeddedProjectivePlane
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (F_J : Cylinder → M)
    (hF_J : ContMDiff CylinderModel ThreeModel ∞ F_J)
    (hinj_J : ∀ p : Cylinder, Function.Injective (mfderiv CylinderModel ThreeModel F_J p))
    (hdeck_J : ∀ p : Cylinder, F_J (CylinderType.reflected.deck p) = F_J p)
    (hfib_J : ∀ p ∈ centralSection, ∀ q ∈ centralSection,
      F_J p = F_J q → p = q ∨ p = CylinderType.reflected.deck q) :
    ∃ Fhat : Cylinder → OrientationDoubleCover M,
      ContMDiff CylinderModel ThreeModel ∞ Fhat ∧
      (∀ p : Cylinder, orientationDoubleCoverProj M (Fhat p) = F_J p) ∧
      (∀ p : Cylinder, Fhat (CylinderType.reflected.deck p) = Fhat p) ∧
      IsEmbeddedProjectivePlane (M := OrientationDoubleCover M) (Fhat '' centralSection) := by
  have _ : SimplyConnectedSpace Cylinder := by
    let e : ContinuousMap.HomotopyEquiv Cylinder CylinderSphere :=
      { toFun := ⟨Prod.fst, continuous_fst⟩
        invFun := ⟨fun p => (p, (0 : ℝ)), continuous_id.prodMk continuous_const⟩
        left_inv := Nonempty.intro
          { toFun := fun tp => (tp.2.1, (tp.1 : ℝ) * tp.2.2)
            continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_snd.comp continuous_snd))
            map_zero_left := fun p => by simp
            map_one_left := fun p => by simp }
        right_inv := Nonempty.intro (ContinuousMap.Homotopy.refl _) }
    exact e.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace Cylinder :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners
      CylinderModel
  have hcov : IsCoveringMap (orientationDoubleCoverProj M) :=
    tangentOrientationProjection_isCoveringMap threeSpace_finrank
  let p0 : Cylinder := (sphereEquator 0, (0 : ℝ))
  obtain ⟨n0, hn0⟩ := orientationDoubleCoverProj_surjective M (F_J p0)
  obtain ⟨FhatC, ⟨hFhat_p0, hFhat_proj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts ⟨F_J, hF_J.continuous⟩ p0 n0 hn0
  let Fhat : Cylinder → OrientationDoubleCover M := FhatC
  have hFhat_cont : Continuous Fhat := FhatC.continuous
  have hproj : ∀ p : Cylinder, orientationDoubleCoverProj M (Fhat p) = F_J p :=
    fun p => congrFun hFhat_proj p
  have hFhat_sm : ContMDiff CylinderModel ThreeModel ∞ Fhat := by
    intro p
    obtain ⟨Ψ, hΨ_src, hΨ_eq, hΨ_proj⟩ :=
      exists_localInverse_orientationDoubleCoverProj M (Fhat p)
    have hW_open : IsOpen (F_J ⁻¹' Ψ.source) := Ψ.open_source.preimage hF_J.continuous
    have hp_W : p ∈ F_J ⁻¹' Ψ.source := by
      simpa [Set.mem_preimage, hproj p] using hΨ_src
    let W0 : Set Cylinder := connectedComponentIn (F_J ⁻¹' Ψ.source) p
    have hW0_sub : W0 ⊆ F_J ⁻¹' Ψ.source := connectedComponentIn_subset _ _
    have hW0_open : IsOpen W0 := hW_open.connectedComponentIn
    have hW0_conn : IsPreconnected W0 := isPreconnected_connectedComponentIn
    have hp_W0 : p ∈ W0 := mem_connectedComponentIn hp_W
    have hcomp_eq : W0.EqOn (orientationDoubleCoverProj M ∘ Fhat)
        (orientationDoubleCoverProj M ∘ (Ψ ∘ F_J)) := by
      intro q hq
      simp only [Function.comp_apply, hproj q]
      exact (hΨ_proj (F_J q) (hW0_sub hq)).symm
    have hpeq : Fhat p = (Ψ ∘ F_J) p := by
      simp only [Function.comp_apply, ← hproj p, hΨ_eq]
    have hΨF_cont : ContinuousOn (Ψ ∘ F_J) W0 :=
      (Ψ.contMDiffOn.continuousOn).comp hF_J.continuous.continuousOn hW0_sub
    have hEqOn : W0.EqOn Fhat (Ψ ∘ F_J) :=
      hcov.eqOn_of_comp_eqOn hW0_conn hFhat_cont.continuousOn hΨF_cont
        hcomp_eq hp_W0 hpeq
    have hev : Fhat =ᶠ[𝓝 p] (Ψ ∘ F_J) :=
      Filter.eventuallyEq_of_mem (hW0_open.mem_nhds hp_W0) hEqOn
    have hΨ_at : ContMDiffAt ThreeModel ThreeModel ∞ Ψ (F_J p) :=
      Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hp_W)
    exact ((hΨ_at.comp p hF_J.contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hFhat_inj : ∀ p : Cylinder,
      Function.Injective (mfderiv CylinderModel ThreeModel Fhat p) := by
    intro p v w hvw
    have hcomp := mfderiv_comp (I := CylinderModel) (I' := ThreeModel) (I'' := ThreeModel) p
      ((orientationDoubleCoverProj_isLocalDiffeomorph M (Fhat p)).contMDiffAt.mdifferentiableAt
        (by simp))
      ((hFhat_sm p).mdifferentiableAt (by simp))
    have hfun : orientationDoubleCoverProj M ∘ Fhat = F_J := funext hproj
    rw [hfun] at hcomp
    apply hinj_J p
    have hv := congrArg (fun L => L v) hcomp
    have hw := congrArg (fun L => L w) hcomp
    rw [hv, hw]
    exact congrArg (mfderiv ThreeModel ThreeModel (orientationDoubleCoverProj M) (Fhat p)) hvw
  have hFhat_deck : ∀ p : Cylinder, Fhat (CylinderType.reflected.deck p) = Fhat p := by
    have hfib_p0 : Fhat (CylinderType.reflected.deck p0) = Fhat p0 ∨
        Fhat (CylinderType.reflected.deck p0) =
          tangentOrientationDeck (M := M) threeSpace_finrank (Fhat p0) := by
      apply tangentOrientation_fiber_cases threeSpace_finrank
      change orientationDoubleCoverProj M (Fhat (CylinderType.reflected.deck p0)) =
        orientationDoubleCoverProj M (Fhat p0)
      rw [hproj, hproj, hdeck_J]
    rcases hfib_p0 with hsame | hswap
    · have hcomp : orientationDoubleCoverProj M ∘ (Fhat ∘ CylinderType.reflected.deck) =
          orientationDoubleCoverProj M ∘ Fhat := by
        funext p; simp only [Function.comp_apply, hproj, hdeck_J]
      have hEq := hcov.eq_of_comp_eq
        (hFhat_cont.comp cylinderReflectedDiffeomorph.continuous) hFhat_cont hcomp p0 hsame
      exact fun p => congrFun hEq p
    · exfalso
      let τD : OrientationDoubleCover M ≃ₘ⟮ThreeModel, ThreeModel⟯ OrientationDoubleCover M :=
        tangentOrientationDeckDiffeomorph (M := M) threeSpace_finrank
      have hcomp : orientationDoubleCoverProj M ∘ (Fhat ∘ CylinderType.reflected.deck) =
          orientationDoubleCoverProj M ∘ (τD ∘ Fhat) := by
        funext p
        simp only [Function.comp_apply, hproj, hdeck_J]
        exact ((tangentOrientationDeck_projects threeSpace_finrank (Fhat p)).trans (hproj p)).symm
      have hEqFun : Fhat ∘ CylinderType.reflected.deck = τD ∘ Fhat :=
        hcov.eq_of_comp_eq
          (hFhat_cont.comp cylinderReflectedDiffeomorph.continuous)
          (τD.continuous.comp hFhat_cont) hcomp p0 hswap
      have hfin_cyl : Module.finrank ℝ CylE = 3 := by
        simp [CylE, Module.finrank_prod]
      have hfin_eq : Module.finrank ℝ CylE = Module.finrank ℝ ThreeSpace := by
        rw [hfin_cyl, threeSpace_finrank]
      let dfEquiv : (p : Cylinder) →
          TangentSpace CylinderModel p ≃ₗ[ℝ] TangentSpace ThreeModel (Fhat p) := fun p =>
        LinearEquiv.ofInjective (mfderiv CylinderModel ThreeModel Fhat p).toLinearMap
          (hFhat_inj p) |>.trans
          (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq
            ((LinearMap.finrank_range_of_inj (hFhat_inj p)).trans hfin_eq)))
      let γ : ℝ → OrientationDoubleCover M := fun t => Fhat (sphereEquator t, 0)
      have hγ : Continuous γ :=
        hFhat_cont.comp (sphereEquator_smooth.continuous.prodMk continuous_const)
      let B : (t : ℝ) → Module.Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ t)) := fun t =>
        (cylinderHalfTurnBasis t).map (dfEquiv (sphereEquator t, 0))
      have hB (t : ℝ) (i : Fin 3) :
          B t i = mfderiv CylinderModel ThreeModel Fhat (sphereEquator t, 0)
            (cylinderHalfTurnBasis t i) := rfl
      have hB_cont : ∀ i : Fin 3, Continuous (fun t =>
          Bundle.TotalSpace.mk' ThreeSpace (E := TangentSpace ThreeModel) (γ t) (B t i)) := by
        intro i
        apply continuous_iff_continuousAt.mpr
        intro t
        exact (DifferentialGeometry.VectorField.contMDiffAt_tangentMap
          (p := ⟨(sphereEquator t, 0), cylinderHalfTurnBasis t i⟩)
          hFhat_sm.contMDiffAt (m := 0) (by simp)).continuousAt.comp
          (f := fun r : ℝ =>
            (⟨(sphereEquator r, 0), cylinderHalfTurnBasis r i⟩ :
              TangentBundle CylinderModel Cylinder))
          (cylinderHalfTurnBasis_continuous i).continuousAt
      let O := orientationDoubleCover_manifoldOrientation M
      let o : TangentOrientationSection (OrientationDoubleCover M) :=
        ⟨O.orientation, O.locally_constant⟩
      have hsign := (three_orientation_isLocallyConstant_frame_agrees o γ hγ B hB_cont)
        |>.apply_eq_of_preconnectedSpace 0 Real.pi
      have hγpi : γ Real.pi = τD (γ 0) := by
        change Fhat (sphereEquator Real.pi, 0) = τD (Fhat (sphereEquator 0, 0))
        rw [sphereEquator_pi]
        have h := congrFun hEqFun p0
        simpa [p0, CylinderType.deck, reflectedMap] using h
      let dτ : TangentSpace ThreeModel (γ 0) ≃ₗ[ℝ] TangentSpace ThreeModel (τD (γ 0)) :=
        (τD.mfderivToContinuousLinearEquiv (by decide) (γ 0)).toLinearEquiv
      have hdτ_apply : ∀ w : TangentSpace ThreeModel (γ 0),
          dτ w = mfderiv ThreeModel ThreeModel τD (γ 0) w := fun w =>
        congrArg (fun L => L w) (τD.mfderivToContinuousLinearEquiv_coe (by decide) (x := γ 0))
      have hp_eq : cylinderReflectedDiffeomorph p0 = (sphereEquator Real.pi, (0 : ℝ)) :=
        Prod.ext sphereEquator_pi.symm (by change -(0 : ℝ) = 0; simp)
      have hd_eq : ∀ v : TangentSpace CylinderModel p0,
          mfderiv CylinderModel ThreeModel Fhat (sphereEquator Real.pi, 0)
            (mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0 v) =
          dτ (mfderiv CylinderModel ThreeModel Fhat p0 v) := by
        intro v
        have hL := mfderiv_comp (I := CylinderModel) (I' := CylinderModel) (I'' := ThreeModel) p0
          ((hFhat_sm (cylinderReflectedDiffeomorph p0)).mdifferentiableAt (by simp))
          (cylinderReflectedDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        have hR := mfderiv_comp (I := CylinderModel) (I' := ThreeModel) (I'' := ThreeModel) p0
          (τD.contMDiff.mdifferentiableAt (by simp))
          ((hFhat_sm p0).mdifferentiableAt (by simp))
        have hcomp_fun : Fhat ∘ cylinderReflectedDiffeomorph = τD ∘ Fhat := hEqFun
        have hLR : mfderiv CylinderModel ThreeModel Fhat (cylinderReflectedDiffeomorph p0)
              (mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0 v) =
            mfderiv ThreeModel ThreeModel τD (Fhat p0)
              (mfderiv CylinderModel ThreeModel Fhat p0 v) :=
          congrArg (fun L => L v) (hL.symm.trans (by rw [hcomp_fun]; exact hR))
        rw [← hp_eq]
        exact hLR.trans (hdτ_apply (mfderiv CylinderModel ThreeModel Fhat p0 v)).symm
      have h0_val : cylinderHalfTurnBasis 0 0 = (sphereHalfTurnBasis 0 0, (0 : ℝ)) := by
        change (((sphereHalfTurnBasis 0).prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
          finSumFinEquiv) (Fin.castSucc (0 : Fin 2)) = (sphereHalfTurnBasis 0 0, (0 : ℝ))
        rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castSucc]
        exact Prod.ext ((sphereHalfTurnBasis 0).prod_apply_inl_fst _ _)
          ((sphereHalfTurnBasis 0).prod_apply_inl_snd _ _)
      have h1_val : cylinderHalfTurnBasis 0 1 = (sphereHalfTurnBasis 0 1, (0 : ℝ)) := by
        change (((sphereHalfTurnBasis 0).prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
          finSumFinEquiv) (Fin.castSucc (1 : Fin 2)) = (sphereHalfTurnBasis 0 1, (0 : ℝ))
        rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castSucc]
        exact Prod.ext ((sphereHalfTurnBasis 0).prod_apply_inl_fst _ _)
          ((sphereHalfTurnBasis 0).prod_apply_inl_snd _ _)
      have h2_val : cylinderHalfTurnBasis 0 2 =
          ((0 : TangentSpace (𝓡 2) (sphereEquator 0)), (1 : ℝ)) := by
        change (((sphereHalfTurnBasis 0).prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
          finSumFinEquiv) (Fin.last 2) = (0, 1)
        rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_last]
        exact Prod.ext ((sphereHalfTurnBasis 0).prod_apply_inr_fst _ _)
          (((sphereHalfTurnBasis 0).prod_apply_inr_snd _ _).trans
            (Module.Basis.singleton_apply (Fin 1) ℝ 0))
      have h0_eq : cylinderHalfTurnBasis Real.pi 0 =
          mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0
            (cylinderHalfTurnBasis 0 0) := by
        rw [cylinderReflectedDiffeomorph_mfderiv, cylinderHalfTurnBasis_pi_zero,
          cylinderAntipodalProduct_mfderiv, h0_val]
        exact Prod.ext rfl (by simp)
      have h1_eq : cylinderHalfTurnBasis Real.pi 1 =
          -(mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0
            (cylinderHalfTurnBasis 0 1)) := by
        rw [cylinderReflectedDiffeomorph_mfderiv, cylinderHalfTurnBasis_pi_one,
          cylinderAntipodalProduct_mfderiv, h1_val, neg_zero]
        rfl
      have h2_eq : cylinderHalfTurnBasis Real.pi 2 =
          -(mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0
            (cylinderHalfTurnBasis 0 2)) := by
        rw [cylinderReflectedDiffeomorph_mfderiv, cylinderHalfTurnBasis_pi_two,
          cylinderAntipodalProduct_mfderiv, h2_val]
        dsimp only
        rw [map_zero]
        change ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = (-0, - -(1 : ℝ))
        simp
      let B' : Module.Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ Real.pi)) :=
        (B 0).map dτ
      have hBpi_or : (B Real.pi).orientation = B'.orientation := by
        apply three_orientation_eq_of_two_neg B' (B Real.pi)
        · rw [hB, h0_eq, hd_eq]; rfl
        · rw [hB, h1_eq]
          let v1 : TangentSpace CylinderModel (sphereEquator Real.pi, (0 : ℝ)) :=
            mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0
              (cylinderHalfTurnBasis 0 1)
          change mfderiv CylinderModel ThreeModel Fhat (sphereEquator Real.pi, (0 : ℝ)) (-v1) =
            -B' 1
          rw [map_neg]
          exact congrArg Neg.neg (hd_eq (cylinderHalfTurnBasis 0 1))
        · rw [hB, h2_eq]
          let v2 : TangentSpace CylinderModel (sphereEquator Real.pi, (0 : ℝ)) :=
            mfderiv CylinderModel CylinderModel cylinderReflectedDiffeomorph p0
              (cylinderHalfTurnBasis 0 2)
          change mfderiv CylinderModel ThreeModel Fhat (sphereEquator Real.pi, (0 : ℝ)) (-v2) =
            -B' 2
          rw [map_neg]
          exact congrArg Neg.neg (hd_eq (cylinderHalfTurnBasis 0 2))
      have hB'_or : B'.orientation =
          Orientation.map (Fin 3) dτ (B 0).orientation :=
        (B 0).orientation_map dτ
      have hrev : Orientation.map (Fin 3) dτ (o.orientation (γ 0)) =
          -(o.orientation (τD (γ 0))) := by
        change Orientation.map (Fin 3) dτ (O.orientation (γ 0)) = -(O.orientation (τD (γ 0)))
        rw [orientationDoubleCover_manifoldOrientation_eq]
        exact tangentOrientationDeck_reverses_canonical (M := M) threeSpace_finrank (γ 0)
      by_cases ha : o.orientation (γ 0) = (B 0).orientation
      · have hz : o.orientation (γ Real.pi) = (B Real.pi).orientation := (Iff.of_eq hsign).mp ha
        have h1 : B'.orientation = -(o.orientation (τD (γ 0))) := by
          rw [hB'_or, ← ha, hrev]
        let orient3 : OrientationDoubleCover M → Orientation ℝ ThreeSpace (Fin 3) :=
          fun x => o.orientation x
        have h2 : orient3 (τD (γ 0)) = -(orient3 (τD (γ 0))) :=
          ((congrArg orient3 hγpi).symm.trans hz).trans (hBpi_or.trans h1)
        exact Module.Ray.ne_neg_self (orient3 (τD (γ 0))) h2
      · have hz : o.orientation (γ Real.pi) ≠ (B Real.pi).orientation :=
          fun h => ha ((Iff.of_eq hsign).mpr h)
        have hna : (B 0).orientation = -(o.orientation (γ 0)) := by
          rw [((B 0).orientation_ne_iff_eq_neg (o.orientation (γ 0))).mp ha, neg_neg]
        have h1 : B'.orientation = o.orientation (τD (γ 0)) := by
          rw [hB'_or, hna, Orientation.map_neg, hrev, neg_neg]
        apply hz
        rw [hBpi_or, h1, hγpi]
  refine ⟨Fhat, hFhat_sm, hproj, hFhat_deck, ?_⟩
  refine ⟨fun q : CylinderSphere => Fhat (q, 0),
    hFhat_sm.comp (contMDiff_id.prodMk contMDiff_const), ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_range, Set.mem_image, centralSection, Set.mem_ofPred_eq, axial]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), rfl, rfl⟩
    · rintro ⟨⟨q, x⟩, hx, rfl⟩
      exact ⟨q, (congrArg (fun t => Fhat (q, t)) hx).symm⟩
  · intro q v w hvw
    have hcomp := mfderiv_comp (I := 𝓡 2) (I' := CylinderModel) (I'' := ThreeModel) q
      ((hFhat_sm (q, 0)).mdifferentiableAt (by simp))
      (((contMDiff_id (I := 𝓡 2) (n := ∞)).prodMk (contMDiff_const (n := ∞))) q
        |>.mdifferentiableAt (by simp))
    have hv := congrArg (fun L => L v) hcomp
    have hw := congrArg (fun L => L w) hcomp
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    have hpair : mfderiv (𝓡 2) CylinderModel (fun q' : CylinderSphere => (q', (0 : ℝ))) q v =
        mfderiv (𝓡 2) CylinderModel (fun q' : CylinderSphere => (q', (0 : ℝ))) q w :=
      hFhat_inj (q, 0) (hv.symm.trans (hvw.trans hw))
    have hfst_comp := mfderiv_comp (I := 𝓡 2) (I' := CylinderModel) (I'' := 𝓡 2) q
      ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞) (q, (0 : ℝ))).mdifferentiableAt (by simp))
      (((contMDiff_id (I := 𝓡 2) (n := ∞)).prodMk (contMDiff_const (n := ∞))) q
        |>.mdifferentiableAt (by simp))
    have hid_eq :
        (Prod.fst : Cylinder → CylinderSphere) ∘ (fun x : CylinderSphere => (id x, (0 : ℝ))) = id :=
      rfl
    rw [hid_eq, mfderiv_id] at hfst_comp
    have h1 := congrArg (fun L => L v) hfst_comp
    have h2 := congrArg (fun L => L w) hfst_comp
    exact h1.trans ((congrArg (mfderiv CylinderModel (𝓡 2) Prod.fst (q, 0)) hpair).trans h2.symm)
  · intro q
    have h := hFhat_deck (q, 0)
    simpa [CylinderType.deck, reflectedMap, sphereAntipode] using h
  · intro q q' hqq'
    dsimp only at hqq'
    have hdown : F_J (q, 0) = F_J (q', 0) := by
      rw [← hproj, ← hproj, hqq']
    rcases hfib_J (q, 0) rfl (q', 0) rfl hdown with heq | hdeck
    · exact Or.inl (congrArg Prod.fst heq).symm
    · exact Or.inr (by
        have h1 := congrArg Prod.fst hdeck
        change q = -q' at h1
        rw [h1, sphereAntipode, neg_neg])

/-- **Table (e) reflected-case topology assembly (`s36`)**: from `LemReflectedPlaneClassStatement`
applied to the closed orientable double cover `OrientationDoubleCover M` and the lifted embedded
projective plane constructed unconditionally by `reflectedChart_lifted_embeddedProjectivePlane`,
constructs `ReflectedPlaneClass X L F` (`paper/generic-type-i.tex:14733--14768, 18141`). -/
theorem reflectedPlaneClass_of_lemReflectedPlaneClass
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (X : CylinderExponents) (L : Marking (M := M) X)
    (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p))
    (hdeck : ∀ s p, F s (CylinderType.reflected.deck p) = F s p)
    (hQemb : IsQuotientTubeEmbedding X F (L.J : ℝ) (L.cstar : ℝ) .reflected) :
    Nonempty (ReflectedPlaneClass X L F) := by
  have hrad : (0 : ℝ) < (L.cstar : ℝ) * (L.J : ℝ) ^ X.m := lt_trans (by norm_num) L.cond_radius
  have hfib : ∀ p ∈ centralSection, ∀ q ∈ centralSection,
      F (L.J : ℝ) p = F (L.J : ℝ) q → p = q ∨ p = CylinderType.reflected.deck q := by
    intro p hp q hq hEq
    have hp_tube : p ∈ axialTube (L.cstar : ℝ) X.m (L.J : ℝ) := by
      change |axial p| < _
      rw [show axial p = 0 from hp, abs_zero]
      exact hrad
    have hq_tube : q ∈ axialTube (L.cstar : ℝ) X.m (L.J : ℝ) := by
      change |axial q| < _
      rw [show axial q = 0 from hq, abs_zero]
      exact hrad
    exact ((hQemb (L.J : ℝ) le_rfl).2.1 p hp_tube q hq_tube).mp hEq
  obtain ⟨Fhat, hFhat_sm, hFhat_proj, hFhat_deck, hEmb⟩ :=
    reflectedChart_lifted_embeddedProjectivePlane M (F (L.J : ℝ)) (hF (L.J : ℝ))
      (hinj (L.J : ℝ)) (hdeck (L.J : ℝ)) hfib
  have hclosed := (hReflPlane (OrientationDoubleCover M)
    (orientationDoubleCover_manifoldOrientation M)).2 inferInstance inferInstance
  obtain ⟨cP, hcP_ne, hmap_ne⟩ := hclosed.1 (Fhat '' centralSection) hEmb
  exact ⟨{
    planeImage := F (L.J : ℝ) '' centralSection
    planeImage_eq := rfl
    liftedChart := Fhat
    liftedChart_cont := hFhat_sm.continuous
    liftedChart_proj := hFhat_proj
    liftedChart_deck := fun p _ => hFhat_deck p
    liftedPlane := Fhat '' centralSection
    liftedPlane_eq := rfl
    planeClass := ModTwoHomologyMap (Fhat '' centralSection) 2 cP
    fundamentalClass := ⟨cP, hcP_ne, rfl⟩
    nonzero := hmap_ne }⟩

/-- Regression (`s36`) confirming both Section 14 translation repairs:
1. Scalar constant-loss witness (`paper:15274`, `review-6ea303e-graph-constant-2`): on
   `s ≥ 36`, `φ(s) = (3/2) s⁻⁶` solves `φ' = φ/2 - Z` with `|Z| ≤ s⁻⁶`, yet `|φ| > s⁻⁶`, so
   `LemFreeMaterialGraphStatement` returns separate constants/onsets and `Cstar` is chosen
   afterward.
2. Interval-only continuity discipline in `ForcedAxisBound` (`Defs/Marking.lean`): a forcing
   function that is continuous on `[u, s]` and discontinuous outside `[u, s]` satisfies the
   continuity hypotheses of `ForcedAxisBound`. -/
theorem sec14_graph_constant_and_interval_forcing_regression (s u : ℝ) (hs : 36 ≤ s) (hu : u ≤ s) :
    (let height : ℝ → ℝ := fun t => (3 / 2) / t ^ 6
     let err : ℝ → ℝ := fun t => (3 / 4 + 9 / t) / t ^ 6
     HasDerivAt height (height s / 2 - err s) s ∧
       |err s| ≤ 1 / s ^ 6 ∧ 1 / s ^ 6 < |height s|) ∧
    (let f : ℝ → ℝ := fun t => if t ∈ Set.Icc u s then 1 else 0
     ContinuousOn f (Set.Icc u s) ∧ ¬ Continuous f) := by
  constructor
  · dsimp only
    have hpos : 0 < s := by linarith
    have hpow : 0 < s ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have hd := (hasDerivAt_const s (3 / 2 : ℝ)).div (hasDerivAt_pow 6 s) hpow.ne'
      apply hd.congr_deriv
      field_simp
      ring
    · rw [abs_of_nonneg (by positivity : 0 ≤ (3 / 4 + 9 / s) / s ^ 6)]
      have hdiv : 9 / s ≤ 1 / 4 := (div_le_iff₀ hpos).mpr (by linarith)
      exact div_le_div_of_nonneg_right (by linarith) hpow.le
    · rw [abs_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) / s ^ 6)]
      exact div_lt_div_of_pos_right (by norm_num) hpow
  · dsimp only
    refine ⟨(continuousOn_const (c := (1 : ℝ))).congr fun t ht => by simp [ht], ?_⟩
    intro hcont
    have hpre : IsClopen ((fun t : ℝ => if t ∈ Set.Icc u s then (1 : ℝ) else 0) ⁻¹' {(1 : ℝ)}) := by
      refine ⟨isClosed_singleton.preimage hcont, ?_⟩
      have hopen : IsOpen ({(1 : ℝ)}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
      have hpre0 : (fun t : ℝ => if t ∈ Set.Icc u s then (1 : ℝ) else 0) ⁻¹' {(1 : ℝ)} =
          (fun t : ℝ => if t ∈ Set.Icc u s then (1 : ℝ) else 0) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
        split_ifs <;> norm_num
      rw [hpre0]
      exact isClosed_singleton.isOpen_compl.preimage hcont
    have hset : (fun t : ℝ => if t ∈ Set.Icc u s then (1 : ℝ) else 0) ⁻¹' {(1 : ℝ)} =
        Set.Icc u s := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases ht : t ∈ Set.Icc u s
      · simp only [ht, ↓reduceIte]
      · simp only [ht, ↓reduceIte, zero_ne_one]
    rw [hset] at hpre
    rcases isClopen_iff.mp hpre with hemp | huniv
    · have : u ∈ (∅ : Set ℝ) := hemp ▸ ⟨le_rfl, hu⟩
      exact this
    · have : s + 1 ∈ Set.Icc u s := huniv.symm ▸ Set.mem_univ (s + 1)
      linarith [this.2]

/-- **`s37` regression for (M1) `ScalarCoeffBound` on `MarkedWitness`
(`paper:14710--14715, 15242`):**
1. For any finished signed-axis `MarkedWitness`, `w.scalar_coeff_bound` exposes the actual
   pointwise Lipschitz inequality at the marking onset `L.J`, radius `L.cstar`, and constant
   `L.Cstar`.
2. Non-triviality check (ruling out replacing `(J_coeff, C_coeff)` by `(J0, 0)` as in the reviewer
   `review-4a96c15-coefficient`): for `Zvec s p = (0, axial p)` and `φ = 0`,
   `ScalarCoeffBound X J0 c0 Zvec φ 0` is **false** whenever `0 < J0` and `0 < c0`. -/
theorem markedWitness_signed_scalarCoeffBound_regression
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold ThreeModel M]
    (X : CylinderExponents) (L : Marking (M := M) X)
    (hsigned : ¬ L.kind.isReflected)
    (w : MarkedWitness X L) :
    (∀ s : ℝ, (L.J : ℝ) ≤ s → ∀ q ∈ axialTube (L.cstar : ℝ) X.m s,
      |tangentAxial (w.velocityError s q) -
          tangentAxial (w.velocityError s (q.1, tensor0Fun (w.graph s) q.1))| +
        |show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (tensor0Fun (w.graph s)) q.1
          ((w.velocityError s q).1 -
            (w.velocityError s (q.1, tensor0Fun (w.graph s) q.1)).1)| ≤
        (L.Cstar : ℝ) * s ^ (-X.P) * |axial q - tensor0Fun (w.graph s) q.1|) ∧
    (∀ (J0 c0 : ℝ), 0 < J0 → 0 < c0 →
      ¬ ScalarCoeffBound X J0 c0
        (fun _ (p : Cylinder) => ((0 : TangentSpace (𝓡 2) p.1), axial p))
        (fun _ => 0) 0) := by
  refine ⟨w.scalar_coeff_bound hsigned, ?_⟩
  intro J0 c0 hJ0 hc0 hZero
  let q0 : CylinderSphere := sphereEquator 0
  let r : ℝ := (c0 * J0 ^ X.m) / 2
  have hr_pos : 0 < r := by
    have hpow : 0 < J0 ^ X.m := pow_pos hJ0 X.m
    dsimp [r]
    positivity
  have hq_mem : (q0, r) ∈ axialTube c0 X.m J0 := by
    change |r| < c0 * J0 ^ X.m
    rw [abs_of_pos hr_pos]
    dsimp [r] at hr_pos ⊢
    linarith
  have hbound := hZero J0 le_rfl (q0, r) hq_mem
  have hphi0 : ∀ q : CylinderSphere, tensor0Fun (0 : SphereTensor 0) q = 0 := fun _ => rfl
  simp only [hphi0, tangentAxial, axial, sub_zero, zero_mul] at hbound
  have hr_le : r ≤ 0 := by
    rw [← abs_of_pos hr_pos]
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hbound
  linarith

end ReflectedLiftAndClass

end ConnectedSum

end GenericTypeI
