module

public import DGExt.Analysis.Measure.Wasserstein.Defs
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Metric probability spaces and the Gromov--Prokhorov distance

This file formalizes the setting and the Gromov--Prokhorov metric of Greven,
Pfaffelhuber and Winter, *Random trees between two random points*, arXiv:math/0609801v3,
§5, Definition at equation `(dGPr)` and Remark 5.5.  A metric measure space is a complete
separable metric space with a Borel probability measure; the Gromov--Prokhorov distance is
the infimum, over all isometric embeddings of the two spaces into a common complete
separable metric space, of the Prokhorov distance of the pushed-forward measures.

Mathlib's `MeasureTheory.levyProkhorovEDist` is the Lévy--Prokhorov distance
(`MeasureTheory/Measure/LevyProkhorovMetric.lean`).  On a metric space it agrees with the
Prokhorov metric used by GPW (the Prokhorov metric is the infimum over couplings of
`inf {ε : μ{(x,y) : d(x,y) ≥ ε} ≤ ε}`; this is the standard equivalence of the two
definitions, cited by GPW as Ethier--Kurtz, Theorem 3.1.2).  This file uses the Mathlib
definition and records the identification in `the project notes`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace DifferentialGeometry

universe u

/-- A metric probability space in the sense of GPW §5: a complete separable metric space
with a Borel probability measure.  Full support is a separate predicate
(`MetricProbabilitySpace.FullSupport`), as in the manuscript's use of
"full-support metric probability spaces". -/
structure MetricProbabilitySpace where
  /-- The underlying type. -/
  X : Type u
  /-- The metric. -/
  metric : MetricSpace X
  /-- Completeness, as required by GPW §5. -/
  complete : @CompleteSpace X metric.toUniformSpace
  /-- Separability, as required by GPW §5. -/
  separable : @TopologicalSpace.SeparableSpace X metric.toUniformSpace.toTopologicalSpace
  /-- The Borel σ-algebra. -/
  measurable : MeasurableSpace X
  /-- The measurable space is the Borel σ-algebra of the metric. -/
  borel : @BorelSpace X metric.toUniformSpace.toTopologicalSpace measurable
  /-- The probability measure. -/
  μ : @ProbabilityMeasure X measurable

namespace MetricProbabilitySpace

instance instMetricSpace (P : MetricProbabilitySpace.{u}) : MetricSpace P.X :=
  P.metric

instance instCompleteSpace (P : MetricProbabilitySpace.{u}) : CompleteSpace P.X :=
  P.complete

instance instSeparableSpace (P : MetricProbabilitySpace.{u}) :
    TopologicalSpace.SeparableSpace P.X :=
  P.separable

instance instMeasurableSpace (P : MetricProbabilitySpace.{u}) : MeasurableSpace P.X :=
  P.measurable

instance instBorelSpace (P : MetricProbabilitySpace.{u}) : BorelSpace P.X :=
  P.borel

/-- The measure of a metric probability space, as an ordinary measure. -/
abbrev measure (P : MetricProbabilitySpace.{u}) : Measure P.X :=
  (P.μ : Measure P.X)

/-- Full support: the topological support of the measure is the whole space.  This is the
hypothesis used in the manuscript's `lem:weighted-slice-limits` (auxiliary Lemma, lines
937--995). -/
def FullSupport (P : MetricProbabilitySpace.{u}) : Prop :=
  (P.μ : Measure P.X).support = Set.univ

/-- A measure-preserving isometry between two metric probability spaces, defined on the
whole spaces.  This is GPW's notion when both measures have full support; the support
version is `MeasurePreservingIsometryOnSupports` below. -/
def MeasurePreservingIsometry (P Q : MetricProbabilitySpace.{u}) : Prop :=
  ∃ e : P.X ≃ Q.X, Isometry e ∧ (Q.μ : Measure Q.X) = (P.μ : Measure P.X).map e

/-- GPW's measure-preserving isometry on supports: a function which maps the support of
`P.μ` isometrically onto the support of `Q.μ`, and pushes `P.μ` forward to `Q.μ`.
Values outside the support are irrelevant and are not constrained. -/
def MeasurePreservingIsometryOnSupports (P Q : MetricProbabilitySpace.{u}) : Prop :=
  ∃ f : P.X → Q.X,
    (∀ x ∈ (P.μ : Measure P.X).support, f x ∈ (Q.μ : Measure Q.X).support) ∧
    (∀ x ∈ (P.μ : Measure P.X).support, ∀ y ∈ (P.μ : Measure P.X).support,
      dist (f x) (f y) = dist x y) ∧
    (∀ y ∈ (Q.μ : Measure Q.X).support, ∃ x ∈ (P.μ : Measure P.X).support, f x = y) ∧
    (Q.μ : Measure Q.X) = (P.μ : Measure P.X).map f

/-- For full-support spaces, GPW's isometry between supports is the same as an isometry of
the whole spaces. -/
theorem measurePreservingIsometryOnSupports_iff_of_fullSupport
    {P Q : MetricProbabilitySpace.{u}} (hP : P.FullSupport) (hQ : Q.FullSupport) :
    P.MeasurePreservingIsometryOnSupports Q ↔ P.MeasurePreservingIsometry Q := by
  constructor
  · rintro ⟨f, -, hisom, hsurj, hmap⟩
    have hisom_all : ∀ x y, dist (f x) (f y) = dist x y := by
      intro x y
      exact hisom x (by rw [hP]; exact Set.mem_univ x) y (by rw [hP]; exact Set.mem_univ y)
    have hisom' : Isometry f := isometry_iff_dist_eq.mpr hisom_all
    have hsurj' : Function.Surjective f := by
      intro y
      have hy : y ∈ (Q.μ : Measure Q.X).support := by rw [hQ]; exact Set.mem_univ y
      obtain ⟨x, -, hx⟩ := hsurj y hy
      exact ⟨x, hx⟩
    refine ⟨Equiv.ofBijective f ⟨hisom'.injective, hsurj'⟩, ?_, hmap⟩
    change Isometry f
    exact hisom'
  · rintro ⟨e, he, hmap⟩
    refine ⟨e, ?_, ?_, ?_, hmap⟩
    · intro x _
      rw [hQ]
      exact Set.mem_univ _
    · intro x _ y _
      exact he.dist_eq x y
    · intro y _
      exact ⟨e.symm y, by rw [hP]; exact Set.mem_univ _, e.apply_symm_apply y⟩

/-- The space of metric probability spaces modulo measure-preserving isometry of the whole
spaces.  For full-support spaces this is GPW's space `𝕄` of measure-preserving isometry
classes (`MeasurePreservingIsometryOnSupports` agrees with `MeasurePreservingIsometry` when
both supports are everything). -/
def isometrySetoid : Setoid MetricProbabilitySpace.{u} where
  r := MeasurePreservingIsometry
  iseqv := by
    constructor
    · intro P
      exact ⟨Equiv.refl P.X, isometry_id, by simp⟩
    · rintro P Q ⟨e, he, hμ⟩
      have hsymm : Isometry e.symm := by
        intro x y
        simpa using (he (e.symm x) (e.symm y)).symm
      refine ⟨e.symm, hsymm, ?_⟩
      calc
        (P.μ : Measure P.X) = ((P.μ : Measure P.X).map e).map e.symm := by
          rw [Measure.map_map]
          · simp
          · exact hsymm.continuous.measurable
          · exact he.continuous.measurable
        _ = (Q.μ : Measure Q.X).map e.symm := by rw [← hμ]
    · rintro P Q R ⟨e, he, hμ⟩ ⟨f, hf, hν⟩
      refine ⟨e.trans f, ?_, ?_⟩
      · simpa [Equiv.trans_apply] using hf.comp he
      · rw [hν, hμ]
        rw [Measure.map_map]
        · rfl
        · exact hf.continuous.measurable
        · exact he.continuous.measurable

/-- The type of isometry classes of metric probability spaces (the quotient by the setoid
above). -/
abbrev IsometryClass : Type (u + 1) := Quotient isometrySetoid

/-- Full-support metric probability spaces, the setting of the manuscript's
`lem:weighted-slice-limits`. -/
abbrev FullSupportSpace : Type (u + 1) := { P : MetricProbabilitySpace.{u} // P.FullSupport }

/-- The setoid of isometry classes of full-support metric probability spaces.  By
`measurePreservingIsometryOnSupports_iff_of_fullSupport`, its relation is exactly GPW's
measure-preserving isometry on supports, so this quotient is GPW's `𝕄` restricted to
full-support spaces. -/
def fullSupportIsometrySetoid : Setoid FullSupportSpace.{u} where
  r P Q := MeasurePreservingIsometry P.1 Q.1
  iseqv :=
    ⟨fun P => isometrySetoid.iseqv.refl P.1,
     fun h => isometrySetoid.iseqv.symm h,
     fun h₁ h₂ => isometrySetoid.iseqv.trans h₁ h₂⟩

/-- Isometry classes of full-support metric probability spaces. -/
abbrev FullSupportIsometryClass : Type (u + 1) := Quotient fullSupportIsometrySetoid

end MetricProbabilitySpace

/-- A common complete separable metric space with isometric embeddings of two metric
probability spaces.  This is the index type of GPW's infimum in `(dGPr)`. -/
structure CommonEmbedding (P Q : MetricProbabilitySpace.{u}) where
  /-- The common space. -/
  Z : Type u
  /-- Its metric. -/
  metric : MetricSpace Z
  /-- Its Borel σ-algebra. -/
  measurable : MeasurableSpace Z
  /-- The measurable space is Borel. -/
  borel : @BorelSpace Z metric.toUniformSpace.toTopologicalSpace measurable
  /-- Completeness of the common space. -/
  complete : @CompleteSpace Z metric.toUniformSpace
  /-- Separability of the common space. -/
  separable : @TopologicalSpace.SeparableSpace Z metric.toUniformSpace.toTopologicalSpace
  /-- The embedding of the first space. -/
  i : P.X → Z
  /-- The embedding of the second space. -/
  j : Q.X → Z
  /-- The first embedding is isometric. -/
  isom_i : Isometry i
  /-- The second embedding is isometric. -/
  isom_j : Isometry j

namespace CommonEmbedding

instance instMetricSpace {P Q : MetricProbabilitySpace.{u}} (E : CommonEmbedding P Q) :
    MetricSpace E.Z :=
  E.metric

instance instMeasurableSpace {P Q : MetricProbabilitySpace.{u}} (E : CommonEmbedding P Q) :
    MeasurableSpace E.Z :=
  E.measurable

instance instBorelSpace {P Q : MetricProbabilitySpace.{u}} (E : CommonEmbedding P Q) :
    BorelSpace E.Z :=
  E.borel

instance instCompleteSpace {P Q : MetricProbabilitySpace.{u}} (E : CommonEmbedding P Q) :
    CompleteSpace E.Z :=
  E.complete

instance instSeparableSpace {P Q : MetricProbabilitySpace.{u}} (E : CommonEmbedding P Q) :
    TopologicalSpace.SeparableSpace E.Z :=
  E.separable

/-- Swap the two embeddings of a common embedding. -/
def swap {P Q : MetricProbabilitySpace.{u}} (E : CommonEmbedding P Q) :
    CommonEmbedding Q P where
  Z := E.Z
  metric := E.metric
  measurable := E.measurable
  borel := E.borel
  complete := E.complete
  separable := E.separable
  i := E.j
  j := E.i
  isom_i := E.isom_j
  isom_j := E.isom_i

/-- The diagonal common embedding of a space with itself. -/
def self (P : MetricProbabilitySpace.{u}) : CommonEmbedding P P where
  Z := P.X
  metric := P.metric
  measurable := P.measurable
  borel := P.borel
  complete := P.complete
  separable := P.separable
  i := id
  j := id
  isom_i := isometry_id
  isom_j := isometry_id

end CommonEmbedding

/-- A common embedding into the product of the two spaces, with the product metric.  This
shows that the infimum defining the Gromov--Prokhorov distance is taken over a nonempty
class and is finite. -/
noncomputable def productEmbedding (P Q : MetricProbabilitySpace.{u}) :
    CommonEmbedding P Q where
  Z := P.X × Q.X
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  complete := inferInstance
  separable := inferInstance
  i := fun x => (x, Classical.choice (ProbabilityMeasure.nonempty Q.μ))
  j := fun y => (Classical.choice (ProbabilityMeasure.nonempty P.μ), y)
  isom_i := isometry_iff_dist_eq.mpr fun x y => by
    simp only [dist_prod_same_right]
  isom_j := isometry_iff_dist_eq.mpr fun x y => by
    simp only [dist_prod_same_left]

/-- The Gromov--Prokhorov distance of GPW §5, equation `(dGPr)`: the infimum over all
common complete separable metric spaces and isometric embeddings of the
Lévy--Prokhorov distance of the pushed-forward measures. -/
noncomputable def gromovProkhorovEDist (P Q : MetricProbabilitySpace.{u}) : ℝ≥0∞ :=
  ⨅ E : CommonEmbedding P Q,
    levyProkhorovEDist ((P.μ : Measure P.X).map E.i) ((Q.μ : Measure Q.X).map E.j)

theorem gromovProkhorovEDist_le_common (P Q : MetricProbabilitySpace.{u})
    (E : CommonEmbedding P Q) :
    gromovProkhorovEDist P Q ≤
      levyProkhorovEDist ((P.μ : Measure P.X).map E.i) ((Q.μ : Measure Q.X).map E.j) :=
  iInf_le _ E

@[simp]
theorem gromovProkhorovEDist_self (P : MetricProbabilitySpace.{u}) :
    gromovProkhorovEDist P P = 0 := by
  apply le_antisymm
  · calc
      gromovProkhorovEDist P P ≤
          levyProkhorovEDist ((P.μ : Measure P.X).map (CommonEmbedding.self P).i)
            ((P.μ : Measure P.X).map (CommonEmbedding.self P).j) :=
        iInf_le _ (CommonEmbedding.self P)
      _ = 0 := levyProkhorovEDist_self _
  · exact zero_le

theorem gromovProkhorovEDist_comm (P Q : MetricProbabilitySpace.{u}) :
    gromovProkhorovEDist P Q = gromovProkhorovEDist Q P := by
  apply le_antisymm
  · refine le_iInf fun E => ?_
    have h := gromovProkhorovEDist_le_common P Q
      (CommonEmbedding.swap (P := Q) (Q := P) E)
    rw [levyProkhorovEDist_comm] at h
    exact h
  · refine le_iInf fun E => ?_
    have h := gromovProkhorovEDist_le_common Q P
      (CommonEmbedding.swap (P := P) (Q := Q) E)
    rw [levyProkhorovEDist_comm] at h
    exact h

theorem gromovProkhorovEDist_lt_top (P Q : MetricProbabilitySpace.{u}) :
    gromovProkhorovEDist P Q < ⊤ :=
  (gromovProkhorovEDist_le_common P Q (productEmbedding P Q)).trans_lt
    (levyProkhorovEDist_lt_top _ _)

/-- The real-valued Gromov--Prokhorov distance.  It is the coercion of the `ℝ≥0∞`-valued
version; on metric probability spaces the infimum is finite (see
`gromovProkhorovEDist_lt_top`). -/
noncomputable def gromovProkhorovDist (P Q : MetricProbabilitySpace.{u}) : ℝ :=
  (gromovProkhorovEDist P Q).toReal

@[simp]
theorem gromovProkhorovDist_self (P : MetricProbabilitySpace.{u}) :
    gromovProkhorovDist P P = 0 := by
  simp [gromovProkhorovDist]

theorem gromovProkhorovDist_nonneg (P Q : MetricProbabilitySpace.{u}) :
    0 ≤ gromovProkhorovDist P Q :=
  ENNReal.toReal_nonneg

theorem gromovProkhorovDist_comm (P Q : MetricProbabilitySpace.{u}) :
    gromovProkhorovDist P Q = gromovProkhorovDist Q P := by
  simp [gromovProkhorovDist, gromovProkhorovEDist_comm]

/-- GPW's metric assertion for `d_GPr`, stated as a proposition: symmetry is proved above;
the remaining metric laws (triangle inequality and separation) are recorded here for
the report.  The triangle inequality is proved in GPW by gluing metrics on a disjoint
union via relations; the separation uses that a measure-preserving isometry of supports
is an isometry class. -/
def GromovProkhorovTriangleStatement : Prop :=
  ∀ P Q R : MetricProbabilitySpace.{u},
    gromovProkhorovEDist P R ≤ gromovProkhorovEDist P Q + gromovProkhorovEDist Q R

/-- The separation statement for the Gromov--Prokhorov distance: if the distance of two
metric probability spaces is zero, then they are measure-preservingly isometric. -/
def GromovProkhorovSeparatesStatement : Prop :=
  ∀ P Q : MetricProbabilitySpace.{u},
    gromovProkhorovEDist P Q = 0 →
      MetricProbabilitySpace.MeasurePreservingIsometryOnSupports P Q

end DifferentialGeometry
