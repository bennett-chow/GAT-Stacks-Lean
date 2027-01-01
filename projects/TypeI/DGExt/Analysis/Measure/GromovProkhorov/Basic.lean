module

public import DGExt.Analysis.Measure.GromovProkhorov.Defs
public import Mathlib.Topology.MetricSpace.Gluing

/-!
# The triangle inequality for the Gromov--Prokhorov distance

This file proves the triangle inequality for the Gromov--Prokhorov distance
`gromovProkhorovEDist` of Greven--Pfaffelhuber--Winter, *Random trees between
two random points*, arXiv:math/0609801v3, §5, as defined in
`DGExt.Analysis.Measure.GromovProkhorov.Defs`.

The triangle inequality follows the standard gluing proof of GPW Lemma
`metricL:metric` and Remark `rem:met1`: two common embeddings `P`--`Q` and
`Q`--`R` are glued along the common copy of `Q.X`, using the metric-space
gluing construction of `Mathlib.Topology.MetricSpace.Gluing`, and the
Lévy--Prokhorov triangle inequality is applied in the glued space.

The separation statement `GromovProkhorovSeparatesStatement` is the
positive-definiteness part of the same lemma.  A proof needs the Gromov
reconstruction theorem for metric measure spaces (or an equivalent
Prokhorov compactness argument), which is outside the scope of this file;
the statement is recorded in `DGExt.Analysis.Measure.GromovProkhorov.Defs`
and is not proved here.  See `the project notes` for the precise status.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Metric Set
open scoped ENNReal Topology

namespace DifferentialGeometry

universe u

/-! ### Two elementary monotonicity lemmas for the Lévy--Prokhorov distance -/

section MapLemma

variable {X Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]

/-- An isometric embedding does not increase the Lévy--Prokhorov distance. -/
theorem levyProkhorovEDist_map_le (f : X → Z) (hf : Isometry f) (μ ν : Measure X) :
    levyProkhorovEDist (μ.map f) (ν.map f) ≤ levyProkhorovEDist μ ν := by
  apply levyProkhorovEDist_le_of_forall_add_pos_le _ _ (levyProkhorovEDist μ ν)
  intro ε B hε hεtop hB
  have hfm : Measurable f := hf.continuous.measurable
  have hsub : thickening (levyProkhorovEDist μ ν + ε).toReal (f ⁻¹' B) ⊆
      f ⁻¹' thickening (levyProkhorovEDist μ ν + ε).toReal B := by
    intro x hx
    rw [mem_thickening_iff_exists_edist_lt] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    change f x ∈ thickening (levyProkhorovEDist μ ν + ε).toReal B
    rw [mem_thickening_iff_exists_edist_lt]
    exact ⟨f y, hy, by rwa [hf.edist_eq]⟩
  by_cases htop : levyProkhorovEDist μ ν = ∞
  · simp [htop]
  have hlt : levyProkhorovEDist μ ν < levyProkhorovEDist μ ν + ε :=
    ENNReal.lt_add_right htop hε.ne'
  constructor
  · rw [Measure.map_apply hfm hB,
      Measure.map_apply hfm (isOpen_thickening.measurableSet)]
    calc
      μ (f ⁻¹' B) ≤ ν (thickening (levyProkhorovEDist μ ν + ε).toReal (f ⁻¹' B)) +
          (levyProkhorovEDist μ ν + ε) :=
        left_measure_le_of_levyProkhorovEDist_lt (μ := μ) (ν := ν)
          (B := f ⁻¹' B) hlt (hB.preimage hfm)
      _ ≤ ν (f ⁻¹' thickening (levyProkhorovEDist μ ν + ε).toReal B) +
          (levyProkhorovEDist μ ν + ε) := by
        gcongr
      _ = ν (f ⁻¹' thickening (levyProkhorovEDist μ ν + ε).toReal B) +
          levyProkhorovEDist μ ν + ε := by rw [add_assoc]
  · rw [Measure.map_apply hfm hB,
      Measure.map_apply hfm (isOpen_thickening.measurableSet)]
    calc
      ν (f ⁻¹' B) ≤ μ (thickening (levyProkhorovEDist μ ν + ε).toReal (f ⁻¹' B)) +
          (levyProkhorovEDist μ ν + ε) :=
        right_measure_le_of_levyProkhorovEDist_lt (μ := μ) (ν := ν)
          (B := f ⁻¹' B) hlt (hB.preimage hfm)
      _ ≤ μ (f ⁻¹' thickening (levyProkhorovEDist μ ν + ε).toReal B) +
          (levyProkhorovEDist μ ν + ε) := by
        gcongr
      _ = μ (f ⁻¹' thickening (levyProkhorovEDist μ ν + ε).toReal B) +
          levyProkhorovEDist μ ν + ε := by rw [add_assoc]

end MapLemma

section MapMapLemma

variable {Q Z : Type*} [MeasurableSpace Q] [PseudoEMetricSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Two pushforwards of one probability measure under maps at distance at most `ε` are at
Lévy--Prokhorov distance at most `ε`. -/
theorem levyProkhorovEDist_map_map_le_of_edist_le (g₁ g₂ : Q → Z)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (μ : Measure Q) [IsProbabilityMeasure μ]
    (ε : ℝ) (h : ∀ q, edist (g₁ q) (g₂ q) ≤ ENNReal.ofReal ε) :
    levyProkhorovEDist (μ.map g₁) (μ.map g₂) ≤ ENNReal.ofReal ε := by
  apply levyProkhorovEDist_le_of_forall_le _ _ (ENNReal.ofReal ε)
  intro ε' B hε' hε'top hB
  rw [Measure.map_apply hg₁ hB, Measure.map_apply hg₂ isOpen_thickening.measurableSet]
  refine (measure_mono ?_).trans (le_add_right le_rfl)
  intro q hq
  change g₂ q ∈ thickening ε'.toReal B
  rw [mem_thickening_iff_exists_edist_lt]
  refine ⟨g₁ q, hq, lt_of_le_of_lt (by simpa [edist_comm] using h q) ?_⟩
  have hε'pos : 0 < ε' := lt_of_le_of_lt (bot_le : (⊥ : ℝ≥0∞) ≤ ENNReal.ofReal ε) hε'
  have hε'toreal : 0 < ε'.toReal := ENNReal.toReal_pos hε'pos.ne' hε'top.ne
  have hεlt : ε < ε'.toReal := by
    by_cases hε0 : 0 ≤ ε
    · exact (ENNReal.ofReal_lt_iff_lt_toReal hε0 hε'top.ne).1 hε'
    · exact lt_trans (lt_of_not_ge hε0) hε'toreal
  exact (ENNReal.ofReal_lt_ofReal_iff').2 ⟨hεlt, hε'toreal⟩

end MapMapLemma

/-! ### Gluing two common embeddings along the middle space -/

variable {P Q R : MetricProbabilitySpace.{u}}

/-- The common embedding of `P` and `R` obtained by gluing the common embeddings of `P`, `Q`
and of `Q`, `R` along the isometric copies of `Q.X`.  The gluing metric puts the two copies of
`Q.X` at distance `ε`; this is the approximate metric gluing of
`Mathlib.Topology.MetricSpace.Gluing`. -/
private noncomputable def gluedEmbedding (E₁ : CommonEmbedding P Q) (E₂ : CommonEmbedding Q R)
    (ε : ℝ) (hε : 0 < ε) : CommonEmbedding P R :=
  let m : MetricSpace (E₁.Z ⊕ E₂.Z) :=
    @Metric.glueMetricApprox _ _ Q.X _ _ (ProbabilityMeasure.nonempty Q.μ) E₁.j E₂.i ε hε (by
      intro p q
      rw [E₁.isom_j.dist_eq, E₂.isom_i.dist_eq, sub_self, abs_zero]
      positivity)
  letI : MetricSpace (E₁.Z ⊕ E₂.Z) := m
  letI : MeasurableSpace (E₁.Z ⊕ E₂.Z) := borel (E₁.Z ⊕ E₂.Z)
  { Z := E₁.Z ⊕ E₂.Z
    metric := m
    measurable := inferInstance
    borel := ⟨rfl⟩
    complete := inferInstance
    separable := inferInstance
    i := fun x => Sum.inl (E₁.i x)
    j := fun r => Sum.inr (E₂.j r)
    isom_i := Isometry.of_dist_eq (fun a b => by
      change dist (E₁.i a) (E₁.i b) = dist a b
      exact E₁.isom_i.dist_eq a b)
    isom_j := Isometry.of_dist_eq (fun a b => by
      change dist (E₂.j a) (E₂.j b) = dist a b
      exact E₂.isom_j.dist_eq a b) }

/-- The bundled statement of the Lévy--Prokhorov bound for `gluedEmbedding`.  Bundling it as a
structure keeps the local metric-space instances out of the proof of the public theorem. -/
private structure GluedLevyBound (E₁ : CommonEmbedding P Q) (E₂ : CommonEmbedding Q R)
    (ε : ℝ) (hε : 0 < ε) : Type u where
  proof :
    levyProkhorovEDist
        (((P.μ : Measure P.X).map (gluedEmbedding E₁ E₂ ε hε).i))
        (((R.μ : Measure R.X).map (gluedEmbedding E₁ E₂ ε hε).j)) ≤
      levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) +
      levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j) +
      ENNReal.ofReal ε

/-- The glued embedding is at Lévy--Prokhorov distance at most the sum of the two original
distances plus the gluing error. -/
private noncomputable def gluedLevyBound (E₁ : CommonEmbedding P Q) (E₂ : CommonEmbedding Q R)
    (ε : ℝ) (hε : 0 < ε) : GluedLevyBound E₁ E₂ ε hε := by
  letI : Nonempty Q.X := ProbabilityMeasure.nonempty Q.μ
  let m : MetricSpace (E₁.Z ⊕ E₂.Z) :=
    @Metric.glueMetricApprox _ _ Q.X _ _ (ProbabilityMeasure.nonempty Q.μ) E₁.j E₂.i ε hε (by
      intro p q
      rw [E₁.isom_j.dist_eq, E₂.isom_i.dist_eq, sub_self, abs_zero]
      positivity)
  letI : MetricSpace (E₁.Z ⊕ E₂.Z) := m
  letI : MeasurableSpace (E₁.Z ⊕ E₂.Z) := borel (E₁.Z ⊕ E₂.Z)
  haveI : BorelSpace (E₁.Z ⊕ E₂.Z) := ⟨rfl⟩
  have h_inl : Isometry (Sum.inl : E₁.Z → E₁.Z ⊕ E₂.Z) :=
    Isometry.of_dist_eq (fun _ _ => rfl)
  have h_inr : Isometry (Sum.inr : E₂.Z → E₁.Z ⊕ E₂.Z) :=
    Isometry.of_dist_eq (fun _ _ => rfl)
  let P' : Measure (E₁.Z ⊕ E₂.Z) := (P.μ : Measure P.X).map (fun x => Sum.inl (E₁.i x))
  let Q1' : Measure (E₁.Z ⊕ E₂.Z) := (Q.μ : Measure Q.X).map (fun q => Sum.inl (E₁.j q))
  let Q2' : Measure (E₁.Z ⊕ E₂.Z) := (Q.μ : Measure Q.X).map (fun q => Sum.inr (E₂.i q))
  let R' : Measure (E₁.Z ⊕ E₂.Z) := (R.μ : Measure R.X).map (fun r => Sum.inr (E₂.j r))
  have hPQ : levyProkhorovEDist P' Q1' ≤
      levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) := by
    have hP : P' = ((P.μ : Measure P.X).map E₁.i).map (Sum.inl : E₁.Z → E₁.Z ⊕ E₂.Z) := by
      rw [Measure.map_map h_inl.continuous.measurable E₁.isom_i.continuous.measurable]
      rfl
    have hQ : Q1' = ((Q.μ : Measure Q.X).map E₁.j).map (Sum.inl : E₁.Z → E₁.Z ⊕ E₂.Z) := by
      rw [Measure.map_map h_inl.continuous.measurable E₁.isom_j.continuous.measurable]
      rfl
    rw [hP, hQ]
    exact levyProkhorovEDist_map_le Sum.inl h_inl _ _
  have hQR : levyProkhorovEDist Q2' R' ≤
      levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j) := by
    have hQ : Q2' = ((Q.μ : Measure Q.X).map E₂.i).map (Sum.inr : E₂.Z → E₁.Z ⊕ E₂.Z) := by
      rw [Measure.map_map h_inr.continuous.measurable E₂.isom_i.continuous.measurable]
      rfl
    have hR : R' = ((R.μ : Measure R.X).map E₂.j).map (Sum.inr : E₂.Z → E₁.Z ⊕ E₂.Z) := by
      rw [Measure.map_map h_inr.continuous.measurable E₂.isom_j.continuous.measurable]
      rfl
    rw [hQ, hR]
    exact levyProkhorovEDist_map_le Sum.inr h_inr _ _
  have hdist (q : Q.X) : m.dist (Sum.inl (E₁.j q)) (Sum.inr (E₂.i q)) = ε := by
    change Metric.glueDist E₁.j E₂.i ε (Sum.inl (E₁.j q)) (Sum.inr (E₂.i q)) = ε
    rw [Metric.glueDist_glued_points]
  have hQ12 : levyProkhorovEDist Q1' Q2' ≤ ENNReal.ofReal ε := by
    apply levyProkhorovEDist_map_map_le_of_edist_le
      (fun q => Sum.inl (E₁.j q)) (fun q => Sum.inr (E₂.i q))
    · exact h_inl.continuous.measurable.comp E₁.isom_j.continuous.measurable
    · exact h_inr.continuous.measurable.comp E₂.isom_i.continuous.measurable
    · intro q
      rw [edist_dist]
      change ENNReal.ofReal (m.dist (Sum.inl (E₁.j q)) (Sum.inr (E₂.i q))) ≤
        ENNReal.ofReal ε
      rw [hdist q]
  have htri1 : levyProkhorovEDist P' R' ≤
      levyProkhorovEDist P' Q1' + levyProkhorovEDist Q1' R' :=
    levyProkhorovEDist_triangle _ _ _
  have htri2 : levyProkhorovEDist Q1' R' ≤
      levyProkhorovEDist Q1' Q2' + levyProkhorovEDist Q2' R' :=
    levyProkhorovEDist_triangle _ _ _
  have hmain : levyProkhorovEDist P' R' ≤
      levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) +
      levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j) +
      ENNReal.ofReal ε := by
    calc
      levyProkhorovEDist P' R' ≤ levyProkhorovEDist P' Q1' + levyProkhorovEDist Q1' R' :=
        htri1
      _ ≤ levyProkhorovEDist P' Q1' +
          (levyProkhorovEDist Q1' Q2' + levyProkhorovEDist Q2' R') := by gcongr
      _ ≤ levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) +
          (ENNReal.ofReal ε +
            levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j)) := by
        gcongr
      _ = levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) +
          levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j) +
          ENNReal.ofReal ε := by
        rw [add_comm (ENNReal.ofReal ε)]
        rw [add_assoc]
  exact ⟨hmain⟩

/-- The triangle inequality for the Gromov--Prokhorov distance: gluing the two common embeddings
along the middle space and applying the triangle inequality of the Lévy--Prokhorov distance. -/
theorem gromovProkhorovTriangle : GromovProkhorovTriangleStatement.{u} := by
  intro P Q R
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη hfin
  have hA : gromovProkhorovEDist P Q < ∞ :=
    lt_of_le_of_lt (le_add_right le_rfl) hfin
  have hB : gromovProkhorovEDist Q R < ∞ :=
    lt_of_le_of_lt (le_add_left le_rfl) hfin
  let δ : ℝ := (η : ℝ) / 3
  have hδ : 0 < δ := by positivity
  have hδpos : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨E₁, hE₁⟩ := iInf_lt_iff.mp (show gromovProkhorovEDist P Q <
      gromovProkhorovEDist P Q + ENNReal.ofReal δ from ENNReal.lt_add_right hA.ne hδpos.ne')
  obtain ⟨E₂, hE₂⟩ := iInf_lt_iff.mp (show gromovProkhorovEDist Q R <
      gromovProkhorovEDist Q R + ENNReal.ofReal δ from ENNReal.lt_add_right hB.ne hδpos.ne')
  have hglue := (gluedLevyBound E₁ E₂ δ hδ).proof
  have hgp : gromovProkhorovEDist P R ≤
      levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) +
      levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j) +
      ENNReal.ofReal δ :=
    (gromovProkhorovEDist_le_common P R (gluedEmbedding E₁ E₂ δ hδ)).trans hglue
  have hd3 : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ =
      ENNReal.ofReal (η : ℝ) := by
    have hδ0 : 0 ≤ δ := le_of_lt hδ
    rw [← ENNReal.ofReal_add hδ0 hδ0, ← ENNReal.ofReal_add (by positivity) hδ0]
    congr 1
    simp only [δ]
    ring
  have hmain : gromovProkhorovEDist P R <
      gromovProkhorovEDist P Q + gromovProkhorovEDist Q R + (η : ℝ≥0∞) := by
    calc
      gromovProkhorovEDist P R ≤
          levyProkhorovEDist ((P.μ : Measure P.X).map E₁.i) ((Q.μ : Measure Q.X).map E₁.j) +
          levyProkhorovEDist ((Q.μ : Measure Q.X).map E₂.i) ((R.μ : Measure R.X).map E₂.j) +
          ENNReal.ofReal δ := hgp
      _ < (gromovProkhorovEDist P Q + ENNReal.ofReal δ) +
          (gromovProkhorovEDist Q R + ENNReal.ofReal δ) + ENNReal.ofReal δ := by
        gcongr; simp
      _ ≤ gromovProkhorovEDist P Q + gromovProkhorovEDist Q R + (η : ℝ≥0∞) := by
        rw [show (gromovProkhorovEDist P Q + ENNReal.ofReal δ) +
            (gromovProkhorovEDist Q R + ENNReal.ofReal δ) + ENNReal.ofReal δ =
            gromovProkhorovEDist P Q + gromovProkhorovEDist Q R +
            (ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ) by abel]
        rw [hd3, ENNReal.ofReal_coe_nnreal]
  exact hmain.le


/-- The real-valued triangle inequality for the Gromov--Prokhorov distance. -/
theorem gromovProkhorovDist_triangle (P Q R : MetricProbabilitySpace.{u}) :
    gromovProkhorovDist P R ≤ gromovProkhorovDist P Q + gromovProkhorovDist Q R := by
  unfold gromovProkhorovDist
  rw [← ENNReal.toReal_add (gromovProkhorovEDist_lt_top P Q).ne
    (gromovProkhorovEDist_lt_top Q R).ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(gromovProkhorovEDist_lt_top P Q).ne,
      (gromovProkhorovEDist_lt_top Q R).ne⟩)
    (gromovProkhorovTriangle P Q R)

end DifferentialGeometry
