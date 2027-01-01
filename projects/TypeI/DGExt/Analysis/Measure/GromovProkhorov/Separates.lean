module

public import DGExt.Analysis.Measure.GromovProkhorov.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Separation for the Gromov--Prokhorov distance

This file proves `GromovProkhorovSeparatesStatement`: two metric probability spaces at
Gromov--Prokhorov distance zero admit a measure-preserving isometry between their supports.

The proof is the reconstruction argument of Greven--Pfaffelhuber--Winter,
*Convergence in distribution of random metric measure spaces*, PTRF 145 (2009),
Proposition 5.3.  Approximate isometric embeddings with vanishing Levy--Prokhorov
distance are converted into measurable approximate isometries; a Prokhorov limit of their
graphs is supported on the graph of an isometry, and the marginal condition gives measure
preservation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace DifferentialGeometry

universe u

/-! ### Extending an isometry from a dense subset -/

/-- A distance-preserving map from a dense subset of a metric space into a complete metric
space extends to a distance-preserving map on the whole space. -/
private theorem exists_isometry_extension_of_dense {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {D : Set X} (hD : Dense D) (f : D → Y)
    (hf : ∀ x y : D, dist (f x) (f y) = dist x y) :
    ∃ F : X → Y, (∀ x : D, F x = f x) ∧ ∀ x y : X, dist (F x) (F y) = dist x y := by
  classical
  have hchoose : ∀ x : X, ∃ u : ℕ → D, Tendsto (fun n => (u n : X)) atTop (𝓝 x) := by
    intro x
    have hx : x ∈ closure D := hD x
    have hnear : ∀ n : ℕ, ∃ y : D, dist x (y : X) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases Metric.mem_closure_iff.mp hx (1 / ((n : ℝ) + 1)) hpos with ⟨y, hyD, hxy⟩
      exact ⟨⟨y, hyD⟩, by simpa [dist_comm] using hxy⟩
    choose u hu using hnear
    refine ⟨u, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have hbound : ∀ n : ℕ, dist (u n : X) x ≤ 1 / ((n : ℝ) + 1) :=
      fun n => by rw [dist_comm]; exact (hu n).le
    exact squeeze_zero (fun n => dist_nonneg) hbound tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu using hchoose
  have hcauchy : ∀ x : X, CauchySeq (fun n => f (u x n)) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hx : CauchySeq (fun n => (u x n : X)) := (hu x).cauchySeq
    rw [Metric.cauchySeq_iff] at hx
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨N, fun m hm n hn => by
      rw [hf (u x m) (u x n)]
      exact hN m hm n hn⟩
  have hconv : ∀ x : X, ∃ y : Y, Tendsto (fun n => f (u x n)) atTop (𝓝 y) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  choose F hF using hconv
  have hF_eq : ∀ x : D, F (x : X) = f x := by
    intro x
    have hux : Tendsto (fun n => (u x n : X)) atTop (𝓝 (x : X)) := hu x
    have hdist : Tendsto (fun n => dist (f (u x n)) (f x)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n => dist (u x n : X) (x : X)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hux
      refine hcomp.congr' ?_
      filter_upwards with n
      exact (hf (u x n) x).symm
    have hlim : Tendsto (fun n => f (u x n)) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.mpr hdist
    exact tendsto_nhds_unique (hF x) hlim
  refine ⟨F, hF_eq, ?_⟩
  intro x y
  have hx : Tendsto (fun n => f (u x n)) atTop (𝓝 (F x)) := hF x
  have hy : Tendsto (fun n => f (u y n)) atTop (𝓝 (F y)) := hF y
  have hdist : Tendsto (fun n => dist (f (u x n)) (f (u y n))) atTop (𝓝 (dist (F x) (F y))) :=
    (continuous_dist.tendsto (F x, F y)).comp (hx.prodMk_nhds hy)
  have hxy : Tendsto (fun n => dist (u x n : X) (u y n : X)) atTop (𝓝 (dist x y)) :=
    (continuous_dist.tendsto (x, y)).comp ((hu x).prodMk_nhds (hu y))
  have heq : (fun n => dist (f (u x n)) (f (u y n))) = fun n => dist (u x n : X) (u y n : X) := by
    funext n
    exact hf (u x n) (u y n)
  rw [heq] at hdist
  exact tendsto_nhds_unique hdist hxy

/-! ### From approximate embeddings to a measurable approximate isometry -/

/-- Auxiliary bound: if `y : P.X → Q.X` is measurable, takes values in the support of `Q`,
and is close to a common isometric embedding on all but a set of `P`-measure at most
`2 ε`, then the push-forward of `P.μ` under `y` is at Levy--Prokhorov distance at most
`4 ε` from `Q.μ`. -/
private theorem levyProkhorovEDist_map_le_of_approx {P Q : MetricProbabilitySpace.{u}}
    (E : CommonEmbedding P Q) {ε : ℝ} (hε : 0 < ε)
    (hLP : levyProkhorovEDist ((P.μ : Measure P.X).map E.i)
        ((Q.μ : Measure Q.X).map E.j) < ENNReal.ofReal ε)
    (y : P.X → Q.X) (hy_meas : Measurable y)
    (hbad : (P.μ : Measure P.X) {x | 3 * ε ≤ dist (E.i x) (E.j (y x))} ≤
      ENNReal.ofReal (2 * ε)) :
    levyProkhorovEDist ((P.μ : Measure P.X).map y) (Q.μ : Measure Q.X) ≤
      ENNReal.ofReal (4 * ε) := by
  classical
  let μ : Measure P.X := P.μ
  let ν : Measure Q.X := Q.μ
  let bad : Set P.X := {x | 3 * ε ≤ dist (E.i x) (E.j (y x))}
  let good : Set P.X := badᶜ
  have hbad_meas : MeasurableSet bad := by
    exact measurableSet_le measurable_const
      (E.isom_i.continuous.measurable.dist (E.isom_j.continuous.measurable.comp hy_meas))
  have hgood_meas : MeasurableSet good := hbad_meas.compl
  have hbad_le : μ bad ≤ ENNReal.ofReal (2 * ε) := hbad
  -- The image of a Borel set under the isometric embedding `E.j` is Borel.
  have hPolishP : PolishSpace P.X := inferInstance
  have hPolishQ : PolishSpace Q.X := inferInstance
  have hpreimage (r : ℝ) (B : Set Q.X) :
      E.j ⁻¹' thickening r (E.j '' B) = thickening r B := by
    ext z
    simp only [mem_preimage, mem_thickening_iff]
    constructor
    · rintro ⟨w, ⟨b, hb, rfl⟩, hd⟩
      exact ⟨b, hb, by rwa [E.isom_j.dist_eq] at hd⟩
    · rintro ⟨b, hb, hd⟩
      exact ⟨E.j b, ⟨b, hb, rfl⟩, by rwa [E.isom_j.dist_eq]⟩
  have hleft : ∀ B : Set Q.X, MeasurableSet B →
      (μ.map y) B ≤ ν (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := by
    intro B hB
    have hBimage : MeasurableSet (E.j '' B) :=
      hB.image_of_continuousOn_injOn E.isom_j.continuous.continuousOn E.isom_j.injective.injOn
    have hstep1 : (μ.map y) B ≤ μ ((y ⁻¹' B) ∩ good) + ENNReal.ofReal (2 * ε) := by
      rw [Measure.map_apply hy_meas hB]
      calc
        μ (y ⁻¹' B) ≤ μ (((y ⁻¹' B) ∩ good) ∪ bad) := by
          apply measure_mono
          intro x hx
          by_cases hxb : x ∈ bad
          · exact Or.inr hxb
          · exact Or.inl ⟨hx, hxb⟩
        _ ≤ μ ((y ⁻¹' B) ∩ good) + μ bad := measure_union_le _ _
        _ ≤ μ ((y ⁻¹' B) ∩ good) + ENNReal.ofReal (2 * ε) := by
          gcongr
    have hstep2 : μ ((y ⁻¹' B) ∩ good) ≤
        (μ.map E.i) (thickening (3 * ε) (E.j '' B)) := by
      rw [Measure.map_apply E.isom_i.continuous.measurable
        (isOpen_thickening.measurableSet)]
      apply measure_mono
      intro x hx
      have hxB : y x ∈ B := hx.1
      have hxgood : x ∉ bad := hx.2
      have hdist : dist (E.i x) (E.j (y x)) < 3 * ε := lt_of_not_ge hxgood
      exact mem_thickening_iff.mpr ⟨E.j (y x), ⟨y x, hxB, rfl⟩, hdist⟩
    have hstep3 : (μ.map E.i) (thickening (3 * ε) (E.j '' B)) ≤
        (ν.map E.j) (thickening ε (thickening (3 * ε) (E.j '' B))) + ENNReal.ofReal ε := by
      have := left_measure_le_of_levyProkhorovEDist_lt (μ := μ.map E.i) (ν := ν.map E.j)
        (c := ENNReal.ofReal ε) (B := thickening (3 * ε) (E.j '' B)) hLP
        (isOpen_thickening.measurableSet)
      simpa [ENNReal.toReal_ofReal hε.le] using this
    have hstep4 : (ν.map E.j) (thickening ε (thickening (3 * ε) (E.j '' B))) ≤
        ν (thickening (4 * ε) B) := by
      rw [Measure.map_apply E.isom_j.continuous.measurable
        (isOpen_thickening.measurableSet)]
      calc
        ν (E.j ⁻¹' thickening ε (thickening (3 * ε) (E.j '' B)))
            ≤ ν (thickening (ε + 3 * ε) B) := by
          apply measure_mono
          intro z hz
          rw [mem_preimage, mem_thickening_iff] at hz
          obtain ⟨s, hs, hzs⟩ := hz
          rw [mem_thickening_iff] at hs
          obtain ⟨w, hw, hsw⟩ := hs
          rcases hw with ⟨b, hb, rfl⟩
          rw [mem_thickening_iff]
          refine ⟨b, hb, ?_⟩
          calc
            dist z b = dist (E.j z) (E.j b) := by rw [E.isom_j.dist_eq]
            _ ≤ dist (E.j z) s + dist s (E.j b) := dist_triangle _ _ _
            _ < ε + 3 * ε := add_lt_add hzs hsw
            _ = ε + 3 * ε := by ring
        _ = ν (thickening (4 * ε) B) := by ring_nf
    calc
      (μ.map y) B ≤ μ ((y ⁻¹' B) ∩ good) + ENNReal.ofReal (2 * ε) := hstep1
      _ ≤ (μ.map E.i) (thickening (3 * ε) (E.j '' B)) + ENNReal.ofReal (2 * ε) := by
        gcongr
      _ ≤ ((ν.map E.j) (thickening ε (thickening (3 * ε) (E.j '' B))) +
            ENNReal.ofReal ε) + ENNReal.ofReal (2 * ε) := by
        gcongr
      _ ≤ ν (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := by
        have hsum : ENNReal.ofReal ε + ENNReal.ofReal (2 * ε) = ENNReal.ofReal (3 * ε) := by
          rw [← ENNReal.ofReal_add hε.le (by positivity)]
          congr 1
          ring
        calc
          ((ν.map E.j) (thickening ε (thickening (3 * ε) (E.j '' B))) +
              ENNReal.ofReal ε) + ENNReal.ofReal (2 * ε)
              = (ν.map E.j) (thickening ε (thickening (3 * ε) (E.j '' B))) +
                (ENNReal.ofReal ε + ENNReal.ofReal (2 * ε)) := by abel
          _ ≤ ν (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := by
            rw [hsum]
            gcongr
  have hright : ∀ B : Set Q.X, MeasurableSet B →
      ν B ≤ (μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := by
    intro B hB
    have hBimage : MeasurableSet (E.j '' B) :=
      hB.image_of_continuousOn_injOn E.isom_j.continuous.continuousOn E.isom_j.injective.injOn
    have hνB : (ν.map E.j) (E.j '' B) = ν B := by
      rw [Measure.map_apply E.isom_j.continuous.measurable hBimage,
        Set.preimage_image_eq _ E.isom_j.injective]
    have hstep1 : ν B ≤ (μ.map E.i) (thickening ε (E.j '' B)) + ENNReal.ofReal ε := by
      rw [← hνB]
      have := left_measure_le_of_levyProkhorovEDist_lt (μ := ν.map E.j) (ν := μ.map E.i)
        (c := ENNReal.ofReal ε) (B := E.j '' B) ?_ hBimage
      · simpa [ENNReal.toReal_ofReal hε.le] using this
      · rwa [levyProkhorovEDist_comm]
    have hstep2 : (μ.map E.i) (thickening ε (E.j '' B)) ≤
        (μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (2 * ε) := by
      rw [Measure.map_apply E.isom_i.continuous.measurable
        (isOpen_thickening.measurableSet)]
      calc
        μ (E.i ⁻¹' thickening ε (E.j '' B)) ≤
            μ ((E.i ⁻¹' thickening ε (E.j '' B)) ∩ good) + ENNReal.ofReal (2 * ε) := by
          calc
            μ (E.i ⁻¹' thickening ε (E.j '' B)) ≤
                μ (((E.i ⁻¹' thickening ε (E.j '' B)) ∩ good) ∪ bad) := by
              apply measure_mono
              intro x hx
              by_cases hxb : x ∈ bad
              · exact Or.inr hxb
              · exact Or.inl ⟨hx, hxb⟩
            _ ≤ μ ((E.i ⁻¹' thickening ε (E.j '' B)) ∩ good) + μ bad :=
              measure_union_le _ _
            _ ≤ μ ((E.i ⁻¹' thickening ε (E.j '' B)) ∩ good) +
                ENNReal.ofReal (2 * ε) := by gcongr
        _ ≤ μ (y ⁻¹' thickening (4 * ε) B) + ENNReal.ofReal (2 * ε) := by
          gcongr
          intro x hx
          have hxgood : x ∉ bad := hx.2
          have hdist_bad : dist (E.i x) (E.j (y x)) < 3 * ε := lt_of_not_ge hxgood
          rw [mem_inter_iff, mem_preimage, mem_thickening_iff] at hx
          rw [mem_preimage, mem_thickening_iff]
          obtain ⟨z, hz, hxz⟩ := hx.1
          rcases hz with ⟨b, hb, rfl⟩
          refine ⟨b, hb, ?_⟩
          calc
            dist (y x) b = dist (E.j (y x)) (E.j b) := by rw [E.isom_j.dist_eq]
            _ ≤ dist (E.j (y x)) (E.i x) + dist (E.i x) (E.j b) := dist_triangle _ _ _
            _ < 3 * ε + ε := add_lt_add (by simpa only [dist_comm] using hdist_bad) hxz
            _ = 4 * ε := by ring
        _ = (μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (2 * ε) := by
          rw [Measure.map_apply hy_meas (isOpen_thickening.measurableSet)]
    calc
      ν B ≤ (μ.map E.i) (thickening ε (E.j '' B)) + ENNReal.ofReal ε := hstep1
      _ ≤ ((μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (2 * ε)) +
            ENNReal.ofReal ε := by gcongr
      _ ≤ (μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := by
        have hsum : ENNReal.ofReal (2 * ε) + ENNReal.ofReal ε = ENNReal.ofReal (3 * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) hε.le]
          congr 1
          ring
        calc
          ((μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (2 * ε)) + ENNReal.ofReal ε
              = (μ.map y) (thickening (4 * ε) B) +
                (ENNReal.ofReal (2 * ε) + ENNReal.ofReal ε) := by abel
          _ ≤ (μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := by
            rw [hsum]
  refine levyProkhorovEDist_le_of_forall _ _ (ENNReal.ofReal (4 * ε)) ?_
  intro η B hη hηtop hB
  have hηreal : 4 * ε < η.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hηtop.ne).mp hη
  have h4le : 4 * ε ≤ η.toReal := hηreal.le
  have h3le : ENNReal.ofReal (3 * ε) ≤ η := by
    rw [ENNReal.ofReal_le_iff_le_toReal hηtop.ne]
    nlinarith [hε.le, h4le]
  constructor
  · calc
      (μ.map y) B ≤ ν (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := hleft B hB
      _ ≤ ν (thickening η.toReal B) + η := by
        have hmono : thickening (4 * ε) B ⊆ thickening η.toReal B :=
          thickening_mono h4le B
        exact add_le_add (measure_mono hmono) h3le
  · calc
      ν B ≤ (μ.map y) (thickening (4 * ε) B) + ENNReal.ofReal (3 * ε) := hright B hB
      _ ≤ (μ.map y) (thickening η.toReal B) + η := by
        have hmono : thickening (4 * ε) B ⊆ thickening η.toReal B :=
          thickening_mono h4le B
        exact add_le_add (measure_mono hmono) h3le

/-- From a common embedding at Levy--Prokhorov distance `< ε`, construct a measurable map
`y : P.X → Q.X` into the support of `Q` which is within `3 ε` of the embedding of `P`
outside a set of `P`-measure at most `2 ε`. -/
private theorem exists_approx_map {P Q : MetricProbabilitySpace.{u}}
    (E : CommonEmbedding P Q) {ε : ℝ} (hε : 0 < ε)
    (hLP : levyProkhorovEDist ((P.μ : Measure P.X).map E.i)
      ((Q.μ : Measure Q.X).map E.j) < ENNReal.ofReal ε) :
    ∃ y : P.X → Q.X, Measurable y ∧
      (∀ x : P.X, y x ∈ (Q.μ : Measure Q.X).support) ∧
      (P.μ : Measure P.X) {x | 3 * ε ≤ dist (E.i x) (E.j (y x))} ≤
        ENNReal.ofReal (2 * ε) := by
  classical
  let ν : Measure Q.X := Q.μ
  have hνne : ν ≠ 0 := by
    intro h
    have h' := congrArg (fun m : Measure Q.X => m Set.univ) h
    simp [ν] at h'
  have hne_supp : Nonempty ν.support := (Measure.nonempty_support hνne).to_subtype
  have hsep_supp : TopologicalSpace.SeparableSpace ν.support :=
    (TopologicalSpace.IsSeparable.of_separableSpace ν.support).separableSpace
  let Dsub : ℕ → ν.support :=
    @TopologicalSpace.denseSeq ν.support _ hsep_supp hne_supp
  let D : ℕ → Q.X := fun n => (Dsub n : Q.X)
  have hDense : DenseRange Dsub :=
    @TopologicalSpace.denseRange_denseSeq ν.support _ hsep_supp hne_supp
  have hDense_ambient : ∀ y ∈ ν.support, ∀ η > 0, ∃ n, dist y (D n) < η := by
    intro y hy η hη
    have hy' : (⟨y, hy⟩ : ν.support) ∈ closure (Set.range Dsub) := hDense ⟨y, hy⟩
    rw [Metric.mem_closure_iff] at hy'
    obtain ⟨⟨z, hz⟩, hzrange, hdist⟩ := hy' η hη
    rcases hzrange with ⟨n, hzn⟩
    refine ⟨n, ?_⟩
    rw [← hzn] at hdist
    simpa [D, Subtype.dist_eq] using hdist
  let good : Set P.X := {x | ∃ n, dist (E.i x) (E.j (D n)) < 3 * ε}
  have hgood_open : IsOpen good := by
    rw [show good = ⋃ n, {x : P.X | dist (E.i x) (E.j (D n)) < 3 * ε} by
      ext x
      simp [good]]
    exact isOpen_iUnion fun n =>
      isOpen_lt (E.isom_i.continuous.dist (E.isom_j.continuous.comp continuous_const))
        continuous_const
  have hgood_meas : MeasurableSet good := hgood_open.measurableSet
  let p (x : P.X) (n : ℕ) : Prop :=
    if x ∈ good then dist (E.i x) (E.j (D n)) < 3 * ε else n = 0
  have hp : ∀ x : P.X, ∃ n, p x n := by
    intro x
    by_cases hx : x ∈ good
    · rcases hx with ⟨n, hn⟩
      have hx' : x ∈ good := ⟨n, hn⟩
      exact ⟨n, by simp [p, hx', hn]⟩
    · exact ⟨0, by simp [p, hx]⟩
  have hp_meas : ∀ n : ℕ, MeasurableSet {x : P.X | p x n} := by
    intro n
    have hdist_meas : MeasurableSet {x : P.X | dist (E.i x) (E.j (D n)) < 3 * ε} :=
      (isOpen_lt (E.isom_i.continuous.dist (E.isom_j.continuous.comp continuous_const))
        continuous_const).measurableSet
    by_cases hn : n = 0
    · have hset : {x : P.X | p x n} = goodᶜ ∪ {x : P.X | dist (E.i x) (E.j (D n)) < 3 * ε} := by
        ext x
        by_cases hx : x ∈ good <;> simp [p, hn, hx]
      rw [hset]
      exact hgood_meas.compl.union hdist_meas
    · have hset : {x : P.X | p x n} = good ∩ {x : P.X | dist (E.i x) (E.j (D n)) < 3 * ε} := by
        ext x
        by_cases hx : x ∈ good <;> simp [p, hn, hx]
      rw [hset]
      exact hgood_meas.inter hdist_meas
  let nfun : P.X → ℕ := fun x => Nat.find (hp x)
  have hnf_meas : Measurable nfun := measurable_find hp hp_meas
  let y : P.X → Q.X := fun x => D (nfun x)
  have hy_meas : Measurable y := (measurable_from_nat (f := D)).comp hnf_meas
  have hy_supp : ∀ x : P.X, y x ∈ ν.support := fun x => (Dsub (nfun x)).property
  refine ⟨y, hy_meas, hy_supp, ?_⟩
  have hbad_eq : {x : P.X | 3 * ε ≤ dist (E.i x) (E.j (y x))} = goodᶜ := by
    ext x
    constructor
    · intro hx hg
      have hspec : p x (nfun x) := Nat.find_spec (hp x)
      have hlt : dist (E.i x) (E.j (D (nfun x))) < 3 * ε := by
        simpa [p, hg] using hspec
      exact not_le_of_gt hlt hx
    · intro hx
      exact le_of_not_gt fun hlt => hx ⟨nfun x, by simpa [y] using hlt⟩
  rw [hbad_eq]
  have hclosed : IsClosed goodᶜ := hgood_open.isClosed_compl
  have hreg : (P.μ : Measure P.X).InnerRegularCompactLTTop := inferInstance
  obtain ⟨K, hKsub, hKcomp, hKmeasure⟩ :=
    @MeasurableSet.exists_isCompact_lt_add P.X _ (P.μ : Measure P.X) _ hreg
      (A := goodᶜ) hclosed.measurableSet (measure_ne_top _ _)
      (ε := ENNReal.ofReal ε) (by exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hK_le : (P.μ : Measure P.X) K ≤ ENNReal.ofReal ε := by
    have hBmeas : MeasurableSet (E.i '' K) :=
      (hKcomp.image E.isom_i.continuous).isClosed.measurableSet
    have hLPK := left_measure_le_of_levyProkhorovEDist_lt (μ := (P.μ : Measure P.X).map E.i)
      (ν := (Q.μ : Measure Q.X).map E.j) (c := ENNReal.ofReal ε)
      (B := E.i '' K) hLP hBmeas
    rw [Measure.map_apply E.isom_i.continuous.measurable hBmeas,
      Set.preimage_image_eq _ E.isom_i.injective,
      ENNReal.toReal_ofReal hε.le] at hLPK
    have hzero : ((Q.μ : Measure Q.X).map E.j) (thickening ε (E.i '' K)) = 0 := by
      rw [Measure.map_apply E.isom_j.continuous.measurable
        (isOpen_thickening.measurableSet)]
      apply measure_mono_null _ (Measure.measure_compl_support_of_innerRegular
        (μ := (Q.μ : Measure Q.X)))
      intro z hz hzsupp
      rw [mem_preimage, mem_thickening_iff] at hz
      obtain ⟨w, hw, hzw⟩ := hz
      rcases hw with ⟨x, hxK, rfl⟩
      have hxgood : x ∉ good := hKsub hxK
      have hxD : ∀ n : ℕ, 3 * ε ≤ dist (E.i x) (E.j (D n)) := by
        intro n
        exact le_of_not_gt fun hlt => hxgood ⟨n, hlt⟩
      obtain ⟨n, hn⟩ := hDense_ambient z hzsupp ε hε
      have hclose : dist (E.i x) (E.j (D n)) < 3 * ε := by
        calc
          dist (E.i x) (E.j (D n)) ≤ dist (E.i x) (E.j z) + dist (E.j z) (E.j (D n)) :=
            dist_triangle _ _ _
          _ < ε + ε := by
            gcongr
            · rwa [dist_comm]
            · simpa [E.isom_j.dist_eq] using hn
          _ < 3 * ε := by nlinarith
      exact not_le_of_gt hclose (hxD n)
    rw [hzero, zero_add] at hLPK
    exact hLPK
  have htwo : ENNReal.ofReal ε + ENNReal.ofReal ε = ENNReal.ofReal (2 * ε) := by
    rw [← ENNReal.ofReal_add hε.le hε.le]
    congr 1
    ring
  calc
    (P.μ : Measure P.X) goodᶜ ≤ (P.μ : Measure P.X) K + ENNReal.ofReal ε := hKmeasure.le
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (2 * ε) := htwo


/-! ### The support of a zero-distortion coupling is a graph of an isometry -/

/-- Metric perturbation lemma: if two pairs are separated in distortion by at least `8 r`,
then every pair in the product of the `r`-balls around them has distortion at least `r`. -/
private lemma abs_dist_sub_gt_of_mem_balls {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p q : X × Y) {r : ℝ} (hr : 0 < r)
    (hsep : 8 * r < |dist p.1 q.1 - dist p.2 q.2|) :
    ∀ z ∈ (ball p.1 r ×ˢ ball p.2 r) ×ˢ (ball q.1 r ×ˢ ball q.2 r),
      r < |dist z.1.1 z.2.1 - dist z.1.2 z.2.2| := by
  rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
  simp only [mem_ball] at hx1 hy1 hx2 hy2
  have hx1' : dist p.1 x1 < r := by simpa [dist_comm] using hx1
  have hx2' : dist q.1 x2 < r := by simpa [dist_comm] using hx2
  have hy1' : dist p.2 y1 < r := by simpa [dist_comm] using hy1
  have hy2' : dist q.2 y2 < r := by simpa [dist_comm] using hy2
  have hx_upper : dist x1 x2 < dist p.1 q.1 + 2 * r := by
    have h := dist_triangle4 x1 p.1 q.1 x2
    linarith
  have hx_lower : dist p.1 q.1 - 2 * r < dist x1 x2 := by
    have h := dist_triangle4 p.1 x1 x2 q.1
    linarith
  have hy_upper : dist y1 y2 < dist p.2 q.2 + 2 * r := by
    have h := dist_triangle4 y1 p.2 q.2 y2
    linarith
  have hy_lower : dist p.2 q.2 - 2 * r < dist y1 y2 := by
    have h := dist_triangle4 p.2 y1 y2 q.2
    linarith
  rcases le_or_gt (dist p.1 q.1) (dist p.2 q.2) with hle | hgt
  · have hdiff : 8 * r < dist p.2 q.2 - dist p.1 q.1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep
      linarith
    have hlt : dist x1 x2 < dist y1 y2 := by linarith
    rw [abs_of_neg (sub_neg.mpr hlt)]
    linarith
  · have hdiff : 8 * r < dist p.1 q.1 - dist p.2 q.2 := by
      rw [abs_of_pos (sub_pos.mpr hgt)] at hsep
      linarith
    have hlt : dist y1 y2 < dist x1 x2 := by linarith
    rw [abs_of_pos (sub_pos.mpr hlt)]
    linarith

/-- If a coupling of two probability measures is concentrated on pairs at zero distortion,
then its support is the graph of a distance-preserving map, and its marginals determine the
push-forward measure. -/
theorem measurePreservingIsometryOnSupports_of_coupling {P Q : MetricProbabilitySpace.{u}}
    (γ : ProbabilityMeasure (P.X × Q.X))
    (hγfst : γ.map Prod.fst = P.μ) (hγsnd : γ.map Prod.snd = Q.μ)
    (hzero : ∀ η > 0, ((γ.prod γ : ProbabilityMeasure
      ((P.X × Q.X) × (P.X × Q.X))) : Measure ((P.X × Q.X) × (P.X × Q.X)))
      {p : (P.X × Q.X) × (P.X × Q.X) | η <
        |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} = 0) :
    MetricProbabilitySpace.MeasurePreservingIsometryOnSupports P Q := by
  classical
  let μ : Measure P.X := P.μ
  let ν : Measure Q.X := Q.μ
  let S : Set (P.X × Q.X) := (γ : Measure (P.X × Q.X)).support
  have hS_ae : (γ : Measure (P.X × Q.X)) Sᶜ = 0 :=
    Measure.measure_compl_support_of_innerRegular (μ := (γ : Measure (P.X × Q.X)))
  have hpos_of_mem : ∀ p ∈ S, ∀ U : Set (P.X × Q.X), IsOpen U → p ∈ U →
      0 < (γ : Measure (P.X × Q.X)) U := by
    intro p hp U hU hpm
    exact (Measure.mem_support_iff_forall (μ := (γ : Measure (P.X × Q.X))) p).mp hp U
      (hU.mem_nhds hpm)
  -- Zero distortion on all pairs in the support.
  have hzero_all : ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 = dist p.2 q.2 := by
    intro p hp q hq
    by_contra hne
    have habs : 0 < |dist p.1 q.1 - dist p.2 q.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let r : ℝ := |dist p.1 q.1 - dist p.2 q.2| / 16
    have hr : 0 < r := by dsimp [r]; positivity
    have hsep : 8 * r < |dist p.1 q.1 - dist p.2 q.2| := by
      dsimp [r]
      linarith
    let A : Set (P.X × Q.X) := ball p.1 r ×ˢ ball p.2 r
    let B : Set (P.X × Q.X) := ball q.1 r ×ˢ ball q.2 r
    have hAopen : IsOpen A := isOpen_ball.prod isOpen_ball
    have hBopen : IsOpen B := isOpen_ball.prod isOpen_ball
    have hpA : p ∈ A := ⟨mem_ball_self hr, mem_ball_self hr⟩
    have hqB : q ∈ B := ⟨mem_ball_self hr, mem_ball_self hr⟩
    have hApos : 0 < (γ : Measure (P.X × Q.X)) A := hpos_of_mem p hp A hAopen hpA
    have hBpos : 0 < (γ : Measure (P.X × Q.X)) B := hpos_of_mem q hq B hBopen hqB
    have hprod : ((γ.prod γ : ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) :
        Measure ((P.X × Q.X) × (P.X × Q.X))) (A ×ˢ B) =
        (γ : Measure (P.X × Q.X)) A * (γ : Measure (P.X × Q.X)) B := by
      simpa only [ProbabilityMeasure.toMeasure_prod] using
        (Measure.prod_prod (μ := (γ : Measure (P.X × Q.X)))
          (ν := (γ : Measure (P.X × Q.X))) (s := A) (t := B))
    have hprodpos : 0 < ((γ.prod γ : ProbabilityMeasure
        ((P.X × Q.X) × (P.X × Q.X))) :
        Measure ((P.X × Q.X) × (P.X × Q.X))) (A ×ˢ B) := by
      rw [hprod]
      exact ENNReal.mul_pos hApos.ne' hBpos.ne'
    have hsub : A ×ˢ B ⊆ {z : (P.X × Q.X) × (P.X × Q.X) |
        r < |dist z.1.1 z.2.1 - dist z.1.2 z.2.2|} := by
      rintro ⟨z, w⟩ hz
      exact abs_dist_sub_gt_of_mem_balls p q hr hsep ⟨z, w⟩ hz
    have hle : ((γ.prod γ : ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) :
        Measure ((P.X × Q.X) × (P.X × Q.X))) (A ×ˢ B) ≤ 0 := by
      calc
        _ ≤ ((γ.prod γ : ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) :
              Measure ((P.X × Q.X) × (P.X × Q.X)))
              {z : (P.X × Q.X) × (P.X × Q.X) |
                r < |dist z.1.1 z.2.1 - dist z.1.2 z.2.2|} := measure_mono hsub
        _ = 0 := hzero r hr
    exact not_lt_of_ge hle hprodpos
  -- Uniqueness of the second coordinate over a fixed first coordinate.
  have hunique : ∀ x : P.X, ∀ y1 y2 : Q.X, (x, y1) ∈ S → (x, y2) ∈ S → y1 = y2 := by
    intro x y1 y2 h1 h2
    by_contra hne
    have hdistpos : 0 < dist y1 y2 := dist_pos.mpr hne
    let r : ℝ := dist y1 y2 / 16
    have hr : 0 < r := by dsimp [r]; positivity
    have hsep : 8 * r < |dist (x, y1).1 (x, y2).1 - dist (x, y1).2 (x, y2).2| := by
      dsimp [r]
      rw [show dist (x, y1).1 (x, y2).1 = 0 by simp,
        show dist (x, y1).2 (x, y2).2 = dist y1 y2 by rfl,
        zero_sub, abs_neg, abs_of_pos hdistpos]
      linarith
    let A : Set (P.X × Q.X) := ball x r ×ˢ ball y1 r
    let B : Set (P.X × Q.X) := ball x r ×ˢ ball y2 r
    have hAopen : IsOpen A := isOpen_ball.prod isOpen_ball
    have hBopen : IsOpen B := isOpen_ball.prod isOpen_ball
    have hpA : (x, y1) ∈ A := ⟨mem_ball_self hr, mem_ball_self hr⟩
    have hqB : (x, y2) ∈ B := ⟨mem_ball_self hr, mem_ball_self hr⟩
    have hApos : 0 < (γ : Measure (P.X × Q.X)) A := hpos_of_mem (x, y1) h1 A hAopen hpA
    have hBpos : 0 < (γ : Measure (P.X × Q.X)) B := hpos_of_mem (x, y2) h2 B hBopen hqB
    have hprod : ((γ.prod γ : ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) :
        Measure ((P.X × Q.X) × (P.X × Q.X))) (A ×ˢ B) =
        (γ : Measure (P.X × Q.X)) A * (γ : Measure (P.X × Q.X)) B := by
      simpa only [ProbabilityMeasure.toMeasure_prod] using
        (Measure.prod_prod (μ := (γ : Measure (P.X × Q.X)))
          (ν := (γ : Measure (P.X × Q.X))) (s := A) (t := B))
    have hprodpos : 0 < ((γ.prod γ : ProbabilityMeasure
        ((P.X × Q.X) × (P.X × Q.X))) :
        Measure ((P.X × Q.X) × (P.X × Q.X))) (A ×ˢ B) := by
      rw [hprod]
      exact ENNReal.mul_pos hApos.ne' hBpos.ne'
    have hsub : A ×ˢ B ⊆ {z : (P.X × Q.X) × (P.X × Q.X) |
        r < |dist z.1.1 z.2.1 - dist z.1.2 z.2.2|} := by
      rintro ⟨z, w⟩ hz
      exact abs_dist_sub_gt_of_mem_balls (x, y1) (x, y2) hr hsep ⟨z, w⟩ hz
    have hle : ((γ.prod γ : ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) :
        Measure ((P.X × Q.X) × (P.X × Q.X))) (A ×ˢ B) ≤ 0 := by
      calc
        _ ≤ ((γ.prod γ : ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) :
              Measure ((P.X × Q.X) × (P.X × Q.X)))
              {z : (P.X × Q.X) × (P.X × Q.X) |
                r < |dist z.1.1 z.2.1 - dist z.1.2 z.2.2|} := measure_mono hsub
        _ = 0 := hzero r hr
    exact not_lt_of_ge hle hprodpos
    -- Marginals as measures.
  have hγ_fst_apply : ∀ A : Set P.X, MeasurableSet A →
      (γ : Measure (P.X × Q.X)) (A ×ˢ Set.univ) = μ A := by
    intro A hA
    have hfst : ((γ : Measure (P.X × Q.X)).map Prod.fst) = μ := by
      simpa [ProbabilityMeasure.toMeasure_map, μ] using
        congrArg (fun m : ProbabilityMeasure P.X => (m : Measure P.X)) hγfst
    have h := congrArg (fun m : Measure P.X => m A) hfst
    rw [Measure.map_apply measurable_fst hA] at h
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Q.X) := by
      ext p
      exact ⟨fun hp => ⟨hp, trivial⟩, fun hp => hp.1⟩
    rw [hpre] at h
    exact h
  have hγ_snd_apply : ∀ B : Set Q.X, MeasurableSet B →
      (γ : Measure (P.X × Q.X)) (Set.univ ×ˢ B) = ν B := by
    intro B hB
    have hsnd : ((γ : Measure (P.X × Q.X)).map Prod.snd) = ν := by
      simpa [ProbabilityMeasure.toMeasure_map, ν] using
        congrArg (fun m : ProbabilityMeasure Q.X => (m : Measure Q.X)) hγsnd
    have h := congrArg (fun m : Measure Q.X => m B) hsnd
    rw [Measure.map_apply measurable_snd hB] at h
    have hpre : Prod.snd ⁻¹' B = (Set.univ : Set P.X) ×ˢ B := by
      ext p
      exact ⟨fun hp => ⟨trivial, hp⟩, fun hp => hp.2⟩
    rw [hpre] at h
    exact h
  have hS_snd : ∀ y : Q.X, (∃ x : P.X, (x, y) ∈ S) → y ∈ ν.support := by
    intro y ⟨x, hxy⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, ⟨hyV, hVopen⟩, hVU⟩ := (nhds_basis_opens y).mem_iff.mp hU
    have hpos : 0 < (γ : Measure (P.X × Q.X)) (Set.univ ×ˢ V) :=
      hpos_of_mem (x, y) hxy (Set.univ ×ˢ V) (isOpen_univ.prod hVopen)
        ⟨trivial, hyV⟩
    have hEq : (γ : Measure (P.X × Q.X)) (Set.univ ×ˢ V) = ν V :=
      hγ_snd_apply V hVopen.measurableSet
    rw [hEq] at hpos
    exact lt_of_lt_of_le hpos (measure_mono hVU)
  -- The projection of the support is a dense subset of the support of `P.μ`.
  let D : Set P.X := Prod.fst '' S
  have hD_subset : D ⊆ μ.support := by
    rintro x ⟨p, hpS, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, ⟨hxV, hVopen⟩, hVU⟩ := (nhds_basis_opens p.1).mem_iff.mp hU
    have hpos : 0 < (γ : Measure (P.X × Q.X)) (V ×ˢ Set.univ) :=
      hpos_of_mem p hpS (V ×ˢ Set.univ) (hVopen.prod isOpen_univ) ⟨hxV, trivial⟩
    have hEq : (γ : Measure (P.X × Q.X)) (V ×ˢ Set.univ) = μ V :=
      hγ_fst_apply V hVopen.measurableSet
    rw [hEq] at hpos
    exact lt_of_lt_of_le hpos (measure_mono hVU)
  have hpos_inter_support : ∀ A : Set (P.X × Q.X), 0 < (γ : Measure (P.X × Q.X)) A →
      (A ∩ S).Nonempty := by
    intro A hA
    by_contra hne
    have hA_sub : A ⊆ Sᶜ := by
      intro p hpA
      by_cases hpS : p ∈ S
      · exact False.elim (hne ⟨p, ⟨hpA, hpS⟩⟩)
      · exact hpS
    have hzero : (γ : Measure (P.X × Q.X)) A = 0 := measure_mono_null hA_sub hS_ae
    exact not_lt_of_ge hzero.le hA
  let Ds : Set μ.support := {x | (x : P.X) ∈ D}
  have hDs_dense : Dense Ds := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hball : ball (x : P.X) ε ∈ 𝓝 (x : P.X) := ball_mem_nhds _ hε
    have hpos : 0 < μ (ball (x : P.X) ε) :=
      (Measure.mem_support_iff_forall (μ := μ) (x := (x : P.X))).mp x.property _ hball
    have hEq : (γ : Measure (P.X × Q.X)) (ball (x : P.X) ε ×ˢ Set.univ) =
        μ (ball (x : P.X) ε) := hγ_fst_apply _ isOpen_ball.measurableSet
    rw [← hEq] at hpos
    obtain ⟨p, hpA, hpS⟩ := hpos_inter_support (ball (x : P.X) ε ×ˢ Set.univ) hpos
    have hpD : p.1 ∈ D := ⟨p, hpS, rfl⟩
    refine ⟨⟨p.1, hD_subset hpD⟩, hpD, ?_⟩
    simpa [Subtype.dist_eq, dist_comm] using hpA.1
  -- Choose a point of `Q` over every point of `D`.
  have hmemD : ∀ x : Ds, ∃ y : Q.X, ((x : P.X), y) ∈ S := by
    intro x
    have hxmemD : (x : P.X) ∈ D := x.property
    have hxmem : (x : P.X) ∈ Prod.fst '' S := by simpa [D] using hxmemD
    rw [Set.mem_image] at hxmem
    rcases hxmem with ⟨⟨p1, p2⟩, hpS, hp1⟩
    refine ⟨p2, ?_⟩
    simpa [← hp1] using hpS
  let f : Ds → Q.X := fun x => Classical.choose (hmemD x)
  have hf_mem : ∀ x : Ds, ((x : P.X), f x) ∈ S := fun x => Classical.choose_spec (hmemD x)
  have hf_iso : ∀ x y : Ds, dist (f x) (f y) = dist x y := by
    intro x y
    have h := hzero_all ((x : P.X), f x) (hf_mem x) ((y : P.X), f y) (hf_mem y)
    change dist (f x) (f y) = dist (x : P.X) (y : P.X)
    exact h.symm
  -- Extend `f` to the whole support of `P`.
  obtain ⟨F, hF_eq, hF_iso⟩ := exists_isometry_extension_of_dense hDs_dense f hf_iso
  have hF_cont : Continuous F := (isometry_iff_dist_eq.mpr hF_iso).continuous
  let q0 : Q.X := Classical.choice (ProbabilityMeasure.nonempty Q.μ)
  let Fsub : P.X → Q.X := fun p => if hp : p ∈ μ.support then F ⟨p, hp⟩ else q0
  have hFsub_meas : Measurable Fsub := by
    have h := Measurable.dite (s := μ.support) (f := F)
      (g := fun _ => q0) hF_cont.measurable measurable_const
      (Measure.isClosed_support (μ := μ)).measurableSet
    simpa [Fsub] using h
  have hF_mem_supp : ∀ x : μ.support, F x ∈ ν.support := by
    intro x
    have hx_closure : x ∈ closure Ds := hDs_dense x
    have hF_closure : F x ∈ closure (Set.range f) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hpre : F ⁻¹' ball (F x) ε ∈ 𝓝 x :=
        hF_cont.continuousAt (ball_mem_nhds (F x) hε)
      have hnhds := (mem_closure_iff_nhds.mp hx_closure) (F ⁻¹' ball (F x) ε) hpre
      obtain ⟨d, hdball, hdD⟩ := hnhds
      exact ⟨f ⟨d, hdD⟩, ⟨⟨d, hdD⟩, rfl⟩,
        by simpa [hF_eq ⟨d, hdD⟩, dist_comm] using hdball⟩
    have hfD_sub : Set.range f ⊆ ν.support := by
      rintro y ⟨d, rfl⟩
      exact hS_snd (f d) ⟨(d : P.X), hf_mem d⟩
    exact closure_minimal hfD_sub (Measure.isClosed_support (μ := ν)) hF_closure
  have hFsub_supp : ∀ p ∈ μ.support, Fsub p ∈ ν.support := by
    intro p hp
    simpa [Fsub, hp] using hF_mem_supp ⟨p, hp⟩
  have hFsub_iso : ∀ p ∈ μ.support, ∀ q ∈ μ.support, dist (Fsub p) (Fsub q) = dist p q := by
    intro p hp q hq
    simpa [Fsub, hp, hq, Subtype.dist_eq] using hF_iso ⟨p, hp⟩ ⟨q, hq⟩
  -- The support is contained in the graph of `Fsub`.
  let graph : Set (P.X × Q.X) := {p | p.2 = Fsub p.1}
  have hS_graph : S ⊆ graph := by
    rintro ⟨x, y⟩ hpS
    have hxD : x ∈ D := ⟨(x, y), hpS, rfl⟩
    have hxsupp : x ∈ μ.support := hD_subset hxD
    have hxDs : (⟨x, hxsupp⟩ : μ.support) ∈ Ds := hxD
    have h1 : (x, f ⟨⟨x, hxsupp⟩, hxDs⟩) ∈ S := hf_mem ⟨⟨x, hxsupp⟩, hxDs⟩
    have huniq := hunique x y (f ⟨⟨x, hxsupp⟩, hxDs⟩) hpS h1
    have hFeq : F ⟨x, hxsupp⟩ = f ⟨⟨x, hxsupp⟩, hxDs⟩ := hF_eq ⟨⟨x, hxsupp⟩, hxDs⟩
    simp [graph, Fsub, hxsupp, huniq, hFeq]
  have hgraph_null : (γ : Measure (P.X × Q.X)) graphᶜ = 0 := by
    apply measure_mono_null _ hS_ae
    intro p hp
    exact fun hpS => hp (by simpa [graph] using hS_graph hpS)
  have hγ_eq_inter_graph : ∀ A : Set (P.X × Q.X),
      (γ : Measure (P.X × Q.X)) A = (γ : Measure (P.X × Q.X)) (A ∩ graph) := by
    intro A
    apply le_antisymm
    · calc
        (γ : Measure (P.X × Q.X)) A ≤
            (γ : Measure (P.X × Q.X)) ((A ∩ graph) ∪ graphᶜ) := by
          apply measure_mono
          intro p hp
          by_cases hpg : p ∈ graph
          · exact Or.inl ⟨hp, hpg⟩
          · exact Or.inr hpg
        _ ≤ (γ : Measure (P.X × Q.X)) (A ∩ graph) +
            (γ : Measure (P.X × Q.X)) graphᶜ := measure_union_le _ _
        _ = (γ : Measure (P.X × Q.X)) (A ∩ graph) := by rw [hgraph_null, add_zero]
    · exact measure_mono (inter_subset_left)
  have hγ_graph_preimage : ∀ C : Set P.X, MeasurableSet C →
      (γ : Measure (P.X × Q.X)) ((fun x => (x, Fsub x)) '' C) = μ C := by
    intro C hC
    have hset : (fun x => (x, Fsub x)) '' C = Prod.fst ⁻¹' C ∩ graph := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hpC, hpg⟩
        refine ⟨p.1, hpC, ?_⟩
        cases p with
        | mk p1 p2 =>
          simp only [graph, mem_ofPred_eq] at hpg
          simp [hpg]
    rw [hset, ← hγ_eq_inter_graph (Prod.fst ⁻¹' C)]
    have hpre : Prod.fst ⁻¹' C = C ×ˢ (Set.univ : Set Q.X) := by
      ext p
      exact ⟨fun hp => ⟨hp, trivial⟩, fun hp => hp.1⟩
    rw [hpre]
    exact hγ_fst_apply C hC
  -- The second marginal is the push-forward under `Fsub`.
  have hν_eq : ν = μ.map Fsub := by
    apply Measure.ext
    intro B hB
    have hνB : ν B = (γ : Measure (P.X × Q.X)) (Set.univ ×ˢ B) := (hγ_snd_apply B hB).symm
    have hset : (Set.univ ×ˢ B) ∩ graph = (fun x => (x, Fsub x)) '' (Fsub ⁻¹' B) := by
      ext p
      constructor
      · rintro ⟨⟨-, hpB⟩, hpg⟩
        refine ⟨p.1, ?_, ?_⟩
        · change Fsub p.1 ∈ B
          rw [← hpg]
          exact hpB
        · cases p with
          | mk p1 p2 =>
            simp only [graph, mem_ofPred_eq] at hpg
            simp [hpg]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨trivial, hx⟩, rfl⟩
    calc
      ν B = (γ : Measure (P.X × Q.X)) (Set.univ ×ˢ B) := hνB
      _ = (γ : Measure (P.X × Q.X)) ((Set.univ ×ˢ B) ∩ graph) := hγ_eq_inter_graph _
      _ = (γ : Measure (P.X × Q.X)) ((fun x => (x, Fsub x)) '' (Fsub ⁻¹' B)) := by rw [hset]
      _ = μ (Fsub ⁻¹' B) := hγ_graph_preimage (Fsub ⁻¹' B) (hFsub_meas hB)
      _ = (μ.map Fsub) B := by rw [Measure.map_apply hFsub_meas hB]
  -- Surjectivity onto the support of `Q`.
  have hμ_supp : μ μ.support = 1 := by
    have hzero := Measure.measure_compl_support_of_innerRegular (μ := μ)
    have hsum := measure_add_measure_compl (μ := μ) (s := μ.support)
      (Measure.isClosed_support (μ := μ)).measurableSet
    rw [hzero, add_zero, measure_univ] at hsum
    exact hsum
  have hF_image_eq : Fsub '' μ.support = F '' Set.univ := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, trivial, by simp [Fsub, hp]⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨x, x.property, by simp [Fsub, x.property]⟩
  have hF_image_complete : IsComplete (Fsub '' μ.support) := by
    have hclosed_supp : IsClosed (μ.support : Set P.X) := Measure.isClosed_support (μ := μ)
    have hcomplete_supp : CompleteSpace μ.support := hclosed_supp.completeSpace_coe
    rw [hF_image_eq]
    have hiso : Isometry F := isometry_iff_dist_eq.mpr hF_iso
    exact (isComplete_image_iff hiso.isUniformEmbedding.isUniformInducing).mpr
      (@isComplete_univ μ.support _ hcomplete_supp)
  have hF_image_closed : IsClosed (Fsub '' μ.support) := hF_image_complete.isClosed
  have hF_image_meas : MeasurableSet (Fsub '' μ.support) := hF_image_closed.measurableSet
  have hF_image_measure : ν (Fsub '' μ.support) = 1 := by
    rw [hν_eq, Measure.map_apply hFsub_meas hF_image_meas]
    have hsub : μ.support ⊆ Fsub ⁻¹' (Fsub '' μ.support) := by
      intro p hp
      exact ⟨p, hp, rfl⟩
    have hle : μ μ.support ≤ μ (Fsub ⁻¹' (Fsub '' μ.support)) := measure_mono hsub
    rw [hμ_supp] at hle
    exact le_antisymm (le_trans (measure_mono (subset_univ _)) (by simp)) hle
  have hF_image_compl : ν ((Fsub '' μ.support)ᶜ) = 0 := by
    rw [measure_compl hF_image_meas (measure_ne_top _ _), hF_image_measure, measure_univ, tsub_self]
  have hsurj : ∀ y ∈ ν.support, ∃ x ∈ μ.support, Fsub x = y := by
    intro y hy
    by_contra hnot
    have hycompl : y ∈ (Fsub '' μ.support)ᶜ := by
      intro hyim
      exact hnot hyim
    have hnhds : (Fsub '' μ.support)ᶜ ∈ 𝓝 y := hF_image_closed.isOpen_compl.mem_nhds hycompl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hzero : ν (ball y ε) = 0 := measure_mono_null hball hF_image_compl
    have hpos : 0 < ν (ball y ε) :=
      (Measure.mem_support_iff_forall (μ := ν) (x := y)).mp hy _ (ball_mem_nhds y hε)
    exact not_lt_of_ge hzero.le hpos
  refine ⟨Fsub, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hFsub_supp x hx
  · intro x hx y hy
    exact hFsub_iso x hx y hy
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    exact ⟨x, hx, rfl⟩
  · exact hν_eq



private lemma tight_range_graph {P Q : MetricProbabilitySpace.{u}}
    (y : ℕ → P.X → Q.X) (hy_meas : ∀ k, Measurable (y k))
    (hweak : Tendsto (fun k => P.μ.map (y k)) atTop (𝓝 Q.μ)) :
    IsTightMeasureSet (Set.range (fun k : ℕ =>
      ((P.μ.map (fun x => (x, y k x)) : ProbabilityMeasure (P.X × Q.X)) :
        Measure (P.X × Q.X)))) := by
  classical
  have htight_second : IsTightMeasureSet
      (Set.range (fun k : ℕ => ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X))) := by
    have hcomp : IsCompact (insert (Q.μ : ProbabilityMeasure Q.X)
        (Set.range (fun k : ℕ => P.μ.map (y k)))) := hweak.isCompact_insert_range
    have hclosed : IsClosed (insert (Q.μ : ProbabilityMeasure Q.X)
        (Set.range (fun k : ℕ => P.μ.map (y k)))) := hcomp.isClosed
    have hclosure_subset : closure (Set.range (fun k : ℕ => P.μ.map (y k))) ⊆
        insert (Q.μ : ProbabilityMeasure Q.X) (Set.range (fun k : ℕ => P.μ.map (y k))) :=
      closure_minimal (fun x hx => Or.inr hx) hclosed
    have hcomp_closure : IsCompact (closure (Set.range (fun k : ℕ => P.μ.map (y k)))) :=
      hcomp.of_isClosed_subset isClosed_closure hclosure_subset
    let S : Set (ProbabilityMeasure Q.X) := Set.range (fun k : ℕ => P.μ.map (y k))
    have hS : IsTightMeasureSet {x : Measure Q.X |
        ∃ μ : ProbabilityMeasure Q.X, μ ∈ S ∧ (μ : Measure Q.X) = x} :=
      isTightMeasureSet_of_isCompact_closure (S := S) hcomp_closure
    have hset : {x : Measure Q.X |
        ∃ μ : ProbabilityMeasure Q.X, μ ∈ S ∧ (μ : Measure Q.X) = x} =
        Set.range (fun k : ℕ => ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X)) := by
      ext m
      constructor
      · rintro ⟨μ, ⟨k, hk⟩, rfl⟩
        exact ⟨k, congrArg (fun ν : ProbabilityMeasure Q.X => (ν : Measure Q.X)) hk⟩
      · rintro ⟨k, rfl⟩
        exact ⟨P.μ.map (y k), ⟨k, rfl⟩, rfl⟩
    rwa [hset] at hS
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  have htight_mu : IsTightMeasureSet ({(P.μ : Measure P.X)} : Set (Measure P.X)) :=
    isTightMeasureSet_singleton
  obtain ⟨K, hKcomp, hKmass⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight_mu) (δ / 2) hhalf
  obtain ⟨L, hLcomp, hLmass⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight_second) (δ / 2) hhalf
  refine ⟨K ×ˢ L, hKcomp.prod hLcomp, ?_⟩
  intro m hm
  rcases hm with ⟨k, rfl⟩
  have hKle : (P.μ : Measure P.X) Kᶜ ≤ δ / 2 := hKmass (P.μ : Measure P.X) (by simp)
  have hLle : ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X) Lᶜ ≤ δ / 2 :=
    hLmass _ ⟨k, rfl⟩
  have hcomp : ((P.μ.map (fun x => (x, y k x)) : ProbabilityMeasure (P.X × Q.X)) :
      Measure (P.X × Q.X)) (K ×ˢ L)ᶜ ≤ (P.μ : Measure P.X) Kᶜ +
        ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X) Lᶜ := by
    change (Measure.map (fun x => (id x, y k x)) (P.μ : Measure P.X)) (K ×ˢ L)ᶜ ≤ _
    rw [Measure.map_apply (measurable_id.prodMk (hy_meas k))
      (MeasurableSet.compl (hKcomp.measurableSet.prod hLcomp.measurableSet))]
    calc
      (P.μ : Measure P.X) ((fun x => (x, y k x)) ⁻¹' (K ×ˢ L)ᶜ) ≤
          (P.μ : Measure P.X) (Kᶜ ∪ (y k) ⁻¹' Lᶜ) := by
        apply measure_mono
        intro x hx
        by_cases hxK : x ∈ K
        · right
          exact fun hyL => hx ⟨hxK, hyL⟩
        · exact Or.inl hxK
      _ ≤ (P.μ : Measure P.X) Kᶜ + (P.μ : Measure P.X) ((y k) ⁻¹' Lᶜ) :=
        measure_union_le _ _
      _ = (P.μ : Measure P.X) Kᶜ +
          ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X) Lᶜ := by
        rw [show ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X) =
          (Measure.map (y k) (P.μ : Measure P.X)) from rfl]
        rw [Measure.map_apply (hy_meas k) hLcomp.measurableSet.compl]
  calc
    ((P.μ.map (fun x => (x, y k x)) : ProbabilityMeasure (P.X × Q.X)) :
        Measure (P.X × Q.X)) (K ×ˢ L)ᶜ ≤ (P.μ : Measure P.X) Kᶜ +
          ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X) Lᶜ := hcomp
    _ ≤ δ / 2 + δ / 2 := add_le_add hKle hLle
    _ = δ := ENNReal.add_halves δ



private theorem exists_graph_limit {P Q : MetricProbabilitySpace.{u}}
    (ε : ℕ → ℝ) (E : ℕ → CommonEmbedding P Q) (y : ℕ → P.X → Q.X)
    (hεpos : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hy_meas : ∀ k, Measurable (y k))
    (hy_bad : ∀ k, (P.μ : Measure P.X)
      {x | 3 * ε k ≤ dist ((E k).i x) ((E k).j (y k x))} ≤ ENNReal.ofReal (2 * ε k))
    (hweak : Tendsto (fun k => P.μ.map (y k)) atTop (𝓝 Q.μ)) :
    ∃ γlim : ProbabilityMeasure (P.X × Q.X),
      γlim.map Prod.fst = P.μ ∧ γlim.map Prod.snd = Q.μ ∧
      (∀ η > 0, ((γlim.prod γlim : ProbabilityMeasure
        ((P.X × Q.X) × (P.X × Q.X))) : Measure ((P.X × Q.X) × (P.X × Q.X)))
        {p : (P.X × Q.X) × (P.X × Q.X) | η <
          |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} = 0) := by
  classical
  let γ : ℕ → ProbabilityMeasure (P.X × Q.X) :=
    fun k => P.μ.map (fun x => (x, y k x))
  have hγ_tight : IsTightMeasureSet (Set.range (fun k : ℕ =>
      ((γ k : ProbabilityMeasure (P.X × Q.X)) : Measure (P.X × Q.X)))) := by
    simpa [γ] using tight_range_graph y hy_meas hweak
  have hγ_tight' : IsTightMeasureSet {m : Measure (P.X × Q.X) |
      ∃ μ : ProbabilityMeasure (P.X × Q.X), μ ∈ Set.range γ ∧ (μ : Measure (P.X × Q.X)) = m} := by
    have hset : {m : Measure (P.X × Q.X) |
        ∃ μ : ProbabilityMeasure (P.X × Q.X), μ ∈ Set.range γ ∧ (μ : Measure (P.X × Q.X)) = m} =
        Set.range (fun k : ℕ => ((γ k : ProbabilityMeasure (P.X × Q.X)) :
          Measure (P.X × Q.X))) := by
      ext m
      constructor
      · rintro ⟨μ, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨γ k, ⟨k, rfl⟩, rfl⟩
    rw [hset]
    exact hγ_tight
  have hcompact : IsCompact (closure (Set.range γ)) :=
    isCompact_closure_of_isTightMeasureSet (S := Set.range γ) hγ_tight'
  obtain ⟨γlim, hγlim_mem, φ, hφ, hγlim⟩ :=
    hcompact.tendsto_subseq (x := γ) (fun k => subset_closure ⟨k, rfl⟩)
  have hγ_fst : ∀ k, (γ k).map Prod.fst = P.μ := by
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change (Measure.map Prod.fst (Measure.map (fun x => (id x, y k x)) (P.μ : Measure P.X))) =
      (P.μ : Measure P.X)
    rw [Measure.map_map measurable_fst]
    · change (P.μ : Measure P.X).map (fun x => x) = (P.μ : Measure P.X)
      simp
    · exact measurable_id.prodMk (hy_meas k)
  have hγ_snd : ∀ k, (γ k).map Prod.snd = P.μ.map (y k) := by
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change (Measure.map Prod.snd (Measure.map (fun x => (id x, y k x)) (P.μ : Measure P.X))) =
      ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X)
    rw [Measure.map_map measurable_snd]
    · change (P.μ : Measure P.X).map (fun x => y k x) =
        ((P.μ.map (y k) : ProbabilityMeasure Q.X) : Measure Q.X)
      rfl
    · exact measurable_id.prodMk (hy_meas k)
  have hlim_fst : γlim.map Prod.fst = P.μ := by
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hγlim
      continuous_fst
    have hconst : Tendsto (fun _ : ℕ => P.μ) atTop (𝓝 (γlim.map Prod.fst)) := by
      refine hmap.congr' ?_
      filter_upwards with k
      exact hγ_fst (φ k)
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  have hlim_snd : γlim.map Prod.snd = Q.μ := by
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hγlim
      continuous_snd
    have hweakφ : Tendsto (fun k => P.μ.map (y (φ k))) atTop (𝓝 Q.μ) :=
      hweak.comp hφ.tendsto_atTop
    have hconst : Tendsto (fun k => P.μ.map (y (φ k))) atTop (𝓝 (γlim.map Prod.snd)) := by
      refine hmap.congr' ?_
      filter_upwards with k
      exact hγ_snd (φ k)
    exact tendsto_nhds_unique hconst hweakφ
  have hγlim_prod : Tendsto (fun k => (γ (φ k)).prod (γ (φ k))) atTop
      (𝓝 (γlim.prod γlim)) := by
    have hpair : Tendsto (fun k => (γ (φ k), γ (φ k))) atTop (𝓝 (γlim, γlim)) :=
      hγlim.prodMk_nhds hγlim
    exact (ProbabilityMeasure.continuous_prod.tendsto (γlim, γlim)).comp hpair
  have hdistortion (k : ℕ) {x1 x2 : P.X}
      (h1 : x1 ∉ {x : P.X | 3 * ε (φ k) ≤ dist ((E (φ k)).i x) ((E (φ k)).j (y (φ k) x))})
      (h2 : x2 ∉ {x : P.X | 3 * ε (φ k) ≤ dist ((E (φ k)).i x) ((E (φ k)).j (y (φ k) x))}) :
      |dist x1 x2 - dist (y (φ k) x1) (y (φ k) x2)| ≤ 6 * ε (φ k) := by
    have hlt1 : dist ((E (φ k)).i x1) ((E (φ k)).j (y (φ k) x1)) < 3 * ε (φ k) :=
      lt_of_not_ge h1
    have hlt2 : dist ((E (φ k)).i x2) ((E (φ k)).j (y (φ k) x2)) < 3 * ε (φ k) :=
      lt_of_not_ge h2
    have h := dist_dist_dist_le ((E (φ k)).i x1) ((E (φ k)).i x2)
      ((E (φ k)).j (y (φ k) x1)) ((E (φ k)).j (y (φ k) x2))
    rw [Real.dist_eq] at h
    rw [show dist ((E (φ k)).i x1) ((E (φ k)).i x2) = dist x1 x2 by
      rw [(E (φ k)).isom_i.dist_eq],
      show dist ((E (φ k)).j (y (φ k) x1)) ((E (φ k)).j (y (φ k) x2)) =
        dist (y (φ k) x1) (y (φ k) x2) by rw [(E (φ k)).isom_j.dist_eq]] at h
    have hcalc : |dist x1 x2 - dist (y (φ k) x1) (y (φ k) x2)| < 6 * ε (φ k) := by
      calc
        |dist x1 x2 - dist (y (φ k) x1) (y (φ k) x2)| ≤
            dist ((E (φ k)).i x1) ((E (φ k)).j (y (φ k) x1)) +
            dist ((E (φ k)).i x2) ((E (φ k)).j (y (φ k) x2)) := h
        _ < 3 * ε (φ k) + 3 * ε (φ k) := add_lt_add hlt1 hlt2
        _ = 6 * ε (φ k) := by ring
    exact hcalc.le
  have hγ_apply_fst (k : ℕ) (B : Set P.X) (hB : MeasurableSet B) :
      (γ k : Measure (P.X × Q.X)) (B ×ˢ (Set.univ : Set Q.X)) = (P.μ : Measure P.X) B := by
    have h := congrArg (fun m : Measure P.X => m B)
      (congrArg (fun m : ProbabilityMeasure P.X => (m : Measure P.X)) (hγ_fst k))
    have h' : (Measure.map Prod.fst (γ k : Measure (P.X × Q.X))) B =
        (P.μ : Measure P.X) B := by
      simpa only [ProbabilityMeasure.toMeasure_map] using h
    rw [Measure.map_apply measurable_fst hB] at h'
    have hpre : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set Q.X) := by
      ext p
      exact ⟨fun hp => ⟨hp, trivial⟩, fun hp => hp.1⟩
    rw [hpre] at h'
    exact h'
  have hzero : ∀ η > 0, ((γlim.prod γlim : ProbabilityMeasure
      ((P.X × Q.X) × (P.X × Q.X))) : Measure ((P.X × Q.X) × (P.X × Q.X)))
      {p : (P.X × Q.X) × (P.X × Q.X) | η <
        |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} = 0 := by
    intro η hη
    let mfun : ℕ → Measure ((P.X × Q.X) × (P.X × Q.X)) :=
      fun k => ((γ (φ k)).prod (γ (φ k)) : Measure ((P.X × Q.X) × (P.X × Q.X)))
    have hopen : IsOpen {p : (P.X × Q.X) × (P.X × Q.X) | η <
        |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} := by
      apply isOpen_lt continuous_const
      fun_prop
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hγlim_prod hopen
    apply le_antisymm _ zero_le
    refine hle.trans ?_
    have hev : ∀ᶠ k : ℕ in atTop,
        ((γ (φ k)).prod (γ (φ k)) :
          ProbabilityMeasure ((P.X × Q.X) × (P.X × Q.X))) {p |
            η < |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ≤ ENNReal.ofReal (4 * ε (φ k)) := by
      have hsmall : ∀ᶠ k : ℕ in atTop, 6 * ε (φ k) < η := by
        have h6 : Tendsto (fun k => 6 * ε (φ k)) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, mul_zero] using
            (hε0.comp hφ.tendsto_atTop).const_mul 6
        exact h6.eventually (eventually_lt_nhds hη)
      filter_upwards [hsmall] with k hk
      let B : Set P.X := {x : P.X | 3 * ε (φ k) ≤ dist ((E (φ k)).i x)
        ((E (φ k)).j (y (φ k) x))}
      have hBmeas : MeasurableSet B := by
        exact measurableSet_le measurable_const
          ((E (φ k)).isom_i.continuous.measurable.dist
            ((E (φ k)).isom_j.continuous.measurable.comp (hy_meas (φ k))))
      let graph1 : Set (P.X × Q.X) := {q | q.2 = y (φ k) q.1}
      have hg_meas : Measurable (fun x : P.X => (x, y (φ k) x)) :=
        measurable_id.prodMk (hy_meas (φ k))
      have hg_inj : Function.Injective (fun x : P.X => (x, y (φ k) x)) :=
        fun a b h => congrArg Prod.fst h
      have hrange_meas : MeasurableSet (Set.range (fun x : P.X => (x, y (φ k) x))) := by
        simpa only [Set.image_univ] using
          (MeasurableSet.univ.image_of_measurable_injOn hg_meas hg_inj.injOn)
      have hγ_graph : (γ (φ k) : Measure (P.X × Q.X)) graph1ᶜ = 0 := by
        have hrange : graph1 = Set.range (fun x : P.X => (x, y (φ k) x)) := by
          ext q
          constructor
          · intro hq
            refine ⟨q.1, ?_⟩
            ext <;> simp only [graph1, mem_ofPred_eq] at hq ⊢
            exact hq.symm
          · rintro ⟨x, rfl⟩
            simp [graph1]
        have h1 : (γ (φ k) : Measure (P.X × Q.X))
            (Set.range (fun x : P.X => (x, y (φ k) x))) = 1 := by
          change (Measure.map (fun x : P.X => (x, y (φ k) x)) (P.μ : Measure P.X))
            (Set.range (fun x : P.X => (x, y (φ k) x))) = 1
          rw [Measure.map_apply hg_meas hrange_meas, Set.preimage_range, measure_univ]
        rw [hrange, measure_compl hrange_meas (measure_ne_top _ _), h1, measure_univ, tsub_self]
      let graphPair : Set ((P.X × Q.X) × (P.X × Q.X)) := graph1 ×ˢ graph1
      have hgraph_null : mfun k graphPairᶜ = 0 := by
        have hsub : graphPairᶜ ⊆ (graph1ᶜ ×ˢ (Set.univ : Set (P.X × Q.X))) ∪
            ((Set.univ : Set (P.X × Q.X)) ×ˢ graph1ᶜ) := by
          rintro ⟨a, b⟩ h
          simp only [graphPair, mem_compl_iff, mem_prod, not_and_or] at h
          rcases h with h | h
          · exact Or.inl ⟨h, trivial⟩
          · exact Or.inr ⟨trivial, h⟩
        apply le_antisymm
        · calc
            mfun k
                graphPairᶜ ≤ mfun k
                  ((graph1ᶜ ×ˢ (Set.univ : Set (P.X × Q.X))) ∪
                  ((Set.univ : Set (P.X × Q.X)) ×ˢ graph1ᶜ)) := measure_mono hsub
            _ ≤ mfun k
                  (graph1ᶜ ×ˢ (Set.univ : Set (P.X × Q.X))) +
                mfun k
                  ((Set.univ : Set (P.X × Q.X)) ×ˢ graph1ᶜ) := measure_union_le _ _
            _ = 0 := by
              dsimp only [mfun]
              rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod, hγ_graph,
                measure_univ, mul_one, Measure.prod_prod, hγ_graph, mul_zero, add_zero]
        · exact zero_le
      let bad1 : Set ((P.X × Q.X) × (P.X × Q.X)) :=
        (B ×ˢ (Set.univ : Set Q.X)) ×ˢ (Set.univ : Set (P.X × Q.X))
      let bad2 : Set ((P.X × Q.X) × (P.X × Q.X)) :=
        (Set.univ : Set (P.X × Q.X)) ×ˢ (B ×ˢ (Set.univ : Set Q.X))
      have hsub : ({p : (P.X × Q.X) × (P.X × Q.X) | η <
          |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ∩ graphPair) ⊆ bad1 ∪ bad2 := by
        rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ ⟨hG, hg⟩
        simp only [graphPair, mem_prod] at hg
        have hy1 : y1 = y (φ k) x1 := hg.1
        have hy2 : y2 = y (φ k) x2 := hg.2
        by_contra hnot
        simp only [bad1, bad2, mem_union, mem_prod, mem_univ, and_true, not_or] at hnot
        have h1 : x1 ∉ B := hnot.1
        have h2 : x2 ∉ B := by simpa using hnot.2
        have hle := hdistortion k h1 h2
        simp only [mem_ofPred_eq] at hG
        rw [hy1, hy2] at hG
        linarith
      have hG_eq : mfun k
          {p : (P.X × Q.X) × (P.X × Q.X) | η <
            |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} =
          mfun k
            ({p : (P.X × Q.X) × (P.X × Q.X) | η <
              |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ∩ graphPair) := by
        apply le_antisymm
        · calc
            mfun k
                {p : (P.X × Q.X) × (P.X × Q.X) | η <
                  |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ≤
                mfun k
                  (({p : (P.X × Q.X) × (P.X × Q.X) | η <
                    |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ∩ graphPair) ∪
                    graphPairᶜ) := by
              apply measure_mono
              intro p hp
              by_cases hpg : p ∈ graphPair
              · exact Or.inl ⟨hp, hpg⟩
              · exact Or.inr hpg
            _ ≤ _ + _ := measure_union_le _ _
            _ = mfun k
                  ({p : (P.X × Q.X) × (P.X × Q.X) | η <
                    |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ∩ graphPair) := by
              rw [hgraph_null, add_zero]
        · exact measure_mono (inter_subset_left)
      have h1 : mfun k bad1 ≤ ENNReal.ofReal (2 * ε (φ k)) := by
        rw [show bad1 = (B ×ˢ (Set.univ : Set Q.X)) ×ˢ
          (Set.univ : Set (P.X × Q.X)) from rfl]
        dsimp only [mfun]
        rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
        have hB : (γ (φ k) : Measure (P.X × Q.X)) (B ×ˢ (Set.univ : Set Q.X)) =
            (P.μ : Measure P.X) B := hγ_apply_fst (φ k) B hBmeas
        rw [hB, measure_univ, mul_one]
        exact hy_bad (φ k)
      have h2 : mfun k bad2 ≤ ENNReal.ofReal (2 * ε (φ k)) := by
        rw [show bad2 = (Set.univ : Set (P.X × Q.X)) ×ˢ
          (B ×ˢ (Set.univ : Set Q.X)) from rfl]
        dsimp only [mfun]
        rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
        have hB : (γ (φ k) : Measure (P.X × Q.X)) (B ×ˢ (Set.univ : Set Q.X)) =
            (P.μ : Measure P.X) B := hγ_apply_fst (φ k) B hBmeas
        rw [hB, measure_univ, one_mul]
        exact hy_bad (φ k)
      have hstep : mfun k {p |
            η < |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ≤
          mfun k (bad1 ∪ bad2) := by
        rw [show mfun k {p |
              η < |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} =
            mfun k
              ({p : (P.X × Q.X) × (P.X × Q.X) | η <
                |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ∩ graphPair) from hG_eq]
        exact measure_mono hsub
      have hmain : mfun k {p |
            η < |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} ≤
          ENNReal.ofReal (2 * ε (φ k)) + ENNReal.ofReal (2 * ε (φ k)) :=
        hstep.trans ((measure_union_le _ _).trans (add_le_add h1 h2))
      have hsum : ENNReal.ofReal (2 * ε (φ k)) + ENNReal.ofReal (2 * ε (φ k)) =
          ENNReal.ofReal (4 * ε (φ k)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hεpos (φ k)).le)
          (mul_nonneg (by norm_num) (hεpos (φ k)).le)]
        congr 1
        ring
      simpa only [mfun, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
        hmain.trans_eq hsum
    have hlim : Tendsto (fun k => mfun k {p |
          η < |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|}) atTop (𝓝 0) := by
      have h4 : Tendsto (fun k => 4 * ε (φ k)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (hε0.comp hφ.tendsto_atTop).const_mul 4
      have h6 : Tendsto (fun k => ENNReal.ofReal (4 * ε (φ k))) atTop (𝓝 0) := by
        convert (ENNReal.continuous_ofReal.tendsto 0).comp h4 using 1
        · funext k
          rfl
        · simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6
        (Eventually.of_forall fun k => zero_le) ?_
      filter_upwards [hev] with k hk
      simpa only [mfun, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hk
    rw [hlim.liminf_eq]
  exact ⟨γlim, hlim_fst, hlim_snd, hzero⟩


/-- The missing reconstruction input, isolated as a proposition: every pair of metric
probability spaces at Gromov--Prokhorov distance zero admits a coupling concentrated on
zero-distortion pairs. -/
def ZeroDistortionCouplingExists : Prop :=
  ∀ P Q : MetricProbabilitySpace.{u},
    gromovProkhorovEDist P Q = 0 →
      ∃ γ : ProbabilityMeasure (P.X × Q.X),
        γ.map Prod.fst = P.μ ∧ γ.map Prod.snd = Q.μ ∧
        (∀ η > 0, ((γ.prod γ : ProbabilityMeasure
          ((P.X × Q.X) × (P.X × Q.X))) : Measure ((P.X × Q.X) × (P.X × Q.X)))
          {p : (P.X × Q.X) × (P.X × Q.X) | η <
            |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|} = 0)

/-- Construction of the zero-distortion coupling from vanishing Gromov--Prokhorov distance. -/
theorem zeroDistortionCouplingExists : ZeroDistortionCouplingExists.{u} := by
  classical
  intro P Q hsep
  let μ : Measure P.X := P.μ
  let ν : Measure Q.X := Q.μ
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεpos : ∀ k : ℕ, 0 < ε k := by
    intro k
    dsimp [ε]
    positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hE : ∀ k : ℕ, ∃ E : CommonEmbedding P Q,
      levyProkhorovEDist (μ.map E.i) (ν.map E.j) < ENNReal.ofReal (ε k) := by
    intro k
    have hlt : gromovProkhorovEDist P Q < ENNReal.ofReal (ε k) := by
      rw [hsep]
      exact ENNReal.ofReal_pos.mpr (hεpos k)
    obtain ⟨E, hE⟩ := iInf_lt_iff.mp (by simpa [gromovProkhorovEDist] using hlt)
    exact ⟨E, hE⟩
  choose E hE using hE
  choose y hy using fun k => exists_approx_map (E k) (hεpos k) (hE k)
  have hy_meas : ∀ k : ℕ, Measurable (y k) := fun k => (hy k).1
  have hy_supp : ∀ k : ℕ, ∀ x : P.X, y k x ∈ ν.support := fun k => (hy k).2.1
  have hy_bad : ∀ k : ℕ, μ {x : P.X | 3 * ε k ≤ dist ((E k).i x) ((E k).j (y k x))} ≤
      ENNReal.ofReal (2 * ε k) := fun k => (hy k).2.2
  have hLPbound : ∀ k : ℕ, levyProkhorovEDist (μ.map (y k)) ν ≤
      ENNReal.ofReal (4 * ε k) := by
    intro k
    exact levyProkhorovEDist_map_le_of_approx (E k) (hεpos k) (hE k) (y k) (hy_meas k)
      (hy_bad k)
  have hdist_le : ∀ k : ℕ, dist (LevyProkhorov.ofMeasure (P.μ.map (y k)))
      (LevyProkhorov.ofMeasure Q.μ) ≤ 4 * ε k := by
    intro k
    rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
    calc
      (levyProkhorovEDist (μ.map (y k)) ν).toReal ≤
          (ENNReal.ofReal (4 * ε k)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLPbound k)
      _ = 4 * ε k := ENNReal.toReal_ofReal (by positivity)
  have h4ε : Tendsto (fun k : ℕ => 4 * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε0.const_mul 4
  have hLPtendsto : Tendsto (fun k : ℕ => LevyProkhorov.ofMeasure (P.μ.map (y k)))
      atTop (𝓝 (LevyProkhorov.ofMeasure Q.μ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) hdist_le h4ε
  have hweak : Tendsto (fun k : ℕ => P.μ.map (y k)) atTop (𝓝 Q.μ) := by
    have hcont := LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
      (LevyProkhorov.ofMeasure Q.μ)
    have hcomp := hcont.comp hLPtendsto
    convert hcomp using 1
    funext k
    rfl
  obtain ⟨γlim, hfst, hsnd, hzero⟩ :=
    exists_graph_limit ε E y hεpos hε0 hy_meas hy_bad hweak
  exact ⟨γlim, hfst, hsnd, hzero⟩


/-- Reduction of the separation statement to the existence of a zero-distortion coupling. -/
theorem gromovProkhorovSeparates_of_zeroDistortionCoupling
    (h : ZeroDistortionCouplingExists.{u}) : GromovProkhorovSeparatesStatement.{u} := by
  intro P Q hsep
  obtain ⟨γ, hfst, hsnd, hzero⟩ := h P Q hsep
  exact measurePreservingIsometryOnSupports_of_coupling γ hfst hsnd hzero



/-- The Gromov--Prokhorov distance separates metric probability spaces: distance zero
implies a measure-preserving isometry on supports. -/
theorem gromovProkhorovSeparates : GromovProkhorovSeparatesStatement.{u} := by
  intro P Q hsep
  obtain ⟨γ, hfst, hsnd, hzero⟩ := zeroDistortionCouplingExists P Q hsep
  exact measurePreservingIsometryOnSupports_of_coupling γ hfst hsnd hzero

end DifferentialGeometry
