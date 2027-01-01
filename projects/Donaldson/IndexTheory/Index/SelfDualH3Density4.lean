import IndexTheory.Index.MetricSelfDualH3Bound4
import IndexTheory.Index.HermitianSectionChartReconstruction
import Mathlib.Tactic.Linter

/-!
# Smooth imaginary self-dual sections are dense in the completed H3 target

The pointwise equivariant projection acts on smooth coefficient sections with one bound in
the unchanged original H3 norm, so it is Lipschitz on smooth sections for the original H3
distance. Given an element `z` of the literal target `allChartRange … imaginarySelfDual`,
approximate it by smooth sections in the literal H3 completion. The bound makes the H3
images of their projections a Cauchy sequence, which converges in the complete literal H3
space. In every defining cutoff chart the limit has the pointwise projection of the chart
read of `z`, and that equals the chart read of `z` because `z` lies in the target. The
original reverse chart estimate and injectivity of the original H3-to-L2 inclusion then
identify the limit with `z`. Hence smooth sections with imaginary self-dual values are dense
in that target.

No surjectivity, closed range or inverse of the completed d-plus operator is asserted.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SelfDualH3Density4
open Bundle Set Filter MeasureTheory DifferentialGeometry Topology
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4 MetricSelfDualSmoothProjection4
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3ClosedRange
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Abstract density step. Let `e` have dense range in a complete space and let `P` be
Lipschitz along `e`. If continuous chart reads `R j` separate points, intertwine `P` with a
continuous map `Q`, and `Q` fixes the chart reads of `z`, then `z` is a limit of projected
approximants. -/
theorem mem_closure_range_of_chart_fixed {X S Y ι' : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : S → X) (P : S → S) (hd : DenseRange e) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ s t, dist (e (P s)) (e (P t)) ≤ K * dist (e s) (e t))
    (R : ι' → X → Y) (hR : ∀ j, Continuous (R j)) (Q : Y → Y) (hQ : Continuous Q)
    (hRP : ∀ j s, R j (e (P s)) = Q (R j (e s)))
    (hsep : ∀ w w', (∀ j, R j w = R j w') → w = w')
    (z : X) (hz : ∀ j, Q (R j z) = R j z) : z ∈ closure (Set.range fun s => e (P s)) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd z)
  choose s hs using hu
  have hlim' : Tendsto (fun n => e (s n)) atTop (𝓝 z) := hlim.congr fun n => (hs n).symm
  have hcau : CauchySeq (fun n => e (P (s n))) := by
    have hc := hlim'.cauchySeq
    rw [Metric.cauchySeq_iff'] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / (K + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun n hn => ?_⟩
    calc dist (e (P (s n))) (e (P (s N))) ≤ K * dist (e (s n)) (e (s N)) := hb _ _
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left (hN n hn).le hK
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  obtain ⟨z', hz'⟩ := cauchySeq_tendsto_of_complete hcau
  have heq : z' = z := by
    apply hsep
    intro j
    have h1 : Tendsto (fun n => R j (e (P (s n)))) atTop (𝓝 (R j z')) :=
      ((hR j).tendsto z').comp hz'
    have h3 : Tendsto (fun n => Q (R j (e (s n)))) atTop (𝓝 (Q (R j z))) :=
      (hQ.tendsto _).comp (((hR j).tendsto z).comp hlim')
    rw [hz j] at h3
    exact tendsto_nhds_unique h1 (h3.congr fun n => (hRP j (s n)).symm)
  rw [heq] at hz'
  exact mem_closure_of_tendsto hz' (Eventually.of_forall fun n => ⟨s n, rfl⟩)

/-- Finitely many additive chart reads with a reverse norm estimate separate points. -/
theorem eq_of_norm_le_sum {L Y ι' : Type*} [Fintype ι'] [NormedAddCommGroup L]
    [NormedAddCommGroup Y] (T : ι' → L → Y) (hT : ∀ j x y, T j (x - y) = T j x - T j y)
    (Cf : ι' → ℝ) (hrec : ∀ x, ‖x‖ ≤ ∑ j, Cf j * ‖T j x‖) (x x' : L)
    (h : ∀ j, T j x = T j x') : x = x' := by
  have h0 : ∀ j, T j (x - x') = 0 := fun j => (hT j x x').trans (sub_eq_zero.mpr (h j))
  have hs : ∑ j, Cf j * ‖T j (x - x')‖ = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [h0 j, norm_zero, mul_zero]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hrec (x - x')).trans hs.le))

/-- An `L2` class with almost every value imaginary self-dual is fixed by the pointwise
projection. -/
theorem compLpL_projection_eq_self (f : Lp C6 2 (volume : Measure EuStd))
    (hf : ∀ᵐ x ∂(volume : Measure EuStd), f x ∈ imaginarySelfDual) :
    projection.compLpL 2 (volume : Measure EuStd) f = f := by
  apply Lp.ext
  filter_upwards [projection.coeFn_compLpL (μ := (volume : Measure EuStd)) f, hf] with x h1 h2
  exact h1.trans (projection_eq_of_mem _ h2)

/-- The literal original H3 completion of coefficient sections. -/
abbrev H3C := HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb

/-- The original smooth H3 embedding. -/
abbrev embC := HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb

/-- The smooth projection is Lipschitz for the original H3 distance on smooth sections. -/
theorem exists_dist_projectSection_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ContMDiffSection I C6 ∞ (complexCore C).Fiber,
      dist (embC C g ρ a b ha hb (projectSection C s)) (embC C g ρ a b ha hb (projectSection C t)) ≤
        K * dist (embC C g ρ a b ha hb s) (embC C g ρ a b ha hb t) := by
  have h := MetricSelfDualH3Bound4.exists_smooth_projection_H3_bound C g ρ a b ha hb
  refine ⟨h.choose, h.choose_spec.1, fun s t => ?_⟩
  have hbound := h.choose_spec.2
  have hP : projectSection C (s - t) = projectSection C s - projectSection C t :=
    (projectSectionLinear C).map_sub s t
  have e1 : embC C g ρ a b ha hb (projectSection C (s - t)) =
      embC C g ρ a b ha hb (projectSection C s) - embC C g ρ a b ha hb (projectSection C t) :=
    (congrArg (embC C g ρ a b ha hb) hP).trans
      (map_sub (embC C g ρ a b ha hb) (projectSection C s) (projectSection C t))
  have e2 : embC C g ρ a b ha hb (s - t) = embC C g ρ a b ha hb s - embC C g ρ a b ha hb t :=
    map_sub (embC C g ρ a b ha hb) s t
  have d1 : dist (embC C g ρ a b ha hb (projectSection C s))
      (embC C g ρ a b ha hb (projectSection C t)) =
        ‖embC C g ρ a b ha hb (projectSection C (s - t))‖ :=
    (dist_eq_norm (embC C g ρ a b ha hb (projectSection C s))
      (embC C g ρ a b ha hb (projectSection C t))).trans (congrArg norm e1.symm)
  have d2 : ‖embC C g ρ a b ha hb (s - t)‖ =
      dist (embC C g ρ a b ha hb s) (embC C g ρ a b ha hb t) :=
    (congrArg norm e2).trans (dist_eq_norm (embC C g ρ a b ha hb s) (embC C g ρ a b ha hb t)).symm
  have hb' : ‖embC C g ρ a b ha hb (projectSection C (s - t))‖ ≤
      h.choose * ‖embC C g ρ a b ha hb (s - t)‖ :=
    hbound (s - t)
  exact d1.trans_le (hb'.trans_eq (congrArg (fun r : ℝ => h.choose * r) d2))

/-- The original H3 element read in the `j`-th defining cutoff chart. -/
def chartRead (j : J) : H3C C g ρ a b ha hb →L[ℂ] Lp C6 2 (volume : Measure EuStd) :=
  (chartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)).comp
    (HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)

theorem chartRead_apply (j : J) (z : H3C C g ρ a b ha hb) :
    chartRead C g ρ a b ha hb j z =
      chartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb z) :=
  rfl

/-- On smooth sections the chart read is the actual cutoff chart representative. -/
theorem chartRead_smooth (j : J) (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    chartRead C g ρ a b ha hb j (embC C g ρ a b ha hb s) =
      (chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s).toLp
        (chartCoordinatesLinear I (a j) (b j) (ρ j) s) :=
  chartL2_smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff
    (ha j) (hb j) s

omit [T2Space M] [Fintype J] in
/-- The cutoff chart representative of a projected smooth section is the pointwise
projection of the original representative. -/
theorem toLp_projectSection (j : J) (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    (chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (projectSection C s)).toLp
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (projectSection C s)) =
      projection.compLpL 2 (volume : Measure EuStd)
        ((chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s).toLp
          (chartCoordinatesLinear I (a j) (b j) (ρ j) s)) := by
  apply Lp.ext
  filter_upwards [(chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (projectSection C s)).coeFn_toLp,
    (chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s).coeFn_toLp,
    projection.coeFn_compLpL (μ := (volume : Measure EuStd))
      ((chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s).toLp
        (chartCoordinatesLinear I (a j) (b j) (ρ j) s))] with x h1 h2 h3
  rewrite [h1, h3, h2]
  exact congrFun (projectSection_chart C (a j) (b j) (ρ j) (hb j) s) x

/-- In every defining cutoff chart the smooth projection is the pointwise projection. -/
theorem chartRead_projectSection (j : J) (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    chartRead C g ρ a b ha hb j (embC C g ρ a b ha hb (projectSection C s)) =
      projection.compLpL 2 (volume : Measure EuStd)
        (chartRead C g ρ a b ha hb j (embC C g ρ a b ha hb s)) :=
  (chartRead_smooth C g ρ a b ha hb j (projectSection C s)).trans
    ((toLp_projectSection C ρ a b ha hb j s).trans
      (congrArg (projection.compLpL 2 (volume : Measure EuStd))
        (chartRead_smooth C g ρ a b ha hb j s)).symm)

/-- Elements of the literal target have imaginary self-dual defining chart reads. -/
theorem chartRead_mem (z : H3C C g ρ a b ha hb)
    (hz : z ∈ allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual)
    (j : J) : ∀ᵐ x ∂(volume : Measure EuStd), chartRead C g ρ a b ha hb j z x ∈ imaginarySelfDual := by
  have h : ∀ᵐ x ∂(volume : Measure EuStd), chartL2 (F := C6) (V := (complexCore C).Fiber) I g
      (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb z) x ∈
        imaginarySelfDual :=
    defining_chart_mem_of_mem I g ρ a b ha hb imaginarySelfDual z hz j
  rewrite [chartRead_apply C g ρ a b ha hb j z]
  exact h

/-- The defining chart reads separate points of the original L2 completion, by the original
reverse chart estimate. -/
theorem eq_of_chartL2_eq
    (x x' : L2Space (F := C6) (V := (complexCore C).Fiber) I
      (Integral.Measure.riemannianVolumeMeasure I M g))
    (h : ∀ j, chartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) x =
      chartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) x') :
    x = x' := by
  have hrec := HermitianSectionChartReconstruction.exists_norm_le_sum_chart
    (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
  exact eq_of_norm_le_sum
    (fun j => chartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j))
    (fun j => map_sub (chartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j)
      (ρ j).contMDiff (ha j) (hb j)))
    hrec.choose hrec.choose_spec.2 x x' h

/-- The defining chart reads separate points of the literal H3 completion, by injectivity of
the original H3-to-L2 inclusion. -/
theorem chartRead_ext (w w' : H3C C g ρ a b ha hb)
    (h : ∀ j, chartRead C g ρ a b ha hb j w = chartRead C g ρ a b ha hb j w') : w = w' :=
  HermitianSectionH3.inclusion_injective (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
    (eq_of_chartL2_eq C g ρ a b ha hb _ _ fun j => (chartRead_apply C g ρ a b ha hb j w).symm.trans
      ((h j).trans (chartRead_apply C g ρ a b ha hb j w')))

/-- Smooth sections with imaginary self-dual values are dense in the literal target. -/
theorem mem_closure_smooth_imaginarySelfDual (z : H3C C g ρ a b ha hb)
    (hz : z ∈ allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual) :
    z ∈ closure ((embC C g ρ a b ha hb) '' {s : ContMDiffSection I C6 ∞ (complexCore C).Fiber |
      ∀ x, (s x : C6) ∈ imaginarySelfDual}) := by
  have hK := exists_dist_projectSection_le C g ρ a b ha hb
  have hmem := mem_closure_range_of_chart_fixed
    (fun s : ContMDiffSection I C6 ∞ (complexCore C).Fiber => embC C g ρ a b ha hb s)
    (projectSection C)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb)
    hK.choose hK.choose_spec.1 hK.choose_spec.2
    (fun j => chartRead C g ρ a b ha hb j) (fun j => (chartRead C g ρ a b ha hb j).continuous)
    (projection.compLpL 2 (volume : Measure EuStd))
    (projection.compLpL 2 (volume : Measure EuStd)).continuous
    (chartRead_projectSection C g ρ a b ha hb) (chartRead_ext C g ρ a b ha hb) z
    (fun j => compLpL_projection_eq_self _ (chartRead_mem C g ρ a b ha hb z hz j))
  refine closure_mono ?_ hmem
  rintro _ ⟨s, rfl⟩
  exact ⟨projectSection C s, fun x => projection_mem _, rfl⟩

/-- The literal completed H3 target of imaginary self-dual coefficient sections, with this
module's measure-theoretic instances fixed. -/
def literalTarget : Set (H3C C g ρ a b ha hb) :=
  allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual

/-- Density of smooth imaginary self-dual sections in `literalTarget`. -/
theorem literalTarget_subset_closure :
    literalTarget C g ρ a b ha hb ⊆ closure ((embC C g ρ a b ha hb) ''
      {s : ContMDiffSection I C6 ∞ (complexCore C).Fiber | ∀ x, (s x : C6) ∈ imaginarySelfDual}) :=
  fun z hz => mem_closure_smooth_imaginarySelfDual C g ρ a b ha hb z hz

end IndexTheory.Index.SelfDualH3Density4
#lint- only unusedArguments simpNF checkType synTaut
