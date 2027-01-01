import IndexTheory.Index.SpinorH1ChartDerivatives4
import IndexTheory.Index.SpinorH1Dirac4
import IndexTheory.Index.FirstOrderSmoothCommutator
import IndexTheory.Index.FirstOrderWeakPartials
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.HermitianSectionH2
import Mathlib.Analysis.Normed.Operator.Extend
import IndexTheory.Index.SpinorFirstJetImage4
import IndexTheory.Index.HermitianSectionRellich


/-! Uniform L2 upper bounds for a genuine smooth first-order operator and
all its first derivatives, using the actual ordered second derivatives. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.EuclideanH2Upper
open MeasureTheory FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped ContDiff ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))

private theorem memLp_firstOrder
    {a : Fin d → E → V →L[ℝ] W} {b : E → V →L[ℝ] W}
    (ha : ∀ j, Continuous (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : Continuous b) (hbc : HasCompactSupport b)
    {u : E → V} (h0 : MemLp u 2 volume)
    (h1 : ∀ j, MemLp (fun x => fderiv ℝ u x (dirs j)) 2 volume) :
    MemLp (firstOrder a b dirs u) 2 volume := by
  exact (memLp_finsetSum _ (fun j _ =>
    FirstOrderWeakPartials.memLp_compact_coefficient_apply (ha j) (hac j) (h1 j))).add
      (FirstOrderWeakPartials.memLp_compact_coefficient_apply hb hbc h0)

private theorem norm_firstOrder_le
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    {B : ℝ}
    (ha : ∀ j x, ‖a j x‖ ≤ B) (hb : ∀ x, ‖b x‖ ≤ B)
    (u : E → V) (x : E) :
    ‖firstOrder a b dirs u x‖ ≤ B * (‖u x‖ + ∑ j, ‖fderiv ℝ u x (dirs j)‖) := by
  calc
    _ ≤ ‖∑ j, a j x (fderiv ℝ u x (dirs j))‖ + ‖b x (u x)‖ := norm_add_le _ _
    _ ≤ (∑ j, B * ‖fderiv ℝ u x (dirs j)‖) + B * ‖u x‖ :=
      add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        ((a j x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha j x) (norm_nonneg _))))
        (((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- A single coefficient-dependent constant controls the actual output and
every first derivative. All output L2 assertions are produced internally.
The second-jet indices are outer derivative first, inner derivative second. -/
theorem exists_firstOrder_H2_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → V) (_hu : ContDiff ℝ ∞ u)
      (h0 : MemLp u 2 volume)
      (h1 : ∀ j, MemLp (fun x => fderiv ℝ u x (dirs j)) 2 volume)
      (h2 : ∀ i j, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs j)) x (dirs i)) 2 volume),
      ∃ hp : MemLp (firstOrder a b dirs u) 2 volume,
      ∃ hp1 : ∀ i, MemLp (fun x => fderiv ℝ (firstOrder a b dirs u) x (dirs i)) 2 volume,
        ‖hp.toLp _‖ ≤ C * (‖h0.toLp u‖ + ∑ j, ‖(h1 j).toLp _‖ +
          ∑ i, ∑ j, ‖(h2 i j).toLp _‖) ∧
        ∀ i, ‖(hp1 i).toLp _‖ ≤ C * (‖h0.toLp u‖ + ∑ j, ‖(h1 j).toLp _‖ +
          ∑ i, ∑ j, ‖(h2 i j).toLp _‖) := by
  classical
  let A : Option (Fin d) → E → V →L[ℝ] W := fun j => j.elim b a
  have hA (j) : ContDiff ℝ ∞ (A j) := by
    cases j with
    | none => exact hb
    | some j => exact ha j
  have hAc (j) : HasCompactSupport (A j) := by
    cases j with
    | none => exact hbc
    | some j => exact hac j
  choose K hK hbound using fun (j i : Option (Fin d)) =>
    ZeroOrderH1.exists_matrix_firstJet_bound (A j) (hA j) (hAc j) (i.elim 0 dirs)
  let B := ∑ ji : Option (Fin d) × Option (Fin d), K ji.1 ji.2
  have hB : 0 ≤ B := Finset.sum_nonneg fun ji _ => hK ji.1 ji.2
  have hKB (j i) : K j i ≤ B := Finset.single_le_sum
    (fun ji _ => hK ji.1 ji.2) (Finset.mem_univ (j,i))
  have hab (j x) : ‖a j x‖ ≤ B := (hbound (some j) none x).1.trans (hKB _ _)
  have hbb (x) : ‖b x‖ ≤ B := (hbound none none x).1.trans (hKB _ _)
  have had (i j x) : ‖fderiv ℝ (a j) x (dirs i)‖ ≤ B :=
    (hbound (some j) (some i) x).2.trans (hKB _ _)
  have hbd (i x) : ‖fderiv ℝ b x (dirs i)‖ ≤ B :=
    (hbound none (some i) x).2.trans (hKB _ _)
  refine ⟨2 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro u hu h0 h1 h2
  let u1 := fun j x => fderiv ℝ u x (dirs j)
  let u2 := fun i j x => fderiv ℝ (u1 j) x (dirs i)
  have hswap (i j x) : fderiv ℝ (u1 i) x (dirs j) = u2 i j x :=
    mixed_partial_commute hu.contDiffAt (dirs i) (dirs j)
  have hp := memLp_firstOrder (fun j => (ha j).continuous) hac hb.continuous hbc h0 h1
  have hd (i x) : fderiv ℝ (firstOrder a b dirs u) x (dirs i) =
      firstOrder a b dirs (u1 i) x +
        (∑ j, (fderiv ℝ (a j) x (dirs i)) (u1 j x)) +
          (fderiv ℝ b x (dirs i)) (u x) :=
    derivative_firstOrder a b dirs (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs i)
  have hdu1 (i j) : MemLp (fun x => fderiv ℝ (u1 i) x (dirs j)) 2 volume := by
    simpa only [hswap] using h2 i j
  have hp1 (i) : MemLp (fun x => fderiv ℝ (firstOrder a b dirs u) x (dirs i)) 2 volume := by
    have htop := memLp_firstOrder (fun j => (ha j).continuous) hac hb.continuous hbc
      (h1 i) (hdu1 i)
    have hmid := memLp_finsetSum Finset.univ (fun j _ =>
      FirstOrderWeakPartials.memLp_compact_coefficient_apply
        (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hac j).fderiv_apply ℝ (dirs i)) (h1 j))
    have hlast := FirstOrderWeakPartials.memLp_compact_coefficient_apply
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hbc.fderiv_apply ℝ (dirs i)) h0
    convert (htop.add hmid).add hlast using 1
    ext x
    exact hd i x
  let jets : Fin d ⊕ (Fin d × Fin d) → E → V := Sum.elim u1 (fun ij => u2 ij.1 ij.2)
  have hjets (k) : MemLp (jets k) 2 volume := by
    cases k with
    | inl j => exact h1 j
    | inr ij => exact h2 ij.1 ij.2
  have hsum (x) : (∑ k, ‖jets k x‖) = (∑ j, ‖u1 j x‖) + ∑ i, ∑ j, ‖u2 i j x‖ := by
    simp only [jets, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  have hs1 (x) : 0 ≤ ∑ j, ‖u1 j x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs2 (x) : 0 ≤ ∑ i, ∑ j, ‖u2 i j x‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hval (x) : ‖firstOrder a b dirs u x‖ ≤
      (2 * B) * (‖u x‖ + ∑ k, ‖jets k x‖) := by
    have hv := norm_firstOrder_le a b hab hbb u x
    rw [hsum]
    change ‖firstOrder a b dirs u x‖ ≤ (2 * B) * (‖u x‖ + ((∑ j, ‖u1 j x‖) + ∑ i, ∑ j, ‖u2 i j x‖))
    change ‖firstOrder a b dirs u x‖ ≤ B * (‖u x‖ + ∑ j, ‖u1 j x‖) at hv
    nlinarith [mul_nonneg hB (norm_nonneg (u x)), mul_nonneg hB (hs1 x), mul_nonneg hB (hs2 x)]
  have hder (i x) : ‖fderiv ℝ (firstOrder a b dirs u) x (dirs i)‖ ≤
      (2 * B) * (‖u x‖ + ∑ k, ‖jets k x‖) := by
    have ht := norm_firstOrder_le a b hab hbb (u1 i) x
    simp only [hswap] at ht
    have hm : ‖∑ j, (fderiv ℝ (a j) x (dirs i)) (u1 j x)‖ ≤ B * ∑ j, ‖u1 j x‖ := by
      calc
        _ ≤ ∑ j, ‖(fderiv ℝ (a j) x (dirs i)) (u1 j x)‖ := norm_sum_le _ _
        _ ≤ ∑ j, B * ‖u1 j x‖ := Finset.sum_le_sum fun j _ =>
          ((fderiv ℝ (a j) x (dirs i)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (had i j x) (norm_nonneg _))
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hl : ‖(fderiv ℝ b x (dirs i)) (u x)‖ ≤ B * ‖u x‖ :=
      ((fderiv ℝ b x (dirs i)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbd i x) (norm_nonneg _))
    have hi : ‖u1 i x‖ ≤ ∑ j, ‖u1 j x‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (u1 j x)) (Finset.mem_univ i)
    have hi2 : (∑ j, ‖u2 i j x‖) ≤ ∑ k, ∑ j, ‖u2 k j x‖ :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg (u2 k j x))
        (Finset.mem_univ i)
    rw [hd, hsum]
    have ht' := mul_le_mul_of_nonneg_left (add_le_add hi hi2) hB
    have htri := (norm_add_le
      (firstOrder a b dirs (u1 i) x + ∑ j, (fderiv ℝ (a j) x (dirs i)) (u1 j x))
      ((fderiv ℝ b x (dirs i)) (u x))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [mul_nonneg hB (norm_nonneg (u x)), mul_nonneg hB (hs1 x), mul_nonneg hB (hs2 x)]
  have hnorm : (∑ k, ‖(hjets k).toLp (jets k)‖) =
      (∑ j, ‖(h1 j).toLp _‖) + ∑ i, ∑ j, ‖(h2 i j).toLp _‖ := by
    simp only [Lp.norm_toLp, jets, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  refine ⟨hp, hp1, ?_, ?_⟩
  · have h := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
      (mul_nonneg (by norm_num) hB) hp h0 hjets hval
    simpa only [hnorm, ← add_assoc] using h
  · intro i
    have h := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
      (mul_nonneg (by norm_num) hB) (hp1 i) h0 hjets (hder i)
    simpa only [hnorm, ← add_assoc] using h

end IndexTheory.Index.EuclideanH2Upper


/-! Extend a proved smooth H2-to-H1 estimate on the existing section completions,
retaining compatibility with an already constructed H1-to-L2 operator. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.H2OperatorExtension
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
  {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
  [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [∀ x, Module ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I] [UnitaryAtlas G W]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hbV : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (hbW : ∀ j, tsupport (ρ j) ⊆ (trivializationAt G W (b j)).baseSet)

private local instance sourceNormedSpace :
    NormedSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hbV) := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance

/-- A genuine smooth H2-to-H1 bound gives a unique bounded extension on the
literal H2 and old H1 carriers, agreeing with the existing H1-to-L2 map. -/
theorem exists_unique_completed_map [CompleteSpace G]
    (T : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
      SmoothL2 (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (T₁ : H1 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
      L2Space (F := G) (V := W) I (riemannianVolumeMeasure I M g))
    (hT₁ : ∀ s, T₁ (smoothEmbeddingH1 I g ρ a b ha hbV s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) (T s))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s, ‖smoothEmbeddingH1 I g ρ a b ha hbW (T s)‖ ≤
      K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hbV s‖) :
    ∃! D₂ : HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hbV →L[ℂ]
        H1 (F := G) (V := W) I g ρ a b ha hbW,
      (∀ s, D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hbV s) =
        smoothEmbeddingH1 I g ρ a b ha hbW (T s)) ∧
      (∀ u, inclusion I g ρ a b ha hbW (D₂ u) =
        T₁ (HermitianSectionH2.toH1 I g ρ a b ha hbV u)) ∧
      ‖D₂‖ ≤ K := by
  let f := (smoothEmbeddingH1 I g ρ a b ha hbW).comp T
  let e := HermitianSectionH2.smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hbV
  have hdense : DenseRange e := HermitianSectionH2.denseRange_smoothEmbeddingH2 I g ρ a b ha hbV
  have hbnd : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := hbound
  let D₂ := f.extendOfNorm e
  have hD₂ (s) : D₂ (e s) = f s := LinearMap.extendOfNorm_eq hdense ⟨K, hbnd⟩ s
  refine ⟨D₂, ⟨hD₂, ?_, LinearMap.opNorm_extendOfNorm_le hdense hK hbnd⟩, ?_⟩
  · intro u
    apply isClosed_property hdense
      (isClosed_eq ((inclusion I g ρ a b ha hbW).continuous.comp D₂.continuous)
        (T₁.continuous.comp (HermitianSectionH2.toH1 I g ρ a b ha hbV).continuous))
    intro s
    change inclusion I g ρ a b ha hbW (D₂ (e s)) =
      T₁ (HermitianSectionH2.toH1 I g ρ a b ha hbV (e s))
    rw [hD₂]
    change inclusion I g ρ a b ha hbW (smoothEmbeddingH1 I g ρ a b ha hbW (T s)) =
      T₁ (HermitianSectionH2.toH1 I g ρ a b ha hbV
        (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hbV s))
    rw [inclusion_smoothEmbedding, HermitianSectionH2.toH1_smoothEmbedding, hT₁]
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro u
    apply isClosed_property hdense (isClosed_eq Q.continuous D₂.continuous)
    intro s
    exact (hQ.1 s).trans (hD₂ s).symm

end IndexTheory.Index.H2OperatorExtension


/-! Exact cutoff-output coordinates from the genuine Dirac product rule.
The correction is the original Clifford action of the cutoff differential. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DiracCoordinateDifference4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianScalarMultiplier WeakDirac4
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open WeakLocalization4 ChartCutoffCompatibility
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal positive cutoff output is the actual extended chart operator
minus the genuine cutoff Clifford correction, as an equality of functions. -/
theorem positive_cutoff_output_coordinates
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (s : PositiveSmoothL2 C g) :
    chartCoordinatesLinear I c d χ (toSection I (riemannianVolumeMeasure I M g)
      (positiveTestOperator A g q hm R s)) =
      firstOrder (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
        (extendedPositiveCoefficient A g q c d hK hKΩ none)
        (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I c d χ (toSection I (riemannianVolumeMeasure I M g) s)) -
      chartCoordinatesLinear I c d η (toSection I (riemannianVolumeMeasure I M g)
        (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s)) := by
  apply eq_sub_iff_add_eq.mpr
  have h := FirstJetImage4.positive_cutoff_extended_coordinates A g q hm R c d
    χ.contMDiff hc hd hK hKΩ hχK η he s
  rw [positiveTestOperator_cutoff g q hm hq χ.contMDiff A R] at h
  change chartCoordinatesLinear I c d η
    (toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (positiveTestOperator A g q hm R s)) +
    toSection I (riemannianVolumeMeasure I M g)
      (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s)) = _ at h
  rw [map_add, chartCoordinates_smoothMultiplier I g c d χ.contMDiff he] at h
  exact h

/-- The literal negative cutoff output is the actual extended chart operator
minus the genuine cutoff Clifford correction, as an equality of functions. -/
theorem negative_cutoff_output_coordinates
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (η : M → ℝ) (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (s : NegativeSmoothL2 C g) :
    chartCoordinatesLinear I c d χ (toSection I (riemannianVolumeMeasure I M g)
      (negativeTestOperator A g q hm R s)) =
      firstOrder (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
        (extendedNegativeCoefficient A g q c d hK hKΩ none)
        (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I c d χ (toSection I (riemannianVolumeMeasure I M g) s)) -
      chartCoordinatesLinear I c d η (toSection I (riemannianVolumeMeasure I M g)
        (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s)) := by
  apply eq_sub_iff_add_eq.mpr
  have h := FirstJetImage4.negative_cutoff_extended_coordinates A g q hm R c d
    χ.contMDiff hc hd hK hKΩ hχK η he s
  rw [negativeTestOperator_cutoff g q hm hq χ.contMDiff A R] at h
  change chartCoordinatesLinear I c d η
    (toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (negativeTestOperator A g q hm R s)) +
    toSection I (riemannianVolumeMeasure I M g)
      (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s)) = _ at h
  rw [map_add, chartCoordinates_smoothMultiplier I g c d χ.contMDiff he] at h
  exact h

end IndexTheory.Index.Spin4.DiracCoordinateDifference4


noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.H2JetNorm
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E) => EuclideanSpace.single j (1 : ℝ))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- The unchanged old H1 norm is one of the literal H2 graph factors. -/
theorem smooth_oldH1_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  have h := HermitianSectionH2.toH1_norm_le I g ρ a b ha hb
    (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s)
  rw [HermitianSectionH2.toH1_smoothEmbedding] at h
  exact h

/-- Every ordered second derivative is a literal bounded coordinate of H2. -/
theorem smooth_second_coordinate_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (dirs i) (dirs k) (toSection I _ s)‖ ≤
        ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  exact (PiLp.norm_apply_le (HermitianSectionH2.graphMap I g ρ a b ha hb s).snd (j,i,k)).trans
    (WithLp.norm_snd_le _ _)

/-- One defining cutoff's entire ordered two-jet has a uniform bound by the
literal H2 norm. This is direct product-coordinate control, not norm equivalence. -/
theorem defining_jet_sum_le_H2
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (j : J) :
    ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
      (∑ i, ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (dirs i) (toSection I _ s)‖) +
      (∑ i, ∑ k, ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (dirs k) (dirs i) (toSection I _ s)‖) ≤
      (1 + (Module.finrank ℝ E : ℝ) + (Module.finrank ℝ E : ℝ)^2) *
        ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  have hN := smooth_oldH1_le_H2 I g ρ a b ha hb s
  have hv := (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN
  have hfirst (i) :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,some i)).trans hN
  have hsecond (i k) := smooth_second_coordinate_le_H2 I g ρ a b ha hb s j k i
  have hs1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfirst i)
  have hs2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => hsecond i k))
  have hh := add_le_add (add_le_add hv hs1) hs2
  apply hh.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A coarse sum bound for the original H1 graph, used only for finite assembly. -/
theorem smooth_oldH1_le_value_add_coordinates
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
      ‖s‖ + ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ := by
  have hsum : 0 ≤ ∑ ji, ‖(graphMap I g ρ a b ha hb s).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsqsum := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (fun ji _ => norm_nonneg ((graphMap I g ρ a b ha hb s).snd ji))
  have hsq := smoothEmbeddingH1_norm_sq I g ρ a b ha hb s
  nlinarith [norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s),
    norm_nonneg s, mul_nonneg (norm_nonneg s) hsum]

end IndexTheory.Index.H2JetNorm


noncomputable section
namespace IndexTheory.Index.LpDifferenceNorm
open MeasureTheory Filter
open scoped ContDiff
variable {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup V]
  {μ : Measure E} {u p e : E → V}
/-- Ordinary L2 triangle control for an actual equality of representatives. -/
theorem norm_toLp_le_of_eq_sub
    (hu : MemLp u 2 μ) (hp : MemLp p 2 μ) (he : MemLp e 2 μ)
    (h : u = p - e) :
    ‖hu.toLp u‖ ≤ ‖hp.toLp p‖ + ‖he.toLp e‖ := by
  have heq : hu.toLp u = hp.toLp p - he.toLp e := by
    apply Lp.ext
    filter_upwards [hu.coeFn_toLp,hp.coeFn_toLp,he.coeFn_toLp,
      Lp.coeFn_sub (hp.toLp p) (he.toLp e)] with x hu hp he hs
    rw [hs,Pi.sub_apply,hu,hp,he]
    exact congrFun h x
  rw [heq]
  exact norm_sub_le _ _
end IndexTheory.Index.LpDifferenceNorm

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.SmoothH2DiracUpper4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 WeakDirac4
open FirstOrderGraphMollification ChartCoefficients4 ChartCoefficientExtension4
open WeakLocalization4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hq in
/-- Each defining output chart has one uniform value/first-jet bound by the
literal original H2 norm. The cutoff correction is bounded on original H1. -/
theorem exists_positive_output_chart_H2_bound (j : J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (positiveTestOperator A g q hm R s)‖ ≤
          B * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ∧
      ∀ i, ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (dirs i)
        (toSection I (riemannianVolumeMeasure I M g) (positiveTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) (a j) (b j) (fun x => ρ j x) (ha j) (hb j)
  rcases houter with ⟨η,hη,hηa,hηb,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors := fun k => extendedPositiveCoefficient A g q (a j) (b j) hK hKd (some k)
  let bc : EuStd → positiveSpinors →L[ℝ] negativeSpinors := extendedPositiveCoefficient A g q (a j) (b j) hK hKd none
  have hac (k : Fin (Module.finrank ℝ E4)) := extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKd (some k)
  have hbc := extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKd none
  have hacSmooth : ∀ k, ContDiff ℝ ∞ (ac k) := fun k => (hac k).1
  have hacCompact : ∀ k, HasCompactSupport (ac k) := fun k => (hac k).2.1
  have hbcSmooth : ContDiff ℝ ∞ bc := hbc.1
  have hbcCompact : HasCompactSupport bc := hbc.2.1
  have hEuclidean := EuclideanH2Upper.exists_firstOrder_H2_bound
    (d := Module.finrank ℝ E4) (V := positiveSpinors) (W := negativeSpinors) ac bc
    hacSmooth hacCompact hbcSmooth hbcCompact
  rcases hEuclidean with ⟨B,hB,hbound⟩
  have hSymbol := ZeroOrderH1Four.exists_uniform_cutoffSymbolSmooth_oldH1_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  rcases hSymbol with ⟨S,hS,hSp,hSn⟩
  have hValInfo := exists_chartCoordinates_norm_le
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g (a j) (b j) hη hηa hηb
  rcases hValInfo with ⟨V,hV,hVal⟩
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hDInfo (i : Fin (Module.finrank ℝ E4)) :=
    H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i)
  choose D hD hDer using hDInfo
  let Q : ℝ := 1 + (Module.finrank ℝ E4 : ℝ) + (Module.finrank ℝ E4 : ℝ)^2
  have hQ : 0 ≤ Q := by positivity
  let T := V + ∑ i, D i
  have hDT i : D i ≤ T := by
    have := Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ i)
    dsimp only [T]
    linarith [hV.le]
  have hVT : V ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hD k)
  have hT : 0 ≤ T := hV.le.trans hVT
  refine ⟨B * Q + T * S,add_nonneg (mul_nonneg hB hQ) (mul_nonneg hT hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : NegativeSmoothL2 C g := positiveCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → negativeSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖
  have hN := H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s
  have heN : ‖smoothEmbeddingH1 I g ρ a b ha hb e‖ ≤ S * N :=
    (hSp s).trans (mul_le_mul_of_nonneg_left hN hS)
  have he0N : ‖e‖ ≤ S * N :=
    (ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb e).trans heN
  have hψ := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h1 (i : Fin (Module.finrank ℝ E4)) := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ s) (dirs i)
  have h2 (i k : Fin (Module.finrank ℝ E4)) := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs k) (dirs i)
  have hPEval := hbound ψ hψ h0 h1 h2
  rcases hPEval with ⟨hp,hp1,hp0b,hp1b⟩
  have hjets := H2JetNorm.defining_jet_sum_le_H2 I g ρ a b ha hb s j
  have hpn : ‖hp.toLp Pψ‖ ≤ (B * Q) * N := by
    exact hp0b.trans ((mul_le_mul_of_nonneg_left hjets hB).trans_eq (mul_assoc B Q N).symm)
  have hp1n i : ‖(hp1 i).toLp _‖ ≤ (B * Q) * N :=
    (hp1b i).trans ((mul_le_mul_of_nonneg_left hjets hB).trans_eq (mul_assoc B Q N).symm)
  have he0 := chartCoordinates_memLp I (a j) (b j) hη hηa hηb (toSection I μ e)
  have he1 i := chartCoordinates_fderiv_memLp I (a j) (b j) hη hηa hηb (toSection I μ e) (dirs i)
  have hen : ‖he0.toLp eψ‖ ≤ (T * S) * N := by
    exact (hVal e).trans ((mul_le_mul_of_nonneg_left he0N hV.le).trans
      ((mul_le_mul_of_nonneg_right hVT (mul_nonneg hS (norm_nonneg _))).trans_eq
        (mul_assoc T S N).symm))
  have he1n i : ‖(he1 i).toLp _‖ ≤ (T * S) * N := by
    exact (hDer i e).trans ((mul_le_mul_of_nonneg_left heN (hD i)).trans
      ((mul_le_mul_of_nonneg_right (hDT i) (mul_nonneg hS (norm_nonneg _))).trans_eq
        (mul_assoc T S N).symm))
  have hraw := DiracCoordinateDifference4.positive_cutoff_output_coordinates g q hm hq A R
    (a j) (b j) (ρ j) (ha j) (hb j) hK hKd (Subset.refl _) η he s
  have hy0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (positiveTestOperator A g q hm R s))
  have hPsm := FirstOrderJetEstimate.contDiff_firstOrder ac bc dirs (fun k => (hac k).1) hbc.1 hψ
  have hesm := chartCoordinates_contDiff I (a j) (b j) hη hηa hηb (toSection I μ e)
  constructor
  · have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy0 hp he0 hraw
    exact hh.trans ((add_le_add hpn hen).trans_eq (add_mul (B * Q) (T * S) N).symm)
  · intro i
    have hy1 := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I μ (positiveTestOperator A g q hm R s)) (dirs i)
    have hraw1 : (fun y => fderiv ℝ
        (chartCoordinatesLinear I (a j) (b j) (ρ j)
          (toSection I μ (positiveTestOperator A g q hm R s))) y (dirs i)) =
        (fun y => fderiv ℝ Pψ y (dirs i)) - (fun y => fderiv ℝ eψ y (dirs i)) := by
      funext y
      rw [hraw, fderiv_sub (hPsm.differentiable (by simp) y) (hesm.differentiable (by simp) y)]
      rfl
    have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy1 (hp1 i) (he1 i) hraw1
    exact hh.trans ((add_le_add (hp1n i) (he1n i)).trans_eq (add_mul (B * Q) (T * S) N).symm)


include hq in
/-- Each defining output chart has one uniform value/first-jet bound by the
literal original H2 norm. The cutoff correction is bounded on original H1. -/
theorem exists_negative_output_chart_H2_bound (j : J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (negativeTestOperator A g q hm R s)‖ ≤
          B * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ∧
      ∀ i, ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (dirs i)
        (toSection I (riemannianVolumeMeasure I M g) (negativeTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) (a j) (b j) (fun x => ρ j x) (ha j) (hb j)
  rcases houter with ⟨η,hη,hηa,hηb,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors := fun k => extendedNegativeCoefficient A g q (a j) (b j) hK hKd (some k)
  let bc : EuStd → negativeSpinors →L[ℝ] positiveSpinors := extendedNegativeCoefficient A g q (a j) (b j) hK hKd none
  have hac (k : Fin (Module.finrank ℝ E4)) := extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKd (some k)
  have hbc := extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKd none
  have hacSmooth : ∀ k, ContDiff ℝ ∞ (ac k) := fun k => (hac k).1
  have hacCompact : ∀ k, HasCompactSupport (ac k) := fun k => (hac k).2.1
  have hbcSmooth : ContDiff ℝ ∞ bc := hbc.1
  have hbcCompact : HasCompactSupport bc := hbc.2.1
  have hEuclidean := EuclideanH2Upper.exists_firstOrder_H2_bound
    (d := Module.finrank ℝ E4) (V := negativeSpinors) (W := positiveSpinors) ac bc
    hacSmooth hacCompact hbcSmooth hbcCompact
  rcases hEuclidean with ⟨B,hB,hbound⟩
  have hSymbol := ZeroOrderH1Four.exists_uniform_cutoffSymbolSmooth_oldH1_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  rcases hSymbol with ⟨S,hS,hSn,hSp⟩
  have hValInfo := exists_chartCoordinates_norm_le
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g (a j) (b j) hη hηa hηb
  rcases hValInfo with ⟨V,hV,hVal⟩
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hDInfo (i : Fin (Module.finrank ℝ E4)) :=
    H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i)
  choose D hD hDer using hDInfo
  let Q : ℝ := 1 + (Module.finrank ℝ E4 : ℝ) + (Module.finrank ℝ E4 : ℝ)^2
  have hQ : 0 ≤ Q := by positivity
  let T := V + ∑ i, D i
  have hDT i : D i ≤ T := by
    have := Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ i)
    dsimp only [T]
    linarith [hV.le]
  have hVT : V ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hD k)
  have hT : 0 ≤ T := hV.le.trans hVT
  refine ⟨B * Q + T * S,add_nonneg (mul_nonneg hB hQ) (mul_nonneg hT hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : PositiveSmoothL2 C g := negativeCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → positiveSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖
  have hN := H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s
  have heN : ‖smoothEmbeddingH1 I g ρ a b ha hb e‖ ≤ S * N :=
    (hSp s).trans (mul_le_mul_of_nonneg_left hN hS)
  have he0N : ‖e‖ ≤ S * N :=
    (ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb e).trans heN
  have hψ := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h1 (i : Fin (Module.finrank ℝ E4)) := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ s) (dirs i)
  have h2 (i k : Fin (Module.finrank ℝ E4)) := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs k) (dirs i)
  have hPEval := hbound ψ hψ h0 h1 h2
  rcases hPEval with ⟨hp,hp1,hp0b,hp1b⟩
  have hjets := H2JetNorm.defining_jet_sum_le_H2 I g ρ a b ha hb s j
  have hpn : ‖hp.toLp Pψ‖ ≤ (B * Q) * N := by
    exact hp0b.trans ((mul_le_mul_of_nonneg_left hjets hB).trans_eq (mul_assoc B Q N).symm)
  have hp1n i : ‖(hp1 i).toLp _‖ ≤ (B * Q) * N :=
    (hp1b i).trans ((mul_le_mul_of_nonneg_left hjets hB).trans_eq (mul_assoc B Q N).symm)
  have he0 := chartCoordinates_memLp I (a j) (b j) hη hηa hηb (toSection I μ e)
  have he1 i := chartCoordinates_fderiv_memLp I (a j) (b j) hη hηa hηb (toSection I μ e) (dirs i)
  have hen : ‖he0.toLp eψ‖ ≤ (T * S) * N := by
    exact (hVal e).trans ((mul_le_mul_of_nonneg_left he0N hV.le).trans
      ((mul_le_mul_of_nonneg_right hVT (mul_nonneg hS (norm_nonneg _))).trans_eq
        (mul_assoc T S N).symm))
  have he1n i : ‖(he1 i).toLp _‖ ≤ (T * S) * N := by
    exact (hDer i e).trans ((mul_le_mul_of_nonneg_left heN (hD i)).trans
      ((mul_le_mul_of_nonneg_right (hDT i) (mul_nonneg hS (norm_nonneg _))).trans_eq
        (mul_assoc T S N).symm))
  have hraw := DiracCoordinateDifference4.negative_cutoff_output_coordinates g q hm hq A R
    (a j) (b j) (ρ j) (ha j) (hb j) hK hKd (Subset.refl _) η he s
  have hy0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (negativeTestOperator A g q hm R s))
  have hPsm := FirstOrderJetEstimate.contDiff_firstOrder ac bc dirs (fun k => (hac k).1) hbc.1 hψ
  have hesm := chartCoordinates_contDiff I (a j) (b j) hη hηa hηb (toSection I μ e)
  constructor
  · have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy0 hp he0 hraw
    exact hh.trans ((add_le_add hpn hen).trans_eq (add_mul (B * Q) (T * S) N).symm)
  · intro i
    have hy1 := chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I μ (negativeTestOperator A g q hm R s)) (dirs i)
    have hraw1 : (fun y => fderiv ℝ
        (chartCoordinatesLinear I (a j) (b j) (ρ j)
          (toSection I μ (negativeTestOperator A g q hm R s))) y (dirs i)) =
        (fun y => fderiv ℝ Pψ y (dirs i)) - (fun y => fderiv ℝ eψ y (dirs i)) := by
      funext y
      rw [hraw, fderiv_sub (hPsm.differentiable (by simp) y) (hesm.differentiable (by simp) y)]
      rfl
    have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy1 (hp1 i) (he1 i) hraw1
    exact hh.trans ((add_le_add (hp1n i) (he1n i)).trans_eq (add_mul (B * Q) (T * S) N).symm)

end IndexTheory.Index.Spin4.SmoothH2DiracUpper4

namespace IndexTheory.Index.Spin4.SmoothH2DiracUpper4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 WeakDirac4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hq in
/-- The genuine smooth positive Dirac map is bounded from literal original H2
into unchanged original H1. All constants are fixed before the section. -/
theorem exists_positive_smooth_H2_H1_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  have hBaseInfo := DiracChartEstimate4.exists_norm_positiveTestOperator_le_H1
    A g q hm R ρ a b ha hb
  rcases hBaseInfo with ⟨B₀,hB₀,hbase⟩
  have hCharts (j : J) := exists_positive_output_chart_H2_bound g q hm hq A R ρ a b ha hb j
  choose B hB hchart using hCharts
  refine ⟨B₀ + ∑ ji : J × Option (Fin (Module.finrank ℝ E4)), B ji.1,
    add_nonneg hB₀ (Finset.sum_nonneg fun ji _ => hB ji.1),?_⟩
  intro s
  have hvalue := (hbase s).trans (mul_le_mul_of_nonneg_left
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s) hB₀)
  have hcoords (ji : J × Option (Fin (Module.finrank ℝ E4))) :
      ‖(graphMap I g ρ a b ha hb (positiveTestOperator A g q hm R s)).snd ji‖ ≤
        B ji.1 * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact (hchart j s).1
    | some k => exact (hchart j s).2 k
  have hrough := H2JetNorm.smooth_oldH1_le_value_add_coordinates I g ρ a b ha hb
    (positiveTestOperator A g q hm R s)
  have htotal := add_le_add hvalue (Finset.sum_le_sum (s := Finset.univ)
    (fun (ji : J × Option (Fin (Module.finrank ℝ E4))) _ => hcoords ji))
  have hscalar (x : ℝ) : B₀ * x +
      (∑ ji : J × Option (Fin (Module.finrank ℝ E4)), B ji.1 * x) =
      (B₀ + ∑ ji : J × Option (Fin (Module.finrank ℝ E4)), B ji.1) * x := by
    rw [add_mul, Finset.sum_mul]
  exact hrough.trans (htotal.trans_eq (hscalar _))

include hq in
/-- The genuine smooth negative Dirac map obeys the same literal H2-to-H1
upper bound on its original opposite chiral carriers. -/
theorem exists_negative_smooth_H2_H1_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
  classical
  have hBaseInfo := DiracChartEstimate4.exists_norm_negativeTestOperator_le_H1
    A g q hm R ρ a b ha hb
  rcases hBaseInfo with ⟨B₀,hB₀,hbase⟩
  have hCharts (j : J) := exists_negative_output_chart_H2_bound g q hm hq A R ρ a b ha hb j
  choose B hB hchart using hCharts
  refine ⟨B₀ + ∑ ji : J × Option (Fin (Module.finrank ℝ E4)), B ji.1,
    add_nonneg hB₀ (Finset.sum_nonneg fun ji _ => hB ji.1),?_⟩
  intro s
  have hvalue := (hbase s).trans (mul_le_mul_of_nonneg_left
    (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s) hB₀)
  have hcoords (ji : J × Option (Fin (Module.finrank ℝ E4))) :
      ‖(graphMap I g ρ a b ha hb (negativeTestOperator A g q hm R s)).snd ji‖ ≤
        B ji.1 * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ := by
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact (hchart j s).1
    | some k => exact (hchart j s).2 k
  have hrough := H2JetNorm.smooth_oldH1_le_value_add_coordinates I g ρ a b ha hb
    (negativeTestOperator A g q hm R s)
  have htotal := add_le_add hvalue (Finset.sum_le_sum (s := Finset.univ)
    (fun (ji : J × Option (Fin (Module.finrank ℝ E4))) _ => hcoords ji))
  have hscalar (x : ℝ) : B₀ * x +
      (∑ ji : J × Option (Fin (Module.finrank ℝ E4)), B ji.1 * x) =
      (B₀ + ∑ ji : J × Option (Fin (Module.finrank ℝ E4)), B ji.1) * x := by
    rw [add_mul, Finset.sum_mul]
  exact hrough.trans (htotal.trans_eq (hscalar _))

end IndexTheory.Index.Spin4.SmoothH2DiracUpper4


noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H2DiracExtension4
open Bundle DifferentialGeometry
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A proved smooth bound extends the actual positive Dirac uniquely from
the original H2 to the old negative H1, retaining its canonical H1-to-L2 map. -/
theorem exists_unique_positive_H2Dirac_of_bound
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖) :
    ∃! D₂ : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (D₂ u) =
        positiveH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH2.toH1 I g ρ a b ha hb u)) ∧
      ‖D₂‖ ≤ K := by
  exact H2OperatorExtension.exists_unique_completed_map
    (F := positiveSpinors) (G := negativeSpinors)
    (V := C.positiveCore.Fiber) (W := C.negativeCore.Fiber)
    I g ρ a b ha hb hb (positiveTestOperator A g q hm R)
    (positiveH1Dirac C A g q hm R ρ a b ha hb)
    (fun s => positiveH1Dirac_smooth C A g q hm R ρ a b ha hb s) hK hbound

/-- A proved smooth bound extends the actual negative Dirac uniquely from
the original H2 to the old positive H1, retaining its canonical H1-to-L2 map. -/
theorem exists_unique_negative_H2Dirac_of_bound
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ ≤
        K * ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖) :
    ∃! D₂ : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (D₂ u) =
        negativeH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH2.toH1 I g ρ a b ha hb u)) ∧
      ‖D₂‖ ≤ K := by
  exact H2OperatorExtension.exists_unique_completed_map
    (F := negativeSpinors) (G := positiveSpinors)
    (V := C.negativeCore.Fiber) (W := C.positiveCore.Fiber)
    I g ρ a b ha hb hb (negativeTestOperator A g q hm R)
    (negativeH1Dirac C A g q hm R ρ a b ha hb)
    (fun s => negativeH1Dirac_smooth C A g q hm R ρ a b ha hb s) hK hbound

end IndexTheory.Index.Spin4.H2DiracExtension4


noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H2DiracExtension4
open Bundle DifferentialGeometry
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (R : SpinCFrameRegularity4 A g q) [SigmaCompactSpace M] [BoundarylessManifold I M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hq in
/-- The actual positive Dirac has a unique bounded extension from the literal
original H2 to original H1, with its original H1-to-L2 map unchanged.
The geometric smooth estimate is proved, not assumed. -/
theorem exists_unique_positive_H2Dirac :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! D₂ : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      (∀ s : PositiveSmoothL2 C g,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (D₂ u) =
        positiveH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH2.toH1 I g ρ a b ha hb u)) ∧
      ‖D₂‖ ≤ K := by
  have hBoundInfo := SmoothH2DiracUpper4.exists_positive_smooth_H2_H1_bound
    g q hm hq A R ρ a b ha hb
  rcases hBoundInfo with ⟨K,hK,hbound⟩
  exact ⟨K,hK,exists_unique_positive_H2Dirac_of_bound C A g q hm R ρ a b ha hb hK hbound⟩


include hq in
/-- The actual negative Dirac has a unique bounded extension from the literal
original H2 to original H1, with its original H1-to-L2 map unchanged.
The geometric smooth estimate is proved, not assumed. -/
theorem exists_unique_negative_H2Dirac :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! D₂ : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb →L[ℂ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      (∀ s : NegativeSmoothL2 C g,
        D₂ (HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s) =
          smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)) ∧
      (∀ u, inclusion I g ρ a b ha hb (D₂ u) =
        negativeH1Dirac C A g q hm R ρ a b ha hb
          (HermitianSectionH2.toH1 I g ρ a b ha hb u)) ∧
      ‖D₂‖ ≤ K := by
  have hBoundInfo := SmoothH2DiracUpper4.exists_negative_smooth_H2_H1_bound
    g q hm hq A R ρ a b ha hb
  rcases hBoundInfo with ⟨K,hK,hbound⟩
  exact ⟨K,hK,exists_unique_negative_H2Dirac_of_bound C A g q hm R ρ a b ha hb hK hbound⟩

end IndexTheory.Index.Spin4.H2DiracExtension4
