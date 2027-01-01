import IndexTheory.Index.FirstJetH1Estimate
import IndexTheory.Index.ThirdMatrixProduct
import IndexTheory.Index.SpinorH3ChartDerivatives4
import IndexTheory.Index.SpinorSupportedH2Reconstruction4
import IndexTheory.Index.SpinorH2ChartDerivatives4
import IndexTheory.Index.SpinorSupportedH1Reconstruction4
import IndexTheory.Index.SpinorZeroOrderH2Bound4
import IndexTheory.Index.SpinorZeroOrderH3Bound4

/-! The actual ordered second derivative of a first-jet image is controlled
by third jets of the original first-order output and at most third input jets. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.FirstJetH2Estimate
open MeasureTheory Filter Set
open FirstOrderGraphMollification FirstOrderSmoothCommutator FirstOrderJetEstimate
open ThirdMatrixProduct (directional)
open scoped ContDiff Topology
variable {n : ℕ} {V W ι : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem directional_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v : E) : ContDiff ℝ ∞ (directional v u) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem directional_sub {u z : E → W} (hu : ContDiff ℝ ∞ u)
    (hz : ContDiff ℝ ∞ z) (v : E) :
    directional v (u - z) = directional v u - directional v z := by
  funext x
  exact congrArg (fun A : E →L[ℝ] W => A v)
    (fderiv_sub (hu.differentiable (by simp) x) (hz.differentiable (by simp) x))

private theorem directional_sum {f : ι → E → W} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (v : E) :
    directional v (fun x => ∑ j, f j x) = fun x => ∑ j, directional v (f j) x := by
  funext x
  simp only [directional, fderiv_fun_sum (u := Finset.univ)
    (fun j _ => (hf j).differentiable (by simp) x), sum_apply]

private theorem second_sub {u z : E → W} (hu : ContDiff ℝ ∞ u)
    (hz : ContDiff ℝ ∞ z) (w t : E) :
    directional t (directional w (u - z)) =
      directional t (directional w u) - directional t (directional w z) := by
  rw [directional_sub hu hz, directional_sub (directional_smooth hu w) (directional_smooth hz w)]

private theorem second_sum {f : ι → E → W} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (w t : E) :
    directional t (directional w (fun x => ∑ j, f j x)) =
      fun x => ∑ j, directional t (directional w (f j)) x := by
  rw [directional_sum hf, directional_sum (fun j => directional_smooth (hf j) w)]

private theorem second_firstJet_expression
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ContDiff ℝ ∞ b)
    {u : E → V} (hu : ContDiff ℝ ∞ u) (r w t : E) :
    directional t (directional w (firstOrder a b v (directional r u))) =
      fun x => directional t (directional w (directional r (firstOrder a b v u))) x -
        (∑ j, directional t (directional w
          (fun y => directional r (a j) y (directional (v j) u y))) x) -
        directional t (directional w (fun y => directional r b y (u y))) x := by
  have hprod (j : ι) : ContDiff ℝ ∞
      (fun y => directional r (a j) y (directional (v j) u y)) :=
    (directional_smooth (ha j) r).clm_apply (directional_smooth hu (v j))
  have hsum : ContDiff ℝ ∞ (fun y => ∑ j, directional r (a j) y (directional (v j) u y)) :=
    ContDiff.sum fun j _ => hprod j
  have hbp : ContDiff ℝ ∞ (fun y => directional r b y (u y)) :=
    (directional_smooth hb r).clm_apply hu
  have hPu := directional_smooth (contDiff_firstOrder a b v ha hb hu) r
  have he : firstOrder a b v (directional r u) =
      (directional r (firstOrder a b v u) -
        fun y => ∑ j, directional r (a j) y (directional (v j) u y)) -
        fun y => directional r b y (u y) := by
    funext y
    exact firstOrder_derivative a b v (fun j => (ha j).differentiable (by simp) y)
      (hb.differentiable (by simp) y) hu.contDiffAt r
  have hdiff : ContDiff ℝ ∞ (directional r (firstOrder a b v u) -
      fun y => ∑ j, directional r (a j) y (directional (v j) u y)) := hPu.sub hsum
  have ho := second_sub hdiff hbp w t
  have hi := second_sub hPu hsum w t
  have hs := second_sum hprod w t
  funext x
  calc
    _ = directional t (directional w ((directional r (firstOrder a b v u) -
        fun y => ∑ j, directional r (a j) y (directional (v j) u y)) -
        fun y => directional r b y (u y))) x :=
      congrFun (congrArg (fun f => directional t (directional w f)) he) x
    _ = (directional t (directional w (directional r (firstOrder a b v u) -
        fun y => ∑ j, directional r (a j) y (directional (v j) u y)))) x -
        directional t (directional w (fun y => directional r b y (u y))) x := congrFun ho x
    _ = (directional t (directional w (directional r (firstOrder a b v u))) x -
        directional t (directional w (fun y => ∑ j, directional r (a j) y (directional (v j) u y))) x) -
        directional t (directional w (fun y => directional r b y (u y))) x :=
      congrArg (fun z => z - directional t (directional w (fun y => directional r b y (u y))) x)
        (congrFun hi x)
    _ = _ := congrArg (fun z => directional t (directional w (directional r (firstOrder a b v u))) x -
      z - directional t (directional w (fun y => directional r b y (u y))) x) (congrFun hs x)

private theorem second_product_norm_le
    {A : E → V →L[ℝ] W} (hA : ContDiff ℝ ∞ A) {u : E → V} (hu : ContDiff ℝ ∞ u)
    (w t : E) {B : ℝ}
    (hB : ∀ x, ‖A x‖ ≤ B ∧ ‖directional w A x‖ ≤ B ∧
      ‖directional t A x‖ ≤ B ∧ ‖directional t (directional w A) x‖ ≤ B) (x : E) :
    ‖directional t (directional w (fun y => A y (u y))) x‖ ≤
      B * (‖u x‖ + ‖directional w u x‖ + ‖directional t u x‖ +
        ‖directional t (directional w u) x‖) := by
  change ‖fderiv ℝ (fun z => fderiv ℝ (fun y => A y (u y)) z w) x t‖ ≤ _
  rw [SecondMatrixProduct.second_product_rule hA hu w t x]
  have h₀ := ((A x).le_opNorm (directional t (directional w u) x)).trans
    (mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _))
  have h₁ := ((directional t A x).le_opNorm (directional w u x)).trans
    (mul_le_mul_of_nonneg_right (hB x).2.2.1 (norm_nonneg _))
  have h₂ := ((directional w A x).le_opNorm (directional t u x)).trans
    (mul_le_mul_of_nonneg_right (hB x).2.1 (norm_nonneg _))
  have h₃ := ((directional t (directional w A) x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (hB x).2.2.2 (norm_nonneg _))
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃)).trans_eq (by ring)

/-- One coefficient-dependent constant bounds the actual ordered second
first-jet image. All L2 memberships come from the smooth compact input, and
no fourth input derivative or desired estimate is supplied. -/
theorem exists_firstJet_image_secondDerivative_bound
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (r w t : E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b v (fun z => fderiv ℝ u z r)) y w) x t) 2 volume).toReal ≤
      B * ((eLpNorm u 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ u x w) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ u x t) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y w) x t) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
          (fun z => fderiv ℝ (firstOrder a b v u) z r) y w) x t) 2 volume).toReal +
        ∑ j, ((eLpNorm (fun x => fderiv ℝ u x (v j)) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (v j)) x t) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
            (fun z => fderiv ℝ u z (v j)) y w) x t) 2 volume).toReal)) := by
  classical
  have hda (j : ι) := directional_smooth (ha j) r
  have hdb := directional_smooth hb r
  choose K hK hk using fun j => SecondMatrixProduct.exists_secondJet_bound
    (directional r (a j)) (hda j) ((hac j).fderiv_apply ℝ r) w t
  obtain ⟨K₀,hK₀,hk₀⟩ := SecondMatrixProduct.exists_secondJet_bound
    (directional r b) hdb (hbc.fderiv_apply ℝ r) w t
  let B := 1 + K₀ + ∑ j, K j
  have hsumK : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hK j
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hKb : K₀ ≤ B := by dsimp only [B]; linarith
  have hKa (j : ι) : K j ≤ B := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hK k) (Finset.mem_univ j)
    dsimp only [B]
    linarith
  have haB (j : ι) (x : E) :=
    And.intro ((hk j x).1.trans (hKa j)) (And.intro ((hk j x).2.1.trans (hKa j))
      (And.intro ((hk j x).2.2.1.trans (hKa j)) ((hk j x).2.2.2.trans (hKa j))))
  have hbB (x : E) :=
    And.intro ((hk₀ x).1.trans hKb) (And.intro ((hk₀ x).2.1.trans hKb)
      (And.intro ((hk₀ x).2.2.1.trans hKb) ((hk₀ x).2.2.2.trans hKb)))
  refine ⟨B,hB,?_⟩
  intro u hu huc
  have hum : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have hduL (z : E) : MemLp (directional z u) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp hu huc z w t 1
  have hdduL (z z' : E) : MemLp (directional z' (directional z u)) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp hu huc z z' t 4
  have hddduL (z z' z'' : E) : MemLp (directional z'' (directional z' (directional z u))) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp hu huc z z' z'' 7
  have hPu := contDiff_firstOrder a b v ha hb hu
  have hPuc : HasCompactSupport (firstOrder a b v u) :=
    huc.of_isClosed_subset (isClosed_tsupport _) (SupportedMollification.tsupport_firstOrder_subset a b v u)
  have hmain : MemLp (directional t (directional w (directional r (firstOrder a b v u)))) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp hPu hPuc r w t 7
  have hPduc : HasCompactSupport (firstOrder a b v (directional r u)) :=
    (huc.fderiv_apply ℝ r).of_isClosed_subset (isClosed_tsupport _)
      (SupportedMollification.tsupport_firstOrder_subset a b v _)
  have hout : MemLp (directional t (directional w (firstOrder a b v (directional r u)))) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp (contDiff_firstOrder a b v ha hb (directional_smooth hu r))
      hPduc w t r 4
  let f : Fin 4 × Option ι → E → ℝ := fun i => match i.2 with
    | none => ![fun x => ‖directional w u x‖, fun x => ‖directional t u x‖,
        fun x => ‖directional t (directional w u) x‖,
        fun x => ‖directional t (directional w (directional r (firstOrder a b v u))) x‖] i.1
    | some j => ![fun x => ‖directional (v j) u x‖,
        fun x => ‖directional w (directional (v j) u) x‖,
        fun x => ‖directional t (directional (v j) u) x‖,
        fun x => ‖directional t (directional w (directional (v j) u)) x‖] i.1
  have hfm (i : Fin 4 × Option ι) : MemLp (f i) 2 volume := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> cases j
    · exact (hduL w).norm
    · exact (hduL _).norm
    · exact (hduL t).norm
    · exact (hdduL _ _).norm
    · exact (hdduL w t).norm
    · exact (hdduL _ _).norm
    · exact hmain.norm
    · exact (hddduL _ _ _).norm
  have hpoint (x : E) :
      ‖directional t (directional w (firstOrder a b v (directional r u))) x‖ ≤
        B * (‖‖u x‖‖ + ∑ i, ‖f i x‖) := by
    rw [second_firstJet_expression a b v ha hb hu r w t]
    have hj (j : ι) := second_product_norm_le (hda j) (directional_smooth hu (v j)) w t (haB j) x
    have hjb := second_product_norm_le hdb hu w t hbB x
    have hjs := (norm_sum_le (s := Finset.univ) (fun j =>
      directional t (directional w (fun y => directional r (a j) y (directional (v j) u y))) x)).trans
        (Finset.sum_le_sum fun j _ => hj j)
    rw [← Finset.mul_sum] at hjs
    have hm := mul_le_mul_of_nonneg_right hB1
      (norm_nonneg (directional t (directional w (directional r (firstOrder a b v u))) x))
    rw [one_mul] at hm
    have hnorm := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hm hjs)) hjb)
    apply hnorm.trans_eq
    simp only [f,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Fintype.sum_option,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,norm_norm,add_zero]
    simp only [Finset.sum_add_distrib]
    ring
  have hh := Spin4.DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    hB hout.aestronglyMeasurable hum.norm hfm hpoint
  simp only [f,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fintype.sum_option,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at hh
  rw [eLpNorm_norm _ hum.aestronglyMeasurable,eLpNorm_norm _ (hduL w).aestronglyMeasurable,
    eLpNorm_norm _ (hduL t).aestronglyMeasurable,eLpNorm_norm _ (hdduL w t).aestronglyMeasurable,
    eLpNorm_norm _ hmain.aestronglyMeasurable] at hh
  simp_rw [eLpNorm_norm _ (hduL _).aestronglyMeasurable,
    eLpNorm_norm _ (hdduL _ _).aestronglyMeasurable,
    eLpNorm_norm _ (hddduL _ _ _).aestronglyMeasurable] at hh
  convert hh using 1
  simp only [Finset.sum_add_distrib]
  ring

end IndexTheory.Index.FirstJetH2Estimate
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.FirstJetH2Image4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open FirstOrderGraphMollification FirstOrderJetEstimate ChartCoefficients4 ChartCoefficientExtension4
open FirstJetLift CutoffChartLift WeakChartTranspose4 ChartGraphReconstruction4
open HermitianScalarMultiplier WeakDirac4 ChartTestReconstruction
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open HermitianSectionH2 HermitianSectionH3 FirstJetImage4 FirstJetH1Estimate H2ChartDerivatives4
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)
variable (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
  (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) (C.baseSet i))

include hq in
set_option backward.isDefEq.respectTransparency false in
/-- Direct first-order chart reconstruction of the actual lifted Dirac image.
The right side only uses known H3 norms of s and D(χs), never of the lift. -/
theorem exists_positive_firstJet_Dirac_H2_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
        L * (‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  let outputNorm : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let sourceNorm : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let imageNorm : PositiveSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ s, outputNorm s ≤ L * (sourceNorm s + imageNorm s)
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedPositiveCoefficient A g q c d hK hKd (some j)
  let be := extendedPositiveCoefficient A g q c d hK hKd none
  have hae j := (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).1
  have haec j := (extendedPositiveCoefficient_properties A g q R c d hK hKd (some j)).2.1
  have hbe := (extendedPositiveCoefficient_properties A g q R c d hK hKd none).1
  have hbec := (extendedPositiveCoefficient_properties A g q R c d hK hKd none).2.1
  obtain ⟨B,hB,hbound⟩ := exists_firstJet_image_bound ae be
    (fun j => EuclideanSpace.single j 1) v hae haec hbe hbec
  choose Bk hBk hboundk using fun k : Fin (Module.finrank ℝ E4) =>
    exists_firstJet_image_derivative_bound ae be (fun j => EuclideanSpace.single j 1)
      v (EuclideanSpace.single k 1) hae haec hbe hbec
  choose Bkl hBkl hboundkl using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) =>
    FirstJetH2Estimate.exists_firstJet_image_secondDerivative_bound ae be
      (fun j => EuclideanSpace.single j 1) v (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) hae haec hbe hbec
  have reconstruction := SupportedH2Reconstruction4.exists_negative_H2_le_twoJets_of_fixed
    (C := C) g q hm ρ a b ha hb c d ηm hηc hηd hq
  obtain ⟨E,hE,hrec⟩ := reconstruction
  obtain ⟨D,hD,hderiv⟩ := H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηc hηd v
  choose K hKpos hjets using fun j : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1)
  choose S hS hsecondP hsecondN using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) =>
      exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  choose T hT hmainP hmainN using fun k : Fin (Module.finrank ℝ E4) =>
    exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d ηm hηc hηd
      v (EuclideanSpace.single k 1)
  choose U hU hthirdP hthirdN using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) => fun l : Fin (Module.finrank ℝ E4) =>
      H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C)
        g q hm hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  choose W hW hmainThirdP hmainThirdN using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) =>
      H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C)
        g q hm hq ρ a b ha hb c d ηm hηc hηd v
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
  have hV : 0 ≤ V := hVp.le
  let C₀ := V + D + ∑ j, K j
  let Ck := fun k => V + K k + T k + ∑ j, (K j + S j k)
  let Ckl := fun k l => V + K k + K l + S k l + W k l +
    ∑ j, (K j + S j k + S j l + U j k l)
  have hC₀ : 0 ≤ C₀ := add_nonneg (add_nonneg hV hD) (Finset.sum_nonneg fun j _ => hKpos j)
  have hCk k : 0 ≤ Ck k := add_nonneg (add_nonneg (add_nonneg hV (hKpos k)) (hT k))
    (Finset.sum_nonneg fun j _ => add_nonneg (hKpos j) (hS j k))
  have hCkl k l : 0 ≤ Ckl k l :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hV (hKpos k))
      (hKpos l)) (hS k l)) (hW k l))
      (Finset.sum_nonneg fun j _ => add_nonneg (add_nonneg (add_nonneg (hKpos j)
        (hS j k)) (hS j l)) (hU j k l))
  refine ⟨E * (B*C₀ + ∑ k, Bk k*Ck k + ∑ l, ∑ k, Bkl k l*Ckl k l),
    mul_nonneg hE (add_nonneg
      (add_nonneg (mul_nonneg hB hC₀) (Finset.sum_nonneg fun k _ => mul_nonneg (hBk k) (hCk k)))
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => mul_nonneg (hBkl k l) (hCkl k l))),?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := positiveTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  let N := ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
    ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs‖
  have hNs₃ : ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hNd₃ : ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs‖ ≤ N :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hNs₂ := (HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)).trans hNs₃
  have hNd₂ := (HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs)).trans hNd₃
  have hNs := (H2JetNorm.smooth_oldH1_le_H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s).trans hNs₂
  have hNd := (H2JetNorm.smooth_oldH1_le_H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb dχs).trans hNd₂
  have htfix : smoothMultiplier I (riemannianVolumeMeasure I M g) hη t = t := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact positiveChartTest_output_fixed A g q hm R c d
      (firstJetModel I c d χ (toSection I _ s) v)
      (firstJetModel_contDiff I c d χ.contMDiff hc hd (toSection I _ s) v)
      (firstJetModel_hasCompactSupport I c d hc (toSection I _ s) v)
      (firstJetModel_target I c d hc (toSection I _ s) v)
      ((firstJetModel_inverse_support I c d hc (toSection I _ s) v).trans hd) hη
      (fun x hx => he x (firstJetModel_inverse_support I c d hc (toSection I _ s) v hx))
  have hrec' := hrec t htfix
  have hcoord := positive_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hzero := positive_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)
  have hval := (hVal s).trans (mul_le_mul_of_nonneg_left
    ((ConnectionH1ReverseComparison4.positive_norm_le_H1 g ρ a b ha hb s).trans hNs) hV)
  change ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ ≤ V*N at hval
  simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hval
  have hj j := (hjets j s).trans (mul_le_mul_of_nonneg_left hNs (hKpos j))
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hj
  have hsj j k := (hsecondP j k s).trans (mul_le_mul_of_nonneg_left hNs₂ (hS j k))
  simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hsj
  have htj j k l := (hthirdP j k l s).trans (mul_le_mul_of_nonneg_left hNs₃ (hU j k l))
  simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at htj
  have hder := (hderiv dχs).trans (mul_le_mul_of_nonneg_left hNd hD)
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hder
  change (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) 2 volume).toReal ≤ _ at hder
  rw [hzero] at hder
  have hsec k : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder ae be (fun j => EuclideanSpace.single j 1) u) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ T k*N := by
    have hh := (hmainN k dχs).trans (mul_le_mul_of_nonneg_left hNd₂ (hT k))
    simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hh
    change (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ _ at hh
    rw [hzero] at hh
    exact hh
  have hthird k l : (eLpNorm (fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder ae be (fun j => EuclideanSpace.single j 1) u) y v) z
      (EuclideanSpace.single k 1)) x (EuclideanSpace.single l 1)) 2 volume).toReal ≤ W k l*N := by
    have hh := (hmainThirdN k l dχs).trans (mul_le_mul_of_nonneg_left hNd₃ (hW k l))
    simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hh
    change (eLpNorm (fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) z
      (EuclideanSpace.single k 1)) x (EuclideanSpace.single l 1)) 2 volume).toReal ≤ _ at hh
    rw [hzero] at hh
    exact hh
  have hv : ‖smoothChartL2 I g c d hη hηc hηd t‖ ≤ B*C₀*N := by
    simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hbound u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hval hder) hs) hB
    refine hh.trans_eq ?_
    dsimp only [C₀]
    rw [← Finset.sum_mul]
    ring
  have hk k : ‖derivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single k 1)
      (toSection I _ t)‖ ≤ Bk k*Ck k*N := by
    simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hboundk k u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (hj j) (hsj j k)
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hval (hj k)) (hsec k)) hs) (hBk k)
    refine hh.trans_eq ?_
    dsimp only [Ck]
    simp_rw [← add_mul]
    rw [← Finset.sum_mul]
    ring
  have hkl k l : ‖secondDerivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (toSection I _ t)‖ ≤ Bkl k l*Ckl k l*N := by
    simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hboundkl k l u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      add_le_add (add_le_add (add_le_add (hj j) (hsj j k)) (hsj j l)) (htj j k l)
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hval (hj k)) (hj l))
        (hsj k l)) (hthird k l)) hs) (hBkl k l)
    refine hh.trans_eq ?_
    dsimp only [Ckl]
    simp_rw [← add_mul]
    rw [← Finset.sum_mul]
    ring
  refine hrec'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hv (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k))
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
        Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hkl k l)) hE).trans_eq ?_)
  simp_rw [← Finset.sum_mul]
  ring


include hq in
set_option backward.isDefEq.respectTransparency false in
/-- Direct first-order chart reconstruction of the actual lifted Dirac image.
The right side only uses known H3 norms of s and D(χs), never of the lift. -/
theorem exists_negative_firstJet_Dirac_H2_cutoff_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
        L * (‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖) := by
  classical
  let outputNorm : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let sourceNorm : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let imageNorm : NegativeSmoothL2 C g → ℝ := fun s =>
    ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R
      (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ s, outputNorm s ≤ L * (sourceNorm s + imageNorm s)
  obtain ⟨η,hη,hηc,hηd,he,hK,Ω,hΩ,hKΩ,hΩd,_⟩ :=
    ChartCutoffCompatibility4.exists_outer_cutoff_chart_region (C := C) c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hKd := hKΩ.trans hΩd
  let ae := fun j => extendedNegativeCoefficient A g q c d hK hKd (some j)
  let be := extendedNegativeCoefficient A g q c d hK hKd none
  have hae j := (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).1
  have haec j := (extendedNegativeCoefficient_properties A g q R c d hK hKd (some j)).2.1
  have hbe := (extendedNegativeCoefficient_properties A g q R c d hK hKd none).1
  have hbec := (extendedNegativeCoefficient_properties A g q R c d hK hKd none).2.1
  obtain ⟨B,hB,hbound⟩ := exists_firstJet_image_bound ae be
    (fun j => EuclideanSpace.single j 1) v hae haec hbe hbec
  choose Bk hBk hboundk using fun k : Fin (Module.finrank ℝ E4) =>
    exists_firstJet_image_derivative_bound ae be (fun j => EuclideanSpace.single j 1)
      v (EuclideanSpace.single k 1) hae haec hbe hbec
  choose Bkl hBkl hboundkl using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) =>
    FirstJetH2Estimate.exists_firstJet_image_secondDerivative_bound ae be
      (fun j => EuclideanSpace.single j 1) v (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) hae haec hbe hbec
  have reconstruction := SupportedH2Reconstruction4.exists_positive_H2_le_twoJets_of_fixed
    (C := C) g q hm ρ a b ha hb c d ηm hηc hηd hq
  obtain ⟨E,hE,hrec⟩ := reconstruction
  obtain ⟨D,hD,hderiv⟩ := H1ChartDerivatives4.exists_positive_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηc hηd v
  choose K hKpos hjets using fun j : Fin (Module.finrank ℝ E4) =>
    H1ChartDerivatives4.exists_negative_arbitrary_cutoff_derivative_le_oldH1
      A g q R ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1)
  choose S hS hsecondP hsecondN using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) =>
      exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  choose T hT hmainP hmainN using fun k : Fin (Module.finrank ℝ E4) =>
    exists_arbitrary_cutoff_secondDerivative_le_H2 g q hm hq ρ a b ha hb c d ηm hηc hηd
      v (EuclideanSpace.single k 1)
  choose U hU hthirdP hthirdN using fun j : Fin (Module.finrank ℝ E4) =>
    fun k : Fin (Module.finrank ℝ E4) => fun l : Fin (Module.finrank ℝ E4) =>
      H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C)
        g q hm hq ρ a b ha hb c d χ hc hd
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  choose W hW hmainThirdP hmainThirdN using fun k : Fin (Module.finrank ℝ E4) =>
    fun l : Fin (Module.finrank ℝ E4) =>
      H3ChartDerivatives4.exists_arbitrary_cutoff_thirdDerivative_le_H3 (C := C)
        g q hm hq ρ a b ha hb c d ηm hηc hηd v
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  obtain ⟨V,hVp,hVal⟩ := exists_chartCoordinates_norm_le
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
  have hV : 0 ≤ V := hVp.le
  let C₀ := V + D + ∑ j, K j
  let Ck := fun k => V + K k + T k + ∑ j, (K j + S j k)
  let Ckl := fun k l => V + K k + K l + S k l + W k l +
    ∑ j, (K j + S j k + S j l + U j k l)
  have hC₀ : 0 ≤ C₀ := add_nonneg (add_nonneg hV hD) (Finset.sum_nonneg fun j _ => hKpos j)
  have hCk k : 0 ≤ Ck k := add_nonneg (add_nonneg (add_nonneg hV (hKpos k)) (hT k))
    (Finset.sum_nonneg fun j _ => add_nonneg (hKpos j) (hS j k))
  have hCkl k l : 0 ≤ Ckl k l :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hV (hKpos k))
      (hKpos l)) (hS k l)) (hW k l))
      (Finset.sum_nonneg fun j _ => add_nonneg (add_nonneg (add_nonneg (hKpos j)
        (hS j k)) (hS j l)) (hU j k l))
  refine ⟨E * (B*C₀ + ∑ k, Bk k*Ck k + ∑ l, ∑ k, Bkl k l*Ckl k l),
    mul_nonneg hE (add_nonneg
      (add_nonneg (mul_nonneg hB hC₀) (Finset.sum_nonneg fun k _ => mul_nonneg (hBk k) (hCk k)))
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => mul_nonneg (hBkl k l) (hCkl k l))),?_⟩
  intro s
  let u := chartCoordinatesLinear I c d χ (toSection I _ s)
  let t := negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v)
  let dχs := negativeTestOperator A g q hm R
    (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)
  let N := ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
    ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs‖
  have hNs₃ : ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ N :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hNd₃ : ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs‖ ≤ N :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hNs₂ := (HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)).trans hNs₃
  have hNd₂ := (HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs)).trans hNd₃
  have hNs := (H2JetNorm.smooth_oldH1_le_H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s).trans hNs₂
  have hNd := (H2JetNorm.smooth_oldH1_le_H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb dχs).trans hNd₂
  have htfix : smoothMultiplier I (riemannianVolumeMeasure I M g) hη t = t := by
    apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
    rw [← multiplierL2_smooth]
    exact negativeChartTest_output_fixed A g q hm R c d
      (firstJetModel I c d χ (toSection I _ s) v)
      (firstJetModel_contDiff I c d χ.contMDiff hc hd (toSection I _ s) v)
      (firstJetModel_hasCompactSupport I c d hc (toSection I _ s) v)
      (firstJetModel_target I c d hc (toSection I _ s) v)
      ((firstJetModel_inverse_support I c d hc (toSection I _ s) v).trans hd) hη
      (fun x hx => he x (firstJetModel_inverse_support I c d hc (toSection I _ s) v hx))
  have hrec' := hrec t htfix
  have hcoord := negative_firstJet_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s v
  have hzero := negative_cutoff_extended_coordinates A g q hm R c d χ.contMDiff hc hd
    hK hKd (Subset.refl _) η he s
  have hu := chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ s)
  have huc := chartCoordinates_hasCompactSupport I c d hc (toSection I _ s)
  have hval := (hVal s).trans (mul_le_mul_of_nonneg_left
    ((ConnectionH1ReverseComparison4.negative_norm_le_H1 g ρ a b ha hb s).trans hNs) hV)
  change ‖smoothChartL2 I g c d χ.contMDiff hc hd s‖ ≤ V*N at hval
  simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hval
  have hj j := (hjets j s).trans (mul_le_mul_of_nonneg_left hNs (hKpos j))
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hj
  have hsj j k := (hsecondN j k s).trans (mul_le_mul_of_nonneg_left hNs₂ (hS j k))
  simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hsj
  have htj j k l := (hthirdN j k l s).trans (mul_le_mul_of_nonneg_left hNs₃ (hU j k l))
  simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at htj
  have hder := (hderiv dχs).trans (mul_le_mul_of_nonneg_left hNd hD)
  simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hder
  change (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) 2 volume).toReal ≤ _ at hder
  rw [hzero] at hder
  have hsec k : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder ae be (fun j => EuclideanSpace.single j 1) u) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ T k*N := by
    have hh := (hmainP k dχs).trans (mul_le_mul_of_nonneg_left hNd₂ (hT k))
    simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hh
    change (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) x
      (EuclideanSpace.single k 1)) 2 volume).toReal ≤ _ at hh
    rw [hzero] at hh
    exact hh
  have hthird k l : (eLpNorm (fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder ae be (fun j => EuclideanSpace.single j 1) u) y v) z
      (EuclideanSpace.single k 1)) x (EuclideanSpace.single l 1)) 2 volume).toReal ≤ W k l*N := by
    have hh := (hmainThirdP k l dχs).trans (mul_le_mul_of_nonneg_left hNd₃ (hW k l))
    simp only [thirdDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp] at hh
    change (eLpNorm (fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d η (toSection I _ dχs)) y v) z
      (EuclideanSpace.single k 1)) x (EuclideanSpace.single l 1)) 2 volume).toReal ≤ _ at hh
    rw [hzero] at hh
    exact hh
  have hv : ‖smoothChartL2 I g c d hη hηc hηd t‖ ≤ B*C₀*N := by
    simp only [smoothChartL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hbound u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hval hder) hs) hB
    refine hh.trans_eq ?_
    dsimp only [C₀]
    rw [← Finset.sum_mul]
    ring
  have hk k : ‖derivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single k 1)
      (toSection I _ t)‖ ≤ Bk k*Ck k*N := by
    simp only [derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hboundk k u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (hj j) (hsj j k)
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hval (hj k)) (hsec k)) hs) (hBk k)
    refine hh.trans_eq ?_
    dsimp only [Ck]
    simp_rw [← add_mul]
    rw [← Finset.sum_mul]
    ring
  have hkl k l : ‖secondDerivativeL2Linear I c d hη hηc hηd (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (toSection I _ t)‖ ≤ Bkl k l*Ckl k l*N := by
    simp only [secondDerivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
    rw [hcoord]
    refine (hboundkl k l u hu huc).trans ?_
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      add_le_add (add_le_add (add_le_add (hj j) (hsj j k)) (hsj j l)) (htj j k l)
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hval (hj k)) (hj l))
        (hsj k l)) (hthird k l)) hs) (hBkl k l)
    refine hh.trans_eq ?_
    dsimp only [Ckl]
    simp_rw [← add_mul]
    rw [← Finset.sum_mul]
    ring
  refine hrec'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hv (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k))
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
        Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hkl k l)) hE).trans_eq ?_)
  simp_rw [← Finset.sum_mul]
  ring


private theorem cutoff_norm_bound (x y z Km Kc : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ Km) (hc : 0 ≤ Kc)
    (hz : z ≤ Km*y+Kc*x) : x+z ≤ (1+Km+Kc)*(x+y) := by
  nlinarith only [hz,hx,hy,mul_nonneg hm hx,mul_nonneg hc hy]

open WeakLocalization4 ZeroOrderH1Four

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem exists_firstJet_Dirac_H2_bound
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d)) (v : EuStd) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          L * (‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖ ≤
          L * (‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
            ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) := by
  let pN : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  let nN : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  let pO : PositiveSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
    (positiveTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  let nO : NegativeSmoothL2 C g → ℝ := fun s => ‖smoothEmbeddingH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
    (negativeTestOperator A g q hm R (firstJetLift I g c d χ.contMDiff hc hd s v))‖
  change ∃ L : ℝ, 0 ≤ L ∧
    (∀ s : PositiveSmoothL2 C g, pO s ≤ L*(pN s+nN (positiveTestOperator A g q hm R s))) ∧
    (∀ s : NegativeSmoothL2 C g, nO s ≤ L*(nN s+pN (negativeTestOperator A g q hm R s)))
  have LpExists := exists_positive_firstJet_Dirac_H2_cutoff_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨Lp,hLp,hp⟩ := LpExists
  have LnExists := exists_negative_firstJet_Dirac_H2_cutoff_bound A g q hm R hq ρ a b ha hb c d χ hc hd v
  obtain ⟨Ln,hLn,hn⟩ := LnExists
  have KmExists := ZeroOrderH3Four.exists_uniform_smoothMultiplier_H3_bound g q hm hq ρ a b ha hb χ.contMDiff
  obtain ⟨Km,hKm,hmp,hmn⟩ := KmExists
  have KcExists := ZeroOrderH3Four.exists_uniform_cutoffSymbolSmooth_H3_bound g q hm hq ρ a b ha hb χ.contMDiff
  obtain ⟨Kc,hKc,hcp,hcn⟩ := KcExists
  have hB : 0 ≤ 1 + Km + Kc := by positivity
  refine ⟨(Lp + Ln) * (1 + Km + Kc),mul_nonneg (add_nonneg hLp hLn) hB,?_,?_⟩
  · intro s
    have hcut : ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
        (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        Km * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ +
          Kc * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
      let e := smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      have he : e (positiveTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) =
          e (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
            (positiveTestOperator A g q hm R s)) +
          e (positiveCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
        (congrArg e (positiveTestOperator_cutoff g q hm hq χ.contMDiff A R s)).trans (e.map_add _ _)
      change ‖e (positiveTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ _
      exact (congrArg norm he).le.trans
        ((norm_add_le _ _).trans (add_le_add (hmn _) (hcp s)))
    have hnum : ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
          (positiveTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        (1 + Km + Kc) * (‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖) := by
      exact cutoff_norm_bound (pN s) (nN (positiveTestOperator A g q hm R s)) _ Km Kc
        (norm_nonneg _) (norm_nonneg _) hKm hKc hcut
    calc
      _ ≤ Lp * ((1 + Km + Kc) * _) := (hp s).trans (mul_le_mul_of_nonneg_left hnum hLp)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hLn) (mul_nonneg hB (by positivity))
      _ = _ := (mul_assoc _ _ _).symm
  · intro s
    have hcut : ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
        (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        Km * ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ +
          Kc * ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
      let e := smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      have he : e (negativeTestOperator A g q hm R
          (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s)) =
          e (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
            (negativeTestOperator A g q hm R s)) +
          e (negativeCutoffSymbolSmooth g q hm hq χ.contMDiff s) :=
        (congrArg e (negativeTestOperator_cutoff g q hm hq χ.contMDiff A R s)).trans (e.map_add _ _)
      change ‖e (negativeTestOperator A g q hm R
        (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤ _
      exact (congrArg norm he).le.trans
        ((norm_add_le _ _).trans (add_le_add (hmp _) (hcn s)))
    have hnum : ‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
        ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
          (negativeTestOperator A g q hm R
            (smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff s))‖ ≤
        (1 + Km + Kc) * (‖smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ +
          ‖smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖) := by
      exact cutoff_norm_bound (nN s) (pN (negativeTestOperator A g q hm R s)) _ Km Kc
        (norm_nonneg _) (norm_nonneg _) hKm hKc hcut
    calc
      _ ≤ Ln * ((1 + Km + Kc) * _) := (hn s).trans (mul_le_mul_of_nonneg_left hnum hLn)
      _ ≤ (Lp + Ln) * ((1 + Km + Kc) * _) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hLp) (mul_nonneg hB (by positivity))
      _ = _ := (mul_assoc _ _ _).symm

end IndexTheory.Index.Spin4.FirstJetH2Image4
