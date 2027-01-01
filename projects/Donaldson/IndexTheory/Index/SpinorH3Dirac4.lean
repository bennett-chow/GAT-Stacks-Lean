import IndexTheory.Index.SpinorH2Dirac4
import IndexTheory.Index.SpinorH2ChartDerivatives4
import IndexTheory.Index.SpinorZeroOrderH2Bound4
import IndexTheory.Index.HermitianSectionH3

/-! Actual ordered second derivatives of a first-order operator are bounded
by the value and ordered first, second and third input jets. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.EuclideanH3Upper
open MeasureTheory FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped ContDiff ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))

private theorem jet_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : E → Z} (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ u x (dirs i)) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

omit [NormedSpace ℝ W] in
private theorem norm_add_toLp {p q r : E → W}
    (hp : MemLp p 2 volume) (hq : MemLp q 2 volume) (hr : MemLp r 2 volume)
    (he : p = q + r) : ‖hp.toLp p‖ ≤ ‖hq.toLp q‖ + ‖hr.toLp r‖ := by
  subst p
  rw [MemLp.toLp_add hq hr]
  exact norm_add_le _ _

/-- One constant, chosen before the function and its jet bound, controls every
ordered second output derivative. All input jets are actual classical derivatives;
no derivatives of arbitrary weak sections are assumed here. -/
theorem exists_firstOrder_second_output_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → V) (_hu : ContDiff ℝ ∞ u)
      (h0 : MemLp u 2 volume)
      (h1 : ∀ i, MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume)
      (h2 : ∀ i j, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j)) 2 volume)
      (h3 : ∀ i j k, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (dirs i)) y (dirs j)) x (dirs k)) 2 volume)
      (R : ℝ) (_hR : 0 ≤ R)
      (_h0R : ‖h0.toLp u‖ ≤ R)
      (_h1R : ∀ i, ‖(h1 i).toLp _‖ ≤ R)
      (_h2R : ∀ i j, ‖(h2 i j).toLp _‖ ≤ R)
      (_h3R : ∀ i j k, ‖(h3 i j k).toLp _‖ ≤ R),
      ∃ hp2 : ∀ i j, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs u) y (dirs i)) x (dirs j)) 2 volume,
        ∀ i j, ‖(hp2 i j).toLp _‖ ≤ C * R := by
  classical
  obtain ⟨B,hB,hbound⟩ := EuclideanH2Upper.exists_firstOrder_H2_bound a b ha hac hb hbc
  let ai := fun i j x => fderiv ℝ (a j) x (dirs i)
  let bi := fun i x => fderiv ℝ b x (dirs i)
  have hai i j : ContDiff ℝ ∞ (ai i j) := jet_smooth (ha j) i
  have hbi i : ContDiff ℝ ∞ (bi i) := jet_smooth hb i
  have haci i j : HasCompactSupport (ai i j) := (hac j).fderiv_apply ℝ (dirs i)
  have hbci i : HasCompactSupport (bi i) := hbc.fderiv_apply ℝ (dirs i)
  choose D hD hDb using fun i => EuclideanH2Upper.exists_firstOrder_H2_bound
    (ai i) (bi i) (hai i) (haci i) (hbi i) (hbci i)
  let T : ℝ := ∑ i, D i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hD i
  have hDT i : D i ≤ T := Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  let Q : ℝ := 1 + (d : ℝ) + (d : ℝ)^2
  have hQ : 0 ≤ Q := by positivity
  refine ⟨(B+T)*Q, mul_nonneg (add_nonneg hB hT) hQ, ?_⟩
  intro u hu h0 h1 h2 h3 R hR h0R h1R h2R h3R
  have sum_bound (r : Fin d → ℝ) (hr : ∀ i, r i ≤ R) :
      (∑ i, r i) ≤ (d : ℝ) * R := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  have double_bound (r : Fin d → Fin d → ℝ) (hr : ∀ i j, r i j ≤ R) :
      (∑ i, ∑ j, r i j) ≤ (d : ℝ)^2 * R := by
    calc
      _ ≤ ∑ i : Fin d, ((d : ℝ) * R) := Finset.sum_le_sum fun i _ => sum_bound _ (hr i)
      _ = _ := by simp [pow_two, mul_assoc]
  have hjets : ‖h0.toLp u‖ + (∑ j, ‖(h1 j).toLp _‖) +
      (∑ i, ∑ j, ‖(h2 j i).toLp _‖) ≤ Q * R := by
    have hs := sum_bound _ h1R
    have hd := double_bound _ (fun i j => h2R j i)
    dsimp only [Q]
    nlinarith
  let u1 := fun i x => fderiv ℝ u x (dirs i)
  have hu1 i : ContDiff ℝ ∞ (u1 i) := jet_smooth hu i
  have hmain (i) := hbound (u1 i) (hu1 i) (h1 i) (h2 i) (fun j k => h3 i k j)
  choose pm pm1 hm0 hm1 using hmain
  have hcorr (i) := hDb i u hu h0 h1 (fun j k => h2 k j)
  choose pc pc1 hc0 hc1 using hcorr
  have hjet1 i : ‖(h1 i).toLp _‖ + (∑ j, ‖(h2 i j).toLp _‖) +
      (∑ j, ∑ k, ‖(h3 i k j).toLp _‖) ≤ Q * R := by
    have hs := sum_bound _ (h2R i)
    have hd := double_bound _ (fun j k => h3R i k j)
    dsimp only [Q]
    nlinarith [h1R i]
  have hd1 i : (fun x => fderiv ℝ (firstOrder a b dirs u) x (dirs i)) =
      firstOrder a b dirs (u1 i) + firstOrder (ai i) (bi i) dirs u := by
    funext x
    have hh := derivative_firstOrder a b dirs (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs i)
    simpa only [firstOrder, Pi.add_apply, ai, bi, u1, add_assoc] using hh
  have hmp i := FirstOrderJetEstimate.contDiff_firstOrder a b dirs ha hb (hu1 i)
  have hcp i := FirstOrderJetEstimate.contDiff_firstOrder (ai i) (bi i) dirs (hai i) (hbi i) hu
  have hd2 i j : (fun x => fderiv ℝ
      (fun y => fderiv ℝ (firstOrder a b dirs u) y (dirs i)) x (dirs j)) =
      (fun x => fderiv ℝ (firstOrder a b dirs (u1 i)) x (dirs j)) +
      (fun x => fderiv ℝ (firstOrder (ai i) (bi i) dirs u) x (dirs j)) := by
    funext x
    rw [hd1 i, fderiv_add ((hmp i).differentiable (by simp) x)
      ((hcp i).differentiable (by simp) x)]
    rfl
  have hp2 i j : MemLp
      (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs u) y (dirs i)) x (dirs j)) 2 volume := by
    rw [hd2]
    exact (pm1 i j).add (pc1 i j)
  refine ⟨hp2, ?_⟩
  intro i j
  have hn := norm_add_toLp (hp2 i j) (pm1 i j) (pc1 i j) (hd2 i j)
  have hm := (hm1 i j).trans (mul_le_mul_of_nonneg_left (hjet1 i) hB)
  have hc := (hc1 i j).trans (mul_le_mul_of_nonneg_left hjets (hD i))
  have hc' := mul_le_mul_of_nonneg_right (hDT i) (mul_nonneg hQ hR)
  calc
    _ ≤ B * (Q*R) + T * (Q*R) := hn.trans (add_le_add hm (hc.trans hc'))
    _ = _ := by ring

end IndexTheory.Index.EuclideanH3Upper

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.H3JetNorm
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

private theorem smooth_H2_norm_le_H1_add_secondJets
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖HermitianSectionH2.smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb s‖ ≤
      ‖HermitianSectionH1.smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb s‖ +
        ∑ ji, ‖(HermitianSectionH2.graphMap I g ρ a b ha hb s).snd ji‖ := by
  have hsq := HermitianSectionH2.smoothEmbeddingH2_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ ji, ‖(HermitianSectionH2.graphMap I g ρ a b ha hb s).snd ji‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsumsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun ji _ => norm_nonneg ((HermitianSectionH2.graphMap I g ρ a b ha hb s).snd ji))
  have hN := norm_nonneg (HermitianSectionH1.smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb s)
  nlinarith [norm_nonneg (HermitianSectionH2.smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb s),mul_nonneg hN hsum]

private theorem thirdJet_coordinate_norm_le_H3
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    ‖HermitianSectionH3.thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) (toSection I _ s)‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  change ‖(HermitianSectionH3.graphMap I g ρ a b ha hb s).snd (j,i,k,l)‖ ≤
    ‖HermitianSectionH3.graphMap I g ρ a b ha hb s‖
  exact (PiLp.norm_apply_le _ (j,i,k,l)).trans (WithLp.norm_snd_le _ _)

end IndexTheory.Index.H3JetNorm



noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H3Dirac4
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
/-- Every defining ordered second output jet has a uniform bound by the literal
H3 norm. The actual cutoff Clifford correction is controlled on H2. -/
theorem exists_positive_output_secondJet_H3_bound (j : J)
    (i k : Fin (Module.finrank ℝ E4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (dirs i) (dirs k)
        (toSection I (riemannianVolumeMeasure I M g) (positiveTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ := by
  classical
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) (a j) (b j) (fun x => ρ j x) (ha j) (hb j)
  rcases houter with ⟨η,hη,hηa,hηb,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors := fun l =>
    extendedPositiveCoefficient A g q (a j) (b j) hK hKd (some l)
  let bc : EuStd → positiveSpinors →L[ℝ] negativeSpinors :=
    extendedPositiveCoefficient A g q (a j) (b j) hK hKd none
  have hac (l : Fin (Module.finrank ℝ E4)) :=
    extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKd (some l)
  have hbc := extendedPositiveCoefficient_properties A g q R (a j) (b j) hK hKd none
  have hEuclidean := EuclideanH3Upper.exists_firstOrder_second_output_bound ac bc
    (fun l => (hac l).1) (fun l => (hac l).2.1) hbc.1 hbc.2.1
  obtain ⟨B,hB,hbound⟩ := hEuclidean
  have hSymbol := ZeroOrderH2Four.exists_uniform_cutoffSymbolSmooth_H2_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  obtain ⟨S,hS,hSp,hSn⟩ := hSymbol
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hCorrection := H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
    (C := C) g q hm hq ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i) (dirs k)
  obtain ⟨D,hD,hDp,hDn⟩ := hCorrection
  refine ⟨B+D*S,add_nonneg hB (mul_nonneg hD hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : NegativeSmoothL2 C g := positiveCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → negativeSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖
  have hN : ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ N :=
    HermitianSectionH3.toH2_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
  have hN1 := (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans hN
  have hψ := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h1 (l : Fin (Module.finrank ℝ E4)) := chartCoordinates_fderiv_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l)
  have h2 (l m : Fin (Module.finrank ℝ E4)) := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m)
  have h3 (l m n : Fin (Module.finrank ℝ E4)) := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n)
  have h0N : ‖h0.toLp ψ‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN1
  have h1N l : ‖(h1 l).toLp _‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,some l)).trans hN1
  have h2N l m : ‖(h2 l m).toLp _‖ ≤ N :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hb s j l m).trans hN
  have h3N l m n : ‖(h3 l m n).toLp _‖ ≤ N :=
    H3JetNorm.thirdJet_coordinate_norm_le_H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s j l m n
  have hPEval := hbound ψ hψ h0 h1 h2 h3 N (norm_nonneg _) h0N h1N h2N h3N
  obtain ⟨hp2,hp2bound⟩ := hPEval
  have he2 := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    hη hηa hηb (toSection I μ e) (dirs i) (dirs k)
  have heN : ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb e‖ ≤ S*N :=
    (hSp s).trans (mul_le_mul_of_nonneg_left hN hS)
  have he2N : ‖he2.toLp _‖ ≤ (D*S)*N :=
    (hDn e).trans ((mul_le_mul_of_nonneg_left heN hD).trans_eq (mul_assoc D S N).symm)
  have hraw := DiracCoordinateDifference4.positive_cutoff_output_coordinates g q hm hq A R
    (a j) (b j) (ρ j) (ha j) (hb j) hK hKd (Subset.refl _) η he s
  have hPsm := FirstOrderJetEstimate.contDiff_firstOrder ac bc dirs (fun l => (hac l).1) hbc.1 hψ
  have hesm := chartCoordinates_contDiff I (a j) (b j) hη hηa hηb (toSection I μ e)
  have hraw1 : (fun y => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (positiveTestOperator A g q hm R s))) y (dirs i)) =
      (fun y => fderiv ℝ Pψ y (dirs i)) - (fun y => fderiv ℝ eψ y (dirs i)) := by
    funext y
    rw [hraw, fderiv_sub (hPsm.differentiable (by simp) y) (hesm.differentiable (by simp) y)]
    rfl
  have hP1 : ContDiff ℝ ∞ (fun y => fderiv ℝ Pψ y (dirs i)) :=
    (hPsm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he1 : ContDiff ℝ ∞ (fun y => fderiv ℝ eψ y (dirs i)) :=
    (hesm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw2 : (fun y => fderiv ℝ (fun z => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (positiveTestOperator A g q hm R s))) z (dirs i)) y (dirs k)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ Pψ z (dirs i)) y (dirs k)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ eψ z (dirs i)) y (dirs k)) := by
    funext y
    rw [hraw1, fderiv_sub (hP1.differentiable (by simp) y) (he1.differentiable (by simp) y)]
    rfl
  have hy2 := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (positiveTestOperator A g q hm R s)) (dirs i) (dirs k)
  have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy2 (hp2 i k) he2 hraw2
  exact hh.trans ((add_le_add (hp2bound i k) he2N).trans_eq (add_mul B (D*S) N).symm)


include hq in
/-- Every defining ordered second output jet has a uniform bound by the literal
H3 norm. The actual cutoff Clifford correction is controlled on H2. -/
theorem exists_negative_output_secondJet_H3_bound (j : J)
    (i k : Fin (Module.finrank ℝ E4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (dirs i) (dirs k)
        (toSection I (riemannianVolumeMeasure I M g) (negativeTestOperator A g q hm R s))‖ ≤
          B * ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ := by
  classical
  have houter := ChartCutoffCompatibility4.exists_outer_cutoff_chart_region
    (I := I) (C := C) (a j) (b j) (fun x => ρ j x) (ha j) (hb j)
  rcases houter with ⟨η,hη,hηa,hηb,he,hK,Ω,hΩ,hKΩ,hΩd,heΩ⟩
  have hKd := hKΩ.trans hΩd
  let ac : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors := fun l =>
    extendedNegativeCoefficient A g q (a j) (b j) hK hKd (some l)
  let bc : EuStd → negativeSpinors →L[ℝ] positiveSpinors :=
    extendedNegativeCoefficient A g q (a j) (b j) hK hKd none
  have hac (l : Fin (Module.finrank ℝ E4)) :=
    extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKd (some l)
  have hbc := extendedNegativeCoefficient_properties A g q R (a j) (b j) hK hKd none
  have hEuclidean := EuclideanH3Upper.exists_firstOrder_second_output_bound ac bc
    (fun l => (hac l).1) (fun l => (hac l).2.1) hbc.1 hbc.2.1
  obtain ⟨B,hB,hbound⟩ := hEuclidean
  have hSymbol := ZeroOrderH2Four.exists_uniform_cutoffSymbolSmooth_H2_bound
    g q hm hq ρ a b ha hb (ρ j).contMDiff
  obtain ⟨S,hS,hSp,hSn⟩ := hSymbol
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  have hCorrection := H2ChartDerivatives4.exists_arbitrary_cutoff_secondDerivative_le_H2
    (C := C) g q hm hq ρ a b ha hb (a j) (b j) ηm hηa hηb (dirs i) (dirs k)
  obtain ⟨D,hD,hDp,hDn⟩ := hCorrection
  refine ⟨B+D*S,add_nonneg hB (mul_nonneg hD hS),?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let ψ : EuStd → negativeSpinors := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I μ s)
  let e : PositiveSmoothL2 C g := negativeCutoffSymbolSmooth g q hm hq (ρ j).contMDiff s
  let eψ : EuStd → positiveSpinors := chartCoordinatesLinear I (a j) (b j) η (toSection I μ e)
  let Pψ : EuStd → positiveSpinors := firstOrder ac bc dirs ψ
  let N := ‖HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖
  have hN : ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ N :=
    HermitianSectionH3.toH2_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s)
  have hN1 := (H2JetNorm.smooth_oldH1_le_H2 I g ρ a b ha hb s).trans hN
  have hψ := chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h0 := chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I μ s)
  have h1 (l : Fin (Module.finrank ℝ E4)) := chartCoordinates_fderiv_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l)
  have h2 (l m : Fin (Module.finrank ℝ E4)) := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m)
  have h3 (l m n : Fin (Module.finrank ℝ E4)) := HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j) (toSection I μ s) (dirs l) (dirs m) (dirs n)
  have h0N : ‖h0.toLp ψ‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,none)).trans hN1
  have h1N l : ‖(h1 l).toLp _‖ ≤ N :=
    (HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j,some l)).trans hN1
  have h2N l m : ‖(h2 l m).toLp _‖ ≤ N :=
    (H2JetNorm.smooth_second_coordinate_le_H2 I g ρ a b ha hb s j l m).trans hN
  have h3N l m n : ‖(h3 l m n).toLp _‖ ≤ N :=
    H3JetNorm.thirdJet_coordinate_norm_le_H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s j l m n
  have hPEval := hbound ψ hψ h0 h1 h2 h3 N (norm_nonneg _) h0N h1N h2N h3N
  obtain ⟨hp2,hp2bound⟩ := hPEval
  have he2 := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    hη hηa hηb (toSection I μ e) (dirs i) (dirs k)
  have heN : ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb e‖ ≤ S*N :=
    (hSn s).trans (mul_le_mul_of_nonneg_left hN hS)
  have he2N : ‖he2.toLp _‖ ≤ (D*S)*N :=
    (hDp e).trans ((mul_le_mul_of_nonneg_left heN hD).trans_eq (mul_assoc D S N).symm)
  have hraw := DiracCoordinateDifference4.negative_cutoff_output_coordinates g q hm hq A R
    (a j) (b j) (ρ j) (ha j) (hb j) hK hKd (Subset.refl _) η he s
  have hPsm := FirstOrderJetEstimate.contDiff_firstOrder ac bc dirs (fun l => (hac l).1) hbc.1 hψ
  have hesm := chartCoordinates_contDiff I (a j) (b j) hη hηa hηb (toSection I μ e)
  have hraw1 : (fun y => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (negativeTestOperator A g q hm R s))) y (dirs i)) =
      (fun y => fderiv ℝ Pψ y (dirs i)) - (fun y => fderiv ℝ eψ y (dirs i)) := by
    funext y
    rw [hraw, fderiv_sub (hPsm.differentiable (by simp) y) (hesm.differentiable (by simp) y)]
    rfl
  have hP1 : ContDiff ℝ ∞ (fun y => fderiv ℝ Pψ y (dirs i)) :=
    (hPsm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he1 : ContDiff ℝ ∞ (fun y => fderiv ℝ eψ y (dirs i)) :=
    (hesm.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hraw2 : (fun y => fderiv ℝ (fun z => fderiv ℝ
      (chartCoordinatesLinear I (a j) (b j) (ρ j)
        (toSection I μ (negativeTestOperator A g q hm R s))) z (dirs i)) y (dirs k)) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ Pψ z (dirs i)) y (dirs k)) -
      (fun y => fderiv ℝ (fun z => fderiv ℝ eψ z (dirs i)) y (dirs k)) := by
    funext y
    rw [hraw1, fderiv_sub (hP1.differentiable (by simp) y) (he1.differentiable (by simp) y)]
    rfl
  have hy2 := HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j)
    (ρ j).contMDiff (ha j) (hb j)
    (toSection I μ (negativeTestOperator A g q hm R s)) (dirs i) (dirs k)
  have hh := LpDifferenceNorm.norm_toLp_le_of_eq_sub hy2 (hp2 i k) he2 hraw2
  exact hh.trans ((add_le_add (hp2bound i k) he2N).trans_eq (add_mul B (D*S) N).symm)


end IndexTheory.Index.Spin4.H3Dirac4
