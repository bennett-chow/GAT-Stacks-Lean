import IndexTheory.Index.ActualCoulombH1WeakClosure4
import IndexTheory.Index.CoulombCutoffEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRealH1CutoffBound4

private theorem three_energy_sum {a b c x y z A : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hA : 0≤A) (h : a^2+b^2+c^2≤A*(x^2+y^2+z^2)) :
    a+b+c ≤ 3*(A+1)*(x+y+z) := by
  have hsum : x^2+y^2+z^2≤(x+y+z)^2 := by nlinarith
  have hbig : A*(x^2+y^2+z^2)≤((A+1)*(x+y+z))^2 := by
    have hp := mul_le_mul_of_nonneg_left hsum hA
    have hterm := mul_nonneg (show 0≤A^2+A+1 by positivity) (sq_nonneg (x+y+z))
    nlinarith only [hp,hterm]
  have hn : 0≤(A+1)*(x+y+z) := by positivity
  have ha' : a≤(A+1)*(x+y+z) := by nlinarith [sq_nonneg b,sq_nonneg c]
  have hb' : b≤(A+1)*(x+y+z) := by nlinarith [sq_nonneg a,sq_nonneg c]
  have hc' : c≤(A+1)*(x+y+z) := by nlinarith [sq_nonneg a,sq_nonneg b]
  linarith

private theorem transfer_cutoff_bound {S X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : S → X) (T : S → S) (d : S → Y) (p : S → Z) (l : S → W)
    (D : X →L[ℝ] Y) (P : X →L[ℝ] Z) (L : X →L[ℝ] W)
    (hd : ∀ s, D (e s)=d s) (hp : ∀ s, P (e s)=p s) (hl : ∀ s, L (e s)=l s)
    (hLower : ∃ K : ℝ, 0<K ∧ ∀ s, ‖e s‖≤K*(‖d s‖+‖p s‖+‖l s‖))
    (hEnergy : ∃ A : ℝ, 0≤A ∧ ∀ s,
      ‖d (T s)‖^2+‖p (T s)‖^2+‖l (T s)‖^2 ≤ A*(‖d s‖^2+‖p s‖^2+‖l s‖^2)) :
    ∃ B : ℝ, 0≤B ∧ ∀ s, ‖e (T s)‖≤B*‖e s‖ := by
  obtain ⟨K,hK,hLower⟩ := hLower
  obtain ⟨A,hA,hEnergy⟩ := hEnergy
  refine ⟨K*(3*(A+1))*(‖D‖+‖P‖+‖L‖),by positivity,?_⟩
  intro s
  have hsum := three_energy_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA (hEnergy s)
  have hδ : ‖d s‖ ≤ ‖D‖*‖e s‖ := by rw [←hd]; exact D.le_opNorm _
  have hP : ‖p s‖ ≤ ‖P‖*‖e s‖ := by rw [←hp]; exact P.le_opNorm _
  have hL : ‖l s‖ ≤ ‖L‖*‖e s‖ := by rw [←hl]; exact L.le_opNorm _
  calc
    _ ≤ K*(‖d (T s)‖+‖p (T s)‖+‖l (T s)‖) := hLower (T s)
    _ ≤ K*(3*(A+1)*(‖d s‖+‖p s‖+‖l s‖)) := mul_le_mul_of_nonneg_left hsum hK.le
    _ ≤ K*(3*(A+1)*((‖D‖+‖P‖+‖L‖)*‖e s‖)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hδ,hP,hL]
    _ = _ := by ring

open ActualCoulombH1WeakClosure4
open DPlusOnOriginalH1 ActualCoulombH1LowerBound4 CoulombCutoffEnergy4
open FullExteriorH1StokesClosure4 ActualCoulombH1Kernel4 ActualExteriorSquarePrimitive4
open FullExteriorOnOriginalH1 PhysicalHodgeStarL2 DPlusOnOriginalH1 MetricTwoFormRange4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory FullExteriorChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


open MetricCotangentH1Real MetricCotangentL2Real MetricCotangentCodifferentialH1
  FullExteriorH1Upper4 FullExteriorFrame4
variable {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _

include C q hm hq in
/-- Smooth scalar multiplication is bounded in the literal original real H1
norm. The bound uses the proved physical cutoff commutator energy and genuine
first-order lower/upper estimates; no zero-kernel or Hodge assumption enters. -/
theorem exists_actual_real_H1_cutoff_bound (ρ : C^∞⟮I,M;ℝ⟯) :
    ∃ B : ℝ, 0≤B ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖realSmoothH1 Q σ a b ha hb (ρ • α)‖ ≤ B * ‖realSmoothH1 Q σ a b ha hb α‖ := by
  exact transfer_cutoff_bound (realSmoothH1 Q σ a b ha hb) (fun α => ρ • α)
    (smoothDeltaL2 Q)
    (fun α => smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α))
    (realSmoothEmbedding Q)
    (delta1 Q σ a b ha hb) (dPlus1 C g q hm hq Q σ a b ha hb)
    (MetricCotangentH1Real.realInclusion Q σ a b ha hb)
    (delta1_smooth Q σ a b ha hb) (dPlus1_smooth C g q hm hq Q σ a b ha hb)
    (realInclusion_smooth Q σ a b ha hb)
    (exists_actual_original_H1_lower_bound C g q hm hq Q σ a b ha hb)
    (exists_physical_cutoff_energy_bound C g q hm hq Q ρ)
end IndexTheory.Index.ActualRealH1CutoffBound4
#print axioms IndexTheory.Index.ActualRealH1CutoffBound4.exists_actual_real_H1_cutoff_bound
#lint- only unusedArguments simpNF synTaut
