import IndexTheory.Index.SpinorConnectionH1Bound4
import IndexTheory.Index.SpinorDiracEnergy4
import IndexTheory.Index.SpinorH1Dirac4
import IndexTheory.Index.HermitianSectionRellich
import IndexTheory.Index.CompactErrorEstimate
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace IndexTheory.Index.Spin4.DiracPeetre4
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 ConnectionH1Comparison4
open ConnectionEnergy4 DiracEnergyEstimate4
theorem sqrt_energy_bound {E d n K : ℝ} (hE : E ≤ d ^ 2 + K * n ^ 2)
    (hEn : 0 ≤ E) (hd : 0 ≤ d) (hn : 0 ≤ n) (hK : 0 ≤ K) :
    n + Real.sqrt E ≤ (1 + Real.sqrt K) * (n + d) := by
  have hsqE := Real.sq_sqrt hEn
  have hsqK := Real.sq_sqrt hK
  have hposE := Real.sqrt_nonneg E
  have hposK := Real.sqrt_nonneg K
  have hprod := mul_nonneg hd (mul_nonneg hposK hn)
  have hsquare : (Real.sqrt E) ^ 2 ≤ (d + Real.sqrt K * n) ^ 2 := by
    nlinarith
  have hroot : Real.sqrt E ≤ d + Real.sqrt K * n := by
    nlinarith [mul_nonneg hposK hn]
  nlinarith [mul_nonneg hposK hd]


private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

set_option backward.isDefEq.respectTransparency false in
/-- The actual reference smooth Peetre inequalities for BOTH original H1
and L2 chiral spaces, with one geometry/partition constant before all sections. -/
theorem simultaneous_reference_smooth_Peetre
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R s)‖)) := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨K,hK,hEp,hEn⟩ := exists_geometric_dirac_energy_bound g q hmatch hq
  obtain ⟨Bp,hBp,hp⟩ := exists_positive_H1_le_energy A g q R ρ a b ha hb
  obtain ⟨Bn,hBn,hn⟩ := exists_negative_H1_le_energy A g q R ρ a b ha hb
  refine ⟨(Bp + Bn) * (1 + Real.sqrt K),
    mul_nonneg (add_nonneg hBp hBn) (add_nonneg zero_le_one (Real.sqrt_nonneg K)), ?_, ?_⟩
  · intro s
    let s₀ := toSection I μ s
    have he := hEp s
    dsimp only at he
    rw [(positiveSmoothEmbedding C g).norm_map] at he
    have hroot : ‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g s₀ ≤
        (1 + Real.sqrt K) * (‖s‖ +
          ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)‖) :=
      sqrt_energy_bound he
        (integral_nonneg (covariantEnergy_self_re_nonneg A.positiveCovariantDerivative g s₀))
        (norm_nonneg _) (norm_nonneg _) hK
    rw [(positiveSmoothEmbedding C g).norm_map]
    calc
      _ ≤ Bp * (‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g s₀) := hp s
      _ ≤ (Bp + Bn) * (‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g s₀) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBn)
          (add_nonneg (norm_nonneg _) (connectionEnergyNorm_nonneg _ _ _))
      _ ≤ (Bp + Bn) * ((1 + Real.sqrt K) * (‖s‖ +
          ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)‖)) :=
        mul_le_mul_of_nonneg_left hroot (add_nonneg hBp hBn)
      _ = _ := by ring
  · intro s
    let s₀ := toSection I μ s
    have he := hEn s
    dsimp only at he
    rw [(negativeSmoothEmbedding C g).norm_map] at he
    have hroot : ‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g s₀ ≤
        (1 + Real.sqrt K) * (‖s‖ +
          ‖positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R s)‖) :=
      sqrt_energy_bound he
        (integral_nonneg (covariantEnergy_self_re_nonneg A.negativeCovariantDerivative g s₀))
        (norm_nonneg _) (norm_nonneg _) hK
    rw [(negativeSmoothEmbedding C g).norm_map]
    calc
      _ ≤ Bn * (‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g s₀) := hn s
      _ ≤ (Bp + Bn) * (‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g s₀) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBp)
          (add_nonneg (norm_nonneg _) (connectionEnergyNorm_nonneg _ _ _))
      _ ≤ (Bp + Bn) * ((1 + Real.sqrt K) * (‖s‖ +
          ‖positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R s)‖)) :=
        mul_le_mul_of_nonneg_left hroot (add_nonneg hBp hBn)
      _ = _ := by ring

open H1Dirac4
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

set_option backward.isDefEq.respectTransparency false in
/-- A genuine common geometric lower bound on BOTH original completed H1
spaces, using the actual named maps and original L2 inclusions. -/
theorem exists_reference_H1_Peetre :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    ∃ B : ℝ≥0,
      (∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        ‖u‖ ≤ B * (‖positiveH1Dirac C A g q hmatch R ρ a b ha hb u‖ +
          ‖inclusion I g ρ a b ha hb u‖)) ∧
      (∀ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        ‖v‖ ≤ B * (‖negativeH1Dirac C A g q hmatch R ρ a b ha hb v‖ +
          ‖inclusion I g ρ a b ha hb v‖)) := by
  obtain ⟨B,hB,hp,hn⟩ := simultaneous_reference_smooth_Peetre g q hmatch hq ρ a b ha hb
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
  refine ⟨⟨B,hB⟩, ?_, ?_⟩
  · intro u
    apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
      (isClosed_le continuous_norm (continuous_const.mul
        ((positiveH1Dirac C A g q hmatch R ρ a b ha hb).continuous.norm.add
          (inclusion I g ρ a b ha hb).continuous.norm)))
    intro s
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [positiveH1Dirac_smooth, inclusion_smoothEmbedding]
    convert hp s using 1
    simp only [A, LinearIsometry.norm_map, add_comm]
    rfl
  · intro v
    apply isClosed_property (denseRange_smoothEmbeddingH1 I g ρ a b ha hb)
      (isClosed_le continuous_norm (continuous_const.mul
        ((negativeH1Dirac C A g q hmatch R ρ a b ha hb).continuous.norm.add
          (inclusion I g ρ a b ha hb).continuous.norm)))
    intro s
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [negativeH1Dirac_smooth, inclusion_smoothEmbedding]
    convert hn s using 1
    simp only [A, LinearIsometry.norm_map, add_comm]
    rfl

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
private local instance positiveH1Normed : NormedAddCommGroup
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance positiveH1Inner : InnerProductSpace ℂ
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH1Normed : NormedAddCommGroup
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance negativeH1Inner : InnerProductSpace ℂ
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

set_option backward.isDefEq.respectTransparency false in
/-- Both actual reference chiral H1 Dirac maps have closed range and finite
complex kernels. No weak regularity, finite cokernel or index formula is used. -/
theorem reference_closed_ranges_finite_kernels :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    let Dp := positiveH1Dirac C A g q hmatch R ρ a b ha hb
    let Dm := negativeH1Dirac C A g q hmatch R ρ a b ha hb
    IsClosed (Dp.range : Set (NegativeL2Space C g)) ∧
      IsClosed (Dm.range : Set (PositiveL2Space C g)) ∧
      FiniteDimensional ℂ Dp.ker ∧ FiniteDimensional ℂ Dm.ker := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
  let Dp := positiveH1Dirac C A g q hmatch R ρ a b ha hb
  let Dm := negativeH1Dirac C A g q hmatch R ρ a b ha hb
  let Jp := inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let Jm := inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hJp := HermitianSectionRellich.isCompactOperator_inclusion
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hJm := HermitianSectionRellich.isCompactOperator_inclusion
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  obtain ⟨B,hp,hn⟩ := exists_reference_H1_Peetre g q hmatch hq ρ a b ha hb
  exact ⟨isClosed_range_of_compact_error Dp Jp hJp B hp,
    isClosed_range_of_compact_error Dm Jm hJm B hn,
    finiteDimensional_ker_of_compact_error Dp Jp hJp B hp,
    finiteDimensional_ker_of_compact_error Dm Jm hJm B hn⟩

end IndexTheory.Index.Spin4.DiracPeetre4
