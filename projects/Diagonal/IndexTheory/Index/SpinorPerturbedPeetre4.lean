import IndexTheory.Index.SpinorPerturbedH1Domain4
import IndexTheory.Index.SpinorDiracPeetre4

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true

namespace IndexTheory.Index.BoundedPerturbationPeetre
/-- A bounded lower-order perturbation preserves an actual lower estimate on
unchanged domain and range carriers, with an explicit uniform constant. -/
theorem lower_bound {E L W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (J : E →L[ℂ] L) (D0 D1 : E →L[ℂ] W) (V : L →L[ℂ] W)
    (hD : D1 - D0 = V.comp J) {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ u, ‖u‖ ≤ P * (‖D0 u‖ + ‖J u‖)) (u : E) :
    ‖u‖ ≤ (P * (‖V‖ + 1)) * (‖D1 u‖ + ‖J u‖) := by
  have hd : D1 u - D0 u = V (J u) := congrArg (fun T : E →L[ℂ] W => T u) hD
  have he : D0 u = D1 u - V (J u) := by
    calc
      D0 u = D1 u - (D1 u - D0 u) := by abel
      _ = D1 u - V (J u) := by rw [hd]
  have hb : ‖D0 u‖ ≤ ‖D1 u‖ + ‖V‖ * ‖J u‖ := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add_right (V.le_opNorm _) _)
  have hs : ‖D0 u‖ + ‖J u‖ ≤ (‖V‖ + 1) * (‖D1 u‖ + ‖J u‖) := by
    nlinarith only [hb,mul_nonneg (norm_nonneg V) (norm_nonneg (D1 u))]
  exact (h u).trans ((mul_le_mul_of_nonneg_left hs hP).trans_eq (mul_assoc _ _ _).symm)
end IndexTheory.Index.BoundedPerturbationPeetre

namespace IndexTheory.Index.Spin4.PerturbedPeetre4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1Dirac4 PerturbedH1Domain4 VariationCompact4
open VariationWeitzenbock4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



/-- Both completed old-H1 Dirac realizations retain a uniform lower estimate
for EVERY fixed genuine smooth determinant perturbation. The constant is
chosen before the two actual sections; no perturbative-smallness premise. -/
theorem exists_perturbed_H1_Peetre :
    let A := perturbedGeometricForms g q hm hq β
    let R := perturbedGeometricForms_regularity g q hm hq β
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
        ‖u‖ ≤ B * (‖positiveH1Dirac C A g q hm R ρ a b ha hb u‖ +
          ‖inclusion I g ρ a b ha hb u‖)) ∧
      (∀ u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
        ‖u‖ ≤ B * (‖negativeH1Dirac C A g q hm R ρ a b ha hb u‖ +
          ‖inclusion I g ρ a b ha hb u‖)) := by
  obtain ⟨P,hp,hn⟩ := DiracPeetre4.exists_reference_H1_Peetre g q hm hq ρ a b ha hb
  let Vp := positiveVariationL2 g q hm hq β
  let Vn := negativeVariationL2 g q hm hq β
  let B : ℝ := P * (‖Vp‖ + ‖Vn‖ + 1)
  refine ⟨B,by dsimp [B]; positivity,?_,?_⟩
  · intro u
    have hh := BoundedPerturbationPeetre.lower_bound
      (inclusion I g ρ a b ha hb) _ _ Vp
      (positiveH1Dirac_difference g q hm hq β ρ a b ha hb) P.property hp u
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Vn]) P.property
  · intro u
    have hh := BoundedPerturbationPeetre.lower_bound
      (inclusion I g ρ a b ha hb) _ _ Vn
      (negativeH1Dirac_difference g q hm hq β ρ a b ha hb) P.property hn u
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Vp]) P.property

end IndexTheory.Index.Spin4.PerturbedPeetre4
