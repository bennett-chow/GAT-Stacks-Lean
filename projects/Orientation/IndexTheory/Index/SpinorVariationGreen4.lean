import IndexTheory.Index.SpinorGreen4
import IndexTheory.Index.SpinCBundleVariationWeitzenbock4

/-!
# Green identity for smooth determinant-connection perturbations

The actual perturbation A -> A + i b changes both chiral operators by
(i/2)c(b-sharp). Its contributions to the Hermitian Green pairing cancel
pointwise, using the genuine chiral skew relation and conjugation of i/2.
The original Clifford current therefore gives the same divergence formula.

For a genuine smooth real cotangent section b, the actual perturbed operators
have smooth outputs. On the compact boundaryless manifold their pairings are
separately integrable in the original metric volume, and the proved reference
Green identity gives the perturbed identity. The original smooth/L2 carriers
and both existing closed transpose graphs are retained.

No formal adjoint, Sobolev estimate, weak regularity, maximal-domain equality,
Fredholmness or index result is assumed or proved here. The algebraic identity
allows arbitrary connection forms; the global Green results use precisely the
constructed Levi-Civita reference connection plus the genuine smooth b.
-/

noncomputable section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.VariationGreen4
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open VariationWeitzenbock4 CliffordCurrent4 BundleCliffordCompatibility4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)

set_option backward.isDefEq.respectTransparency false in
/-- Actual imaginary determinant perturbations cancel in the pointwise Green
pairing difference. No regularity or formal adjoint is assumed. -/
theorem diracPairingDifference_addImaginary (A : SpinCConnectionForms4 C)
    (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (s : ∀ x, C.positiveCore.Fiber x) (t : ∀ x, C.negativeCore.Fiber x) (x : M) :
    let A' := A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b)
    inner ℂ (bundleDiracPlus A' g q s x) (t x) -
      inner ℂ (s x) (bundleDiracMinus A' g q t x) =
    inner ℂ (bundleDiracPlus A g q s x) (t x) -
      inner ℂ (s x) (bundleDiracMinus A g q t x) := by
  dsimp only
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  rw [bundleDiracPlus_addImaginary, bundleDiracMinus_addImaginary,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have h := bundleCliffordPlus_inner C g q x (s x) (t x) (metricCovectorSharp g x (b x))
  change inner ℂ (C.bundleCliffordPlus q x (metricCovectorSharp g x (b x)) (s x)) (t x) =
    -inner ℂ (s x) (C.bundleCliffordMinus q x (metricCovectorSharp g x (b x)) (t x)) at h
  rw [h]
  simp only [map_div₀, map_ofNat, Complex.conj_I]
  ring

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The SAME geometric Clifford current yields the actual divergence formula
for every genuine smooth determinant perturbation. -/
theorem divergence_pairingCurrent_perturbed
    (b : SmoothRealOneForm (I := I) (M := M)) (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    let A := perturbedGeometricForms g q hmatch hq b
    let J := pairingCurrentSection C g q hmatch
      (fun i a => hq i (EuclideanSpace.single a 1)) L s t
    DifferentialGeometry.Integral.DivergenceTheorem.divergenceG g J x =
      L (inner ℂ (bundleDiracPlus A g q s x) (t x) -
        inner ℂ (s x) (bundleDiracMinus A g q t x)) := by
  dsimp only
  rw [perturbedGeometricForms, diracPairingDifference_addImaginary]
  exact DiracGreen4.divergence_pairingCurrent g q hmatch hq L s t x

section Closed
variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The perturbed pairings are separately integrable in the ORIGINAL metric
volume; their smoothness follows from genuine smooth b and the constructed forms. -/
theorem integrable_perturbedDiracPairings
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    let A := perturbedGeometricForms g q hmatch hq b
    Integrable (fun x => inner ℂ (bundleDiracPlus A g q s x) (t x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => inner ℂ (s x) (bundleDiracMinus A g q t x))
      (riemannianVolumeMeasure I M g) := by
  let A := perturbedGeometricForms g q hmatch hq b
  let R := perturbedGeometricForms_regularity g q hmatch hq b
  have hp := GreenSpinor4.contMDiff_inner_sections (smoothBundleDiracPlus A g q hmatch R s) t
  have hm := GreenSpinor4.contMDiff_inner_sections s (smoothBundleDiracMinus A g q hmatch R t)
  constructor
  · exact hp.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option backward.isDefEq.respectTransparency false in
/-- Actual Green identity across the full supplied smooth real-cotangent
parameter space, on the original dependent sections and the same metric volume. -/
theorem integral_perturbedBundleDiracPlus_pairing
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    let A := perturbedGeometricForms g q hmatch hq b
    (∫ x, inner ℂ (bundleDiracPlus A g q s x) (t x) ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner ℂ (s x) (bundleDiracMinus A g q t x) ∂riemannianVolumeMeasure I M g := by
  dsimp only
  obtain ⟨hp, hm⟩ := integrable_perturbedDiracPairings g q hmatch hq b s t
  obtain ⟨hpr, hmr⟩ := DiracGreen4.integrable_diracPairings g q hmatch hq s t
  dsimp only [perturbedGeometricForms] at hp hm ⊢
  have he := integral_congr_ae (μ := riemannianVolumeMeasure I M g)
    (Filter.Eventually.of_forall fun x => diracPairingDifference_addImaginary g q
      (BundleDiracComposition4.geometricForms g q hmatch hq) b s t x)
  rw [integral_sub hp hm, integral_sub hpr hmr,
    DiracGreen4.integral_bundleDiracPlus_pairing g q hmatch hq s t, sub_self] at he
  exact sub_eq_zero.mp he

set_option backward.isDefEq.respectTransparency false in
/-- The SAME completed Hermitian inner products pair the actual smooth
perturbed chiral operators as formal transposes. -/
theorem smoothL2_perturbed_green
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : PositiveSmoothL2 C g) (t : NegativeSmoothL2 C g) :
    let A := perturbedGeometricForms g q hmatch hq b
    let R := perturbedGeometricForms_regularity g q hmatch hq b
    inner ℂ (negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s))
      (negativeSmoothEmbedding C g t) =
    inner ℂ (positiveSmoothEmbedding C g s)
      (positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R t)) := by
  dsimp only
  rw [(negativeSmoothEmbedding C g).inner_map_map, (positiveSmoothEmbedding C g).inner_map_map]
  exact integral_perturbedBundleDiracPlus_pairing g q hmatch hq b s t

set_option backward.isDefEq.respectTransparency false in
/-- The original smooth positive graph lies in its actual perturbed transpose
relation; no maximal weak domain or reverse regularity is asserted. -/
theorem smooth_mem_perturbedPlusTransposeGraph
    (b : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    let A := perturbedGeometricForms g q hmatch hq b
    let R := perturbedGeometricForms_regularity g q hmatch hq b
    (positiveSmoothEmbedding C g s,
      negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)) ∈
      WeakDirac4.plusTransposeGraph A g q hmatch R := by
  dsimp only
  apply (WeakDirac4.mem_plusTransposeGraph _ _ _ _ _ _ _).mpr
  intro φ
  have h := congrArg star (smoothL2_perturbed_green g q hmatch hq b s φ)
  simpa only [← starRingEnd_apply, inner_conj_symm] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The original smooth negative graph lies in the corresponding actual
perturbed transpose relation on the same L2 completions. -/
theorem smooth_mem_perturbedMinusTransposeGraph
    (b : SmoothRealOneForm (I := I) (M := M)) (t : NegativeSmoothL2 C g) :
    let A := perturbedGeometricForms g q hmatch hq b
    let R := perturbedGeometricForms_regularity g q hmatch hq b
    (negativeSmoothEmbedding C g t,
      positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R t)) ∈
      WeakDirac4.minusTransposeGraph A g q hmatch R := by
  dsimp only
  apply (WeakDirac4.mem_minusTransposeGraph _ _ _ _ _ _ _).mpr
  intro φ
  exact smoothL2_perturbed_green g q hmatch hq b φ t

end Closed
end IndexTheory.Index.Spin4.VariationGreen4
