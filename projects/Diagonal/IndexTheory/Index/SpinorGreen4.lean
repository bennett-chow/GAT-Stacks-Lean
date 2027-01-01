import IndexTheory.Index.SpinorCliffordCurrent4
import IndexTheory.Index.SpinorWeakDirac4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Green identity for the original chiral spin-c Dirac operators

The actual Levi-Civita connection and constructed unitary determinant connection
satisfy the proved bundle Clifford-connection compatibility. Differentiating the
actual Clifford pairing current and taking its unaveraged metric trace yields
its divergence. The pinned Riemannian divergence theorem then gives the complex
Green identity on a compact boundaryless four-manifold, with each pairing
separately integrable in the SAME metric volume.

The original smooth-section/L2 embeddings transport this identity into the
existing closed transpose-test graphs in both chiralities. No formal adjoint,
Green identity, output smoothness, or divergence formula is supplied as an
assumption. Local coframes need only be smooth on their genuine chart domains.

This module concerns the constructed `geometricForms` connection. It does not
identify H1 with a maximal weak domain, prove weak elliptic regularity, identify
a bounded Hilbert adjoint with the opposite differential operator, or prove
Fredholmness. Compatible cocycle existence and absolute orientation calibration
remain separate geometric obligations.
-/

noncomputable section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.DiracGreen4
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open CliffordCurrent4 BundleCliffordCompatibility4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

theorem pairingCovector_metricClifford (x : M) (s : C.positiveCore.Fiber x)
    (t : C.negativeCore.Fiber x) (Y : TangentSpace I x) :
    pairingCovector C g q x s t Y = inner ℂ (metricCliffordPlus g q x Y s) t :=
  pairingCovector_eq_bundleCliffordPlus C g q x s t Y

include hmatch hq in
private theorem pairingFunction_contMDiffAt
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (Y : ∀ y : M, TangentSpace I y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => pairingCovector C g q y (s y) (t y) (Y y)) x := by
  have h := (pairingCovectorSection C g q hmatch
    (fun i a => hq i (EuclideanSpace.single a 1)) s t).contMDiff.contMDiffAt.clm_bundle_apply hY
  exact (contMDiffAt_section (F := ℂ) (E := Bundle.Trivial M ℂ) x).mp h

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem leviCivita_pairingCurrent_inner
    (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (Y : ∀ y : M, TangentSpace I y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    let J := pairingCurrentSection C g q hmatch
      (fun i a => hq i (EuclideanSpace.single a 1)) L s t
    g.inner x (LeviCivita g J x X) (Y x) =
      L (mvfderiv I (fun y => pairingCovector C g q y (s y) (t y) (Y y)) x X -
        pairingCovector C g q x (s x) (t x) (LeviCivita g Y x X)) := by
  dsimp only
  let J := pairingCurrentSection C g q hmatch
    (fun i a => hq i (EuclideanSpace.single a 1)) L s t
  have hm := LeviCivita_isMetricCompatible g
    (Y := J) (Z := Y) J.mdifferentiableAt (hY.mdifferentiableAt (by simp)) (mem_univ x) X
  change mvfderiv I (fun y => g.inner y (J y) (Y y)) x X =
    g.inner x (LeviCivita g J x X) (Y x) + g.inner x (J x) (LeviCivita g Y x X) at hm
  have he : (fun y => g.inner y (J y) (Y y)) =
      fun y => L (pairingCovector C g q y (s y) (t y) (Y y)) := by
    funext y
    exact pairingCurrentSection_inner C g q hmatch _ L s t y (Y y)
  rw [he, GreenSpinor4.mvfderiv_complex_clm L
    ((pairingFunction_contMDiffAt g q hmatch hq s t Y x hY).mdifferentiableAt (by simp)) X] at hm
  have hJ := pairingCurrentSection_inner C g q hmatch
    (fun i a => hq i (EuclideanSpace.single a 1)) L s t x (LeviCivita g Y x X)
  change g.inner x (J x) (LeviCivita g Y x X) = _ at hJ
  rw [hJ] at hm
  rw [map_sub]
  linarith

set_option backward.isDefEq.respectTransparency false in
theorem mvfderiv_pairingCovector
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (Y : ∀ y : M, TangentSpace I y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    mvfderiv I (fun y => pairingCovector C g q y (s y) (t y) (Y y)) x X =
      pairingCovector C g q x (s x) (t x) (LeviCivita g Y x X) +
        inner ℂ (metricCliffordPlus g q x (Y x) (A.positiveCovariantDerivative s x X)) (t x) +
        inner ℂ (metricCliffordPlus g q x (Y x) (s x)) (A.negativeCovariantDerivative t x X) := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have he : (fun y => pairingCovector C g q y (s y) (t y) (Y y)) =
      fun y => inner ℂ (metricCliffordPlus g q y (Y y) (s y)) (t y) :=
    funext fun y => pairingCovector_metricClifford g q y (s y) (t y) (Y y)
  rw [he, A.negativeCovariantDerivative_metric
    ((contMDiffAt_metricCliffordPlus g q hmatch hq Y s x hY (s.contMDiff x)).mdifferentiableAt (by simp)) t.mdifferentiableAt X,
    geometricCovariantDerivative_cliffordPlus_at g q hmatch hq Y s x hY (s.contMDiff x) X,
    inner_add_left, pairingCovector_metricClifford]

set_option backward.isDefEq.respectTransparency false in
theorem leviCivita_pairingCurrent_clifford
    (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (Y : ∀ y : M, TangentSpace I y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let J := pairingCurrentSection C g q hmatch
      (fun i a => hq i (EuclideanSpace.single a 1)) L s t
    g.inner x (LeviCivita g J x X) (Y x) =
      L (inner ℂ (metricCliffordPlus g q x (Y x) (A.positiveCovariantDerivative s x X)) (t x) -
        inner ℂ (s x) (metricCliffordMinus g q x (Y x) (A.negativeCovariantDerivative t x X))) := by
  dsimp only
  rw [leviCivita_pairingCurrent_inner g q hmatch hq L s t Y x hY X,
    mvfderiv_pairingCovector g q hmatch hq s t Y x hY X]
  congr 1
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have hsk := bundleCliffordPlus_inner C g q x (s x)
    (A.negativeCovariantDerivative t x X) (Y x)
  change inner ℂ (metricCliffordPlus g q x (Y x) (s x))
    (A.negativeCovariantDerivative t x X) =
      -inner ℂ (s x) (metricCliffordMinus g q x (Y x) (A.negativeCovariantDerivative t x X)) at hsk
  rw [hsk]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem divergence_pairingCurrent
    (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let J := pairingCurrentSection C g q hmatch
      (fun i a => hq i (EuclideanSpace.single a 1)) L s t
    divergenceG g J x =
      L (inner ℂ (bundleDiracPlus A g q s x) (t x) -
        inner ℂ (s x) (bundleDiracMinus A g q t x)) := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let J := pairingCurrentSection C g q hmatch
    (fun i a => hq i (EuclideanSpace.single a 1)) L s t
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).map (q i x).symm
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g J
    BoundarylessManifold.isInteriorPoint, Geometry.Operator.divergence,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric,
    LinearMap.trace_eq_sum_inner _ b,
    bundleDiracPlus_coframe A g q s x (q i x), bundleDiracMinus_coframe A g q t x (q i x),
    sum_inner, inner_sum, ← Finset.sum_sub_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  change g.inner x ((q i x).symm (EuclideanSpace.single a 1))
    (LeviCivita g J x ((q i x).symm (EuclideanSpace.single a 1))) = _
  rw [g.symm]
  exact leviCivita_pairingCurrent_clifford g q hmatch hq L s t
    (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) x
    ((hq i (EuclideanSpace.single a 1)).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))
    ((q i x).symm (EuclideanSpace.single a 1))

section Closed
variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem integrable_diracPairings
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    Integrable (fun x => inner ℂ (bundleDiracPlus A g q s x) (t x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => inner ℂ (s x) (bundleDiracMinus A g q t x))
      (riemannianVolumeMeasure I M g) := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
  have hp := GreenSpinor4.contMDiff_inner_sections (smoothBundleDiracPlus A g q hmatch R s) t
  have hm := GreenSpinor4.contMDiff_inner_sections s (smoothBundleDiracMinus A g q hmatch R t)
  constructor
  · exact hp.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option backward.isDefEq.respectTransparency false in
theorem integral_bundleDiracPlus_pairing
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    (∫ x, inner ℂ (bundleDiracPlus A g q s x) (t x) ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner ℂ (s x) (bundleDiracMinus A g q t x) ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let μ := riemannianVolumeMeasure I M g
  let f : M → ℂ := fun x => inner ℂ (bundleDiracPlus A g q s x) (t x) -
    inner ℂ (s x) (bundleDiracMinus A g q t x)
  obtain ⟨hp, hm⟩ := integrable_diracPairings g q hmatch hq s t
  have hf : Integrable f μ := hp.sub hm
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x ∂μ) = 0 := by
    let J := pairingCurrentSection C g q hmatch
      (fun i a => hq i (EuclideanSpace.single a 1)) L s t
    calc
      L (∫ x, f x ∂μ) = ∫ x, L (f x) ∂μ := (L.integral_comp_comm hf).symm
      _ = ∫ x, divergenceG g J x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (divergence_pairingCurrent g q hmatch hq L s t x).symm
      _ = 0 := integral_divergence_eq_zero_of_compact g J
  have hz : (∫ x, f x ∂μ) = 0 := by
    apply Complex.ext
    · exact hL Complex.reCLM
    · exact hL Complex.imCLM
  change (∫ x, inner ℂ (bundleDiracPlus A g q s x) (t x) -
    inner ℂ (s x) (bundleDiracMinus A g q t x) ∂μ) = 0 at hz
  rw [integral_sub hp hm] at hz
  exact sub_eq_zero.mp hz

set_option backward.isDefEq.respectTransparency false in
theorem smoothL2_green
    (s : PositiveSmoothL2 C g) (t : NegativeSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    inner ℂ (negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s))
      (negativeSmoothEmbedding C g t) =
    inner ℂ (positiveSmoothEmbedding C g s)
      (positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R t)) := by
  dsimp only
  rw [(negativeSmoothEmbedding C g).inner_map_map, (positiveSmoothEmbedding C g).inner_map_map]
  exact integral_bundleDiracPlus_pairing g q hmatch hq s t

set_option backward.isDefEq.respectTransparency false in
theorem smooth_mem_plusTransposeGraph (s : PositiveSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    (positiveSmoothEmbedding C g s,
      negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)) ∈
      WeakDirac4.plusTransposeGraph A g q hmatch R := by
  dsimp only
  apply (WeakDirac4.mem_plusTransposeGraph _ _ _ _ _ _ _).mpr
  intro φ
  have h := congrArg star (smoothL2_green g q hmatch hq s φ)
  simpa only [← starRingEnd_apply, inner_conj_symm] using h.symm

set_option backward.isDefEq.respectTransparency false in
theorem smooth_mem_minusTransposeGraph (t : NegativeSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    (negativeSmoothEmbedding C g t,
      positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R t)) ∈
      WeakDirac4.minusTransposeGraph A g q hmatch R := by
  dsimp only
  apply (WeakDirac4.mem_minusTransposeGraph _ _ _ _ _ _ _).mpr
  intro φ
  exact smoothL2_green g q hmatch hq φ t

end Closed
end IndexTheory.Index.Spin4.DiracGreen4
