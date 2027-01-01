import IndexTheory.Index.HermitianSectionScalarMultiplier
import IndexTheory.Index.SpinorDiracVariationCompact4
import IndexTheory.Index.SpinorCliffordCurrent4

/-!
# Actual smooth cutoff localization of the original weak Dirac graphs

The correction is the genuine Clifford action of dχ, constructed as a bounded
map on the original L2 spaces. The weak product rule is derived by testing with
χφ and the proved skew-adjoint Clifford pairing, without weak regularity.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.WeakLocalization4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianScalarMultiplier WeakDirac4
open VariationWeitzenbock4 VariationCompact4 CliffordCurrent4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)

/-- The actual differential of the supplied cutoff as a smooth cotangent section. -/
def cutoffDifferential : SmoothRealOneForm (I := I) (M := M) :=
  ⟨mvfderiv I χ, fun x => BundleConnectionSmooth4.contMDiffAt_mvfderiv_hom (hχ x)⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual smooth Clifford action of the cutoff differential. -/
def positiveCutoffSymbolSmooth : PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g :=
  (-2 * Complex.I) • positiveVariationSmooth g q hm hq (cutoffDifferential hχ)

set_option backward.isDefEq.respectTransparency false in
theorem positiveCutoffSymbolSmooth_apply (s : PositiveSmoothL2 C g) (x : M) :
    toSection I (riemannianVolumeMeasure I M g) (positiveCutoffSymbolSmooth g q hm hq hχ s) x =
      bundleSymbolPlus (C := C) g q x (mvfderiv I χ x)
        (toSection I (riemannianVolumeMeasure I M g) s x) := by
  change (-2 * Complex.I) • toSection I (riemannianVolumeMeasure I M g)
    (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s) x = _
  rw [positiveVariationSmooth_apply, smul_smul]
  have hfac : (-2 * Complex.I) * (Complex.I / 2) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hfac, one_smul]
  rfl

/-- Bounded cutoff symbol on the SAME original completed chiral spaces. -/
def positiveCutoffSymbolL2 : PositiveL2Space C g →L[ℂ] NegativeL2Space C g :=
  (-2 * Complex.I) • positiveVariationL2 g q hm hq (cutoffDifferential hχ)

@[simp] theorem positiveCutoffSymbolL2_smooth (s : PositiveSmoothL2 C g) :
    positiveCutoffSymbolL2 g q hm hq hχ (positiveSmoothEmbedding C g s) =
      negativeSmoothEmbedding C g (positiveCutoffSymbolSmooth g q hm hq hχ s) := by
  simp only [positiveCutoffSymbolL2, smul_apply,
    positiveVariationL2_smooth, positiveCutoffSymbolSmooth, LinearMap.smul_apply, map_smul]

/-- Actual smooth Clifford action of the cutoff differential. -/
def negativeCutoffSymbolSmooth : NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g :=
  (-2 * Complex.I) • negativeVariationSmooth g q hm hq (cutoffDifferential hχ)

set_option backward.isDefEq.respectTransparency false in
theorem negativeCutoffSymbolSmooth_apply (s : NegativeSmoothL2 C g) (x : M) :
    toSection I (riemannianVolumeMeasure I M g) (negativeCutoffSymbolSmooth g q hm hq hχ s) x =
      bundleSymbolMinus (C := C) g q x (mvfderiv I χ x)
        (toSection I (riemannianVolumeMeasure I M g) s x) := by
  change (-2 * Complex.I) • toSection I (riemannianVolumeMeasure I M g)
    (negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s) x = _
  rw [negativeVariationSmooth_apply, smul_smul]
  have hfac : (-2 * Complex.I) * (Complex.I / 2) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hfac, one_smul]
  rfl

/-- Bounded cutoff symbol on the SAME original completed chiral spaces. -/
def negativeCutoffSymbolL2 : NegativeL2Space C g →L[ℂ] PositiveL2Space C g :=
  (-2 * Complex.I) • negativeVariationL2 g q hm hq (cutoffDifferential hχ)

@[simp] theorem negativeCutoffSymbolL2_smooth (s : NegativeSmoothL2 C g) :
    negativeCutoffSymbolL2 g q hm hq hχ (negativeSmoothEmbedding C g s) =
      positiveSmoothEmbedding C g (negativeCutoffSymbolSmooth g q hm hq hχ s) := by
  simp only [negativeCutoffSymbolL2, smul_apply,
    negativeVariationL2_smooth, negativeCutoffSymbolSmooth, LinearMap.smul_apply, map_smul]


/-- Skew-adjointness of the actual smooth Clifford correction, from the fiber law. -/
theorem inner_positiveCutoffSymbolSmooth (s : PositiveSmoothL2 C g) (t : NegativeSmoothL2 C g) :
    inner ℂ (positiveCutoffSymbolSmooth g q hm hq hχ s) t =
      -inner ℂ s (negativeCutoffSymbolSmooth g q hm hq hχ t) := by
  change (∫ x, inner ℂ (toSection I (riemannianVolumeMeasure I M g)
    (positiveCutoffSymbolSmooth g q hm hq hχ s) x) (toSection I (riemannianVolumeMeasure I M g) t x)
    ∂riemannianVolumeMeasure I M g) =
    -(∫ x, inner ℂ (toSection I (riemannianVolumeMeasure I M g) s x)
      (toSection I (riemannianVolumeMeasure I M g) (negativeCutoffSymbolSmooth g q hm hq hχ t) x)
      ∂riemannianVolumeMeasure I M g)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [positiveCutoffSymbolSmooth_apply, negativeCutoffSymbolSmooth_apply]
  exact chiralSymbolPlus_inner _ _ _

/-- The genuine Clifford correction has the required cross-chiral adjoint on L2. -/
theorem inner_positiveCutoffSymbolL2 (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (positiveCutoffSymbolL2 g q hm hq hχ u) v =
      -inner ℂ u (negativeCutoffSymbolL2 g q hm hq hχ v) := by
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq ((positiveCutoffSymbolL2 g q hm hq hχ).continuous.inner continuous_const)
      (continuous_id.inner continuous_const).neg)
  intro s
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (negativeCutoffSymbolL2 g q hm hq hχ).continuous).neg)
  intro t
  simp only [id_eq, Pi.neg_apply, positiveCutoffSymbolL2_smooth, negativeCutoffSymbolL2_smooth,
    (positiveSmoothEmbedding C g).inner_map_map, (negativeSmoothEmbedding C g).inner_map_map]
  exact inner_positiveCutoffSymbolSmooth g q hm hq hχ s t

/-- Skew-adjointness of the actual smooth Clifford correction, from the fiber law. -/
theorem inner_negativeCutoffSymbolSmooth (s : NegativeSmoothL2 C g) (t : PositiveSmoothL2 C g) :
    inner ℂ (negativeCutoffSymbolSmooth g q hm hq hχ s) t =
      -inner ℂ s (positiveCutoffSymbolSmooth g q hm hq hχ t) := by
  change (∫ x, inner ℂ (toSection I (riemannianVolumeMeasure I M g)
    (negativeCutoffSymbolSmooth g q hm hq hχ s) x) (toSection I (riemannianVolumeMeasure I M g) t x)
    ∂riemannianVolumeMeasure I M g) =
    -(∫ x, inner ℂ (toSection I (riemannianVolumeMeasure I M g) s x)
      (toSection I (riemannianVolumeMeasure I M g) (positiveCutoffSymbolSmooth g q hm hq hχ t) x)
      ∂riemannianVolumeMeasure I M g)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [negativeCutoffSymbolSmooth_apply, positiveCutoffSymbolSmooth_apply]
  exact chiralSymbolMinus_inner _ _ _

/-- The genuine Clifford correction has the required cross-chiral adjoint on L2. -/
theorem inner_negativeCutoffSymbolL2 (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    inner ℂ (negativeCutoffSymbolL2 g q hm hq hχ u) v =
      -inner ℂ u (positiveCutoffSymbolL2 g q hm hq hχ v) := by
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq ((negativeCutoffSymbolL2 g q hm hq hχ).continuous.inner continuous_const)
      (continuous_id.inner continuous_const).neg)
  intro s
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (positiveCutoffSymbolL2 g q hm hq hχ).continuous).neg)
  intro t
  simp only [id_eq, Pi.neg_apply, negativeCutoffSymbolL2_smooth, positiveCutoffSymbolL2_smooth,
    (negativeSmoothEmbedding C g).inner_map_map, (positiveSmoothEmbedding C g).inner_map_map]
  exact inner_negativeCutoffSymbolSmooth g q hm hq hχ s t


variable (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth product rule, expressed on the original smooth L2 carriers. -/
theorem positiveTestOperator_cutoff (s : PositiveSmoothL2 C g) :
    positiveTestOperator A g q hm R (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) =
      smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator A g q hm R s) +
        positiveCutoffSymbolSmooth g q hm hq hχ s := by
  apply ContMDiffSection.ext
  intro x
  have h := smoothBundleDiracPlus_real_commutator A g q hm R
    (toSection I (riemannianVolumeMeasure I M g) s) hχ x
  change toSection I (riemannianVolumeMeasure I M g)
    (positiveTestOperator A g q hm R (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) x =
    toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveTestOperator A g q hm R s)) x +
    toSection I (riemannianVolumeMeasure I M g) (positiveCutoffSymbolSmooth g q hm hq hχ s) x
  rw [smoothMultiplier_apply, positiveCutoffSymbolSmooth_apply]
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth product rule, expressed on the original smooth L2 carriers. -/
theorem negativeTestOperator_cutoff (s : NegativeSmoothL2 C g) :
    negativeTestOperator A g q hm R (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) =
      smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator A g q hm R s) +
        negativeCutoffSymbolSmooth g q hm hq hχ s := by
  apply ContMDiffSection.ext
  intro x
  have h := smoothBundleDiracMinus_real_commutator A g q hm R
    (toSection I (riemannianVolumeMeasure I M g) s) hχ x
  change toSection I (riemannianVolumeMeasure I M g)
    (negativeTestOperator A g q hm R (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) x =
    toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeTestOperator A g q hm R s)) x +
    toSection I (riemannianVolumeMeasure I M g) (negativeCutoffSymbolSmooth g q hm hq hχ s) x
  rw [smoothMultiplier_apply, negativeCutoffSymbolSmooth_apply]
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)


/-- Localization of the ORIGINAL closed transpose graph with its genuine
bounded Clifford correction; no weak smoothness or graph-density hypothesis. -/
theorem plusTransposeGraph_cutoff (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (huv : (u,v) ∈ plusTransposeGraph A g q hm R) :
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u,
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ v +
        positiveCutoffSymbolL2 g q hm hq hχ u) ∈ plusTransposeGraph A g q hm R := by
  apply (mem_plusTransposeGraph A g q hm R _ _).mpr
  intro φ
  have hh := (mem_plusTransposeGraph A g q hm R u v).mp huv
    (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ φ)
  rw [negativeTestOperator_cutoff g q hm hq hχ A R, map_add, inner_add_left] at hh
  change inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ
        (negativeTestOperator A g q hm R φ))) u +
    inner ℂ (positiveSmoothEmbedding C g (negativeCutoffSymbolSmooth g q hm hq hχ φ)) u =
    inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ φ)) v at hh
  rw [← multiplierL2_smooth, ← multiplierL2_smooth,
    ← negativeCutoffSymbolL2_smooth, inner_negativeCutoffSymbolL2,
    inner_multiplierL2, inner_multiplierL2] at hh
  rw [inner_add_right]
  change inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g)
    (negativeTestOperator A g q hm R φ))
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
    inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g) φ)
      (multiplierL2 I (riemannianVolumeMeasure I M g) hχ v) +
    inner ℂ (negativeSmoothEmbedding C g φ) (positiveCutoffSymbolL2 g q hm hq hχ u)
  linear_combination hh

/-- Localization of the ORIGINAL closed transpose graph with its genuine
bounded Clifford correction; no weak smoothness or graph-density hypothesis. -/
theorem minusTransposeGraph_cutoff (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (huv : (u,v) ∈ minusTransposeGraph A g q hm R) :
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u,
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ v +
        negativeCutoffSymbolL2 g q hm hq hχ u) ∈ minusTransposeGraph A g q hm R := by
  apply (mem_minusTransposeGraph A g q hm R _ _).mpr
  intro φ
  have hh := (mem_minusTransposeGraph A g q hm R u v).mp huv
    (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ φ)
  rw [positiveTestOperator_cutoff g q hm hq hχ A R, map_add, inner_add_left] at hh
  change inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ
        (positiveTestOperator A g q hm R φ))) u +
    inner ℂ (negativeSmoothEmbedding C g (positiveCutoffSymbolSmooth g q hm hq hχ φ)) u =
    inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ φ)) v at hh
  rw [← multiplierL2_smooth, ← multiplierL2_smooth,
    ← positiveCutoffSymbolL2_smooth, inner_positiveCutoffSymbolL2,
    inner_multiplierL2, inner_multiplierL2] at hh
  rw [inner_add_right]
  change inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g)
    (positiveTestOperator A g q hm R φ))
    (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
    inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g) φ)
      (multiplierL2 I (riemannianVolumeMeasure I M g) hχ v) +
    inner ℂ (positiveSmoothEmbedding C g φ) (negativeCutoffSymbolL2 g q hm hq hχ u)
  linear_combination hh


/-- A finite smooth partition reconstructs the original weak graph output,
including cancellation of its actual Clifford corrections. -/
theorem plusTransposeGraph_partition_sum {J : Type*} [Fintype J]
    (ρ : J → M → ℝ) (hρ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ j))
    (hsum : ∀ x, ∑ j, ρ j x = 1)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (huv : (u,v) ∈ plusTransposeGraph A g q hm R) :
    ∑ j, (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) v +
      positiveCutoffSymbolL2 g q hm hq (hρ j) u) = v := by
  classical
  let p : J → PositiveL2Space C g × NegativeL2Space C g := fun j =>
    (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) u,
      multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) v +
        positiveCutoffSymbolL2 g q hm hq (hρ j) u)
  have hp : (∑ j, p j) ∈ plusTransposeGraph A g q hm R :=
    Submodule.sum_mem _ (fun j _ => plusTransposeGraph_cutoff g q hm hq (hρ j) A R u v huv)
  have hfirst : (∑ j, p j).1 = u := by
    rw [Prod.fst_sum]
    exact sum_multiplierL2 I (riemannianVolumeMeasure I M g) ρ hρ hsum u
  change ((∑ j, p j).1, (∑ j, p j).2) ∈ plusTransposeGraph A g q hm R at hp
  rw [hfirst] at hp
  have he := plusTransposeGraph_output_unique A g q hm R hp huv
  simpa only [Prod.snd_sum, p] using he

/-- A finite smooth partition reconstructs the original weak graph output,
including cancellation of its actual Clifford corrections. -/
theorem minusTransposeGraph_partition_sum {J : Type*} [Fintype J]
    (ρ : J → M → ℝ) (hρ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ j))
    (hsum : ∀ x, ∑ j, ρ j x = 1)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (huv : (u,v) ∈ minusTransposeGraph A g q hm R) :
    ∑ j, (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) v +
      negativeCutoffSymbolL2 g q hm hq (hρ j) u) = v := by
  classical
  let p : J → NegativeL2Space C g × PositiveL2Space C g := fun j =>
    (multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) u,
      multiplierL2 I (riemannianVolumeMeasure I M g) (hρ j) v +
        negativeCutoffSymbolL2 g q hm hq (hρ j) u)
  have hp : (∑ j, p j) ∈ minusTransposeGraph A g q hm R :=
    Submodule.sum_mem _ (fun j _ => minusTransposeGraph_cutoff g q hm hq (hρ j) A R u v huv)
  have hfirst : (∑ j, p j).1 = u := by
    rw [Prod.fst_sum]
    exact sum_multiplierL2 I (riemannianVolumeMeasure I M g) ρ hρ hsum u
  change ((∑ j, p j).1, (∑ j, p j).2) ∈ minusTransposeGraph A g q hm R at hp
  rw [hfirst] at hp
  have he := minusTransposeGraph_output_unique A g q hm R hp huv
  simpa only [Prod.snd_sum, p] using he

end IndexTheory.Index.Spin4.WeakLocalization4
