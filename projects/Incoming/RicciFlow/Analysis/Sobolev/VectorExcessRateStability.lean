/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorRadialLipschitz
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import RicciFlow.Analysis.Sobolev.VectorAdjointForm

/-! # Quantitative stability of the original positive-excess curvature correction -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

open ScalarComparison in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

open ScalarComparison in
private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g) (X : Core (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    physicalNorm g (F (compactTangentTensorEquiv g X)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  rw [hF, physicalNorm_oneL2]
  apply (coreNormL2_ae g α).trans
  filter_upwards with x
  change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
  rw [hα]
  change Real.sqrt (g.inner x (X.val x) (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
  rw [sharp_flat]


open ScalarComparison in
private lemma physical_duality (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → ScalarL2 g) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (hF : ∀ X : Core (I := I) (M := M),
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    ∀ u, N u = physicalNorm g (F u) := by
  have he : N = (physicalNorm g) ∘ F := by
    apply (denseRange_compactTangentTensorL2 g).equalizer hN.continuous
      ((physicalNorm_lipschitz g).continuous.comp F.continuous)
    funext X
    obtain ⟨α, hα, hc⟩ := hF X
    have hn := hNc (compactTangentTensorEquiv g X)
    simp only [compactTangentTensorEquiv_apply] at hn
    erw [reconstructVectorField_vectorCoreToTensor] at hn
    exact Lp.ext (hn.trans (flat_norm_ae g F X α hα hc).symm)
  exact fun u => congrFun he u


private lemma positive_admissible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u k : Lp ℝ 2 μ) (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hk : ∀ᵐ x ∂μ, 0 ≤ k x) :
    ∀ᵐ x ∂μ, 0 ≤ Lp.posPart (u - k) x ∧ Lp.posPart (u - k) x ≤ u x := by
  filter_upwards [Lp.coeFn_posPart (u - k), Lp.coeFn_sub u k, hu, hk] with x hp hs hx hkx
  rw [hp, hs, Pi.sub_apply]
  exact ⟨le_max_right _ _, max_le (sub_le_self _ hkx) hx⟩

private lemma positive_dist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u v k l : Lp ℝ 2 μ) :
    dist (Lp.posPart (u - k)) (Lp.posPart (v - l)) ≤ dist u v + dist k l := by
  have hp : ‖Lp.posPart (u - k) - Lp.posPart (v - l)‖ ≤ ‖(u - k) - (v - l)‖ := by
    simpa only [Lp.posPart, NNReal.coe_one, one_mul] using
      Lp.lipschitzWith_pos_part.norm_compLp_sub_le (by simp) (u - k) (v - l)
  simp only [dist_eq_norm]
  apply hp.trans
  have he : (u - k) - (v - l) = (u - v) - (k - l) := by abel
  rw [he]
  exact norm_sub_le _ _

private lemma bilinear_difference {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] X →L[ℝ] ℝ) {K : ℝ}
    (hF : ∀ u v, |F u v| ≤ K * ‖u‖ * ‖v‖) (u v w z : X) :
    |F u w - F v z| ≤ K * (‖u - v‖ * ‖w‖ + ‖v‖ * ‖w - z‖) := by
  have he : F u w - F v z = F (u - v) w + F v (w - z) := by simp
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (hF _ _) (hF _ _)).trans_eq (by ring))

/-- The actual excess curvature correction is locally Lipschitz in physical L2 inputs. -/
theorem vector_positiveExcess_curvature_dist_le
    (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hSc : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (u v w z : TensorL2 1 0 g) (k l : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ k x)
    (hl : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ l x)
    (hw : N w = Lp.posPart (N u - k) ∧
      ⟪u, w⟫_ℝ = ⟪N u, Lp.posPart (N u - k)⟫_ℝ)
    (hz : N z = Lp.posPart (N v - l) ∧
      ⟪v, z⟫_ℝ = ⟪N v, Lp.posPart (N v - l)⟫_ℝ) :
    |(-2 * vectorL2RicciForm g hR u w - vectorL2ScalarForm g hSc w w) -
      (-2 * vectorL2RicciForm g hR v z - vectorL2ScalarForm g hSc z z)| ≤
      (2 * KR + KS) * (‖u‖ + ‖v‖) * (3 * dist u v + dist k l) := by
  obtain ⟨F, _F₁, hc, _hcomm, _hgrad⟩ := exists_vector_covector_metric_duality g
  have hFc (X : Core (I := I) (M := M)) :
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (ScalarComparison.baseCore g) α := by
    obtain ⟨α, hα, hf, _⟩ := hc X
    exact ⟨α, hα, hf⟩
  have hn := physical_duality g N hN hNc F hFc
  have hnn (a : TensorL2 1 0 g) : ‖N a‖ = ‖a‖ := by
    rw [hn, ScalarComparison.physicalNorm_norm, F.norm_map]
  have hnp (a : TensorL2 1 0 g) : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ N a x := by
    rw [hn]
    exact ScalarComparison.physicalNorm_nonneg g (F a)
  have hb := positive_admissible (N u) k (hnp u) hk
  have hd := positive_admissible (N v) l (hnp v) hl
  have hdist := ScalarComparison.aligned_dist_le g
    (u := F u) (v := F v) (w := F w) (z := F z)
    (by simpa only [← hn] using hb) (by simpa only [← hn] using hd)
    (by
      constructor
      · simpa only [← hn] using hw.1
      · simpa only [← hn, F.inner_map_map] using hw.2)
    (by
      constructor
      · simpa only [← hn] using hz.1
      · simpa only [← hn, F.inner_map_map] using hz.2)
  simp only [F.isometry.dist_eq] at hdist
  have hNdist : dist (N u) (N v) ≤ dist u v := by
    simpa only [NNReal.coe_one, one_mul] using hN.dist_le_mul u v
  let d := 3 * dist u v + dist k l
  have hwd : ‖w - z‖ ≤ d := by
    have hbc := (positive_dist (N u) (N v) k l).trans (add_le_add hNdist le_rfl)
    rw [dist_eq_norm w z] at hdist
    dsimp only [d]
    linarith only [hdist, hbc]
  have hwn : ‖w‖ ≤ ‖u‖ := by
    rw [← hnn w, ← hnn u, hw.1]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hb, hnp u] with x hx hnux
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hnux] using hx.2
  have hzn : ‖z‖ ≤ ‖v‖ := by
    rw [← hnn z, ← hnn v, hz.1]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hd, hnp v] with x hx hnvx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hnvx] using hx.2
  have hduv : ‖u - v‖ ≤ d := by
    dsimp only [d]
    rw [dist_eq_norm u v]
    linarith [norm_nonneg (u - v), dist_nonneg (x := k) (y := l)]
  have hRd : |vectorL2RicciForm g hR u w - vectorL2RicciForm g hR v z| ≤
      KR * (‖u‖ + ‖v‖) * d := by
    calc
      _ ≤ KR * (‖u - v‖ * ‖w‖ + ‖v‖ * ‖w - z‖) :=
        bilinear_difference _ (vectorL2RicciForm_bound g hR) u v w z
      _ ≤ KR * (d * ‖u‖ + ‖v‖ * d) := by gcongr
      _ = _ := by ring
  have hSd : |vectorL2ScalarForm g hSc w w - vectorL2ScalarForm g hSc z z| ≤
      KS * (‖u‖ + ‖v‖) * d := by
    calc
      _ ≤ KS * (‖w - z‖ * ‖w‖ + ‖z‖ * ‖w - z‖) :=
        bilinear_difference _ (vectorL2ScalarForm_bound g hSc) w z w z
      _ ≤ KS * (d * ‖u‖ + ‖v‖ * d) := by gcongr
      _ = _ := by ring
  have he : (-2 * vectorL2RicciForm g hR u w - vectorL2ScalarForm g hSc w w) -
      (-2 * vectorL2RicciForm g hR v z - vectorL2ScalarForm g hSc z z) =
      -2 * (vectorL2RicciForm g hR u w - vectorL2RicciForm g hR v z) -
        (vectorL2ScalarForm g hSc w w - vectorL2ScalarForm g hSc z z) := by ring
  rw [he]
  have hh := abs_sub (-2 * (vectorL2RicciForm g hR u w - vectorL2RicciForm g hR v z))
    (vectorL2ScalarForm g hSc w w - vectorL2ScalarForm g hSc z z)
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  change _ ≤ (2 * KR + KS) * (‖u‖ + ‖v‖) * d
  nlinarith only [hh, hRd, hSd]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
