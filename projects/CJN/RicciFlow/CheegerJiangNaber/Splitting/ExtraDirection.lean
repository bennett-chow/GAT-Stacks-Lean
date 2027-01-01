/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.InnerProductSpace.ProjectionResidual
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianRows
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.TensorRows
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! The actual harmonic coordinate produced by a positive projection deficit.
The canonical residual retains smooth harmonicity, has the predicted actual
gradient, and costs at most 2/d in its Hessian energy. With exact averaged
normalization of the original gradients, adjoining it gives an exactly
averaged orthonormal (k+1)-tuple on the same inner ball. Pointwise gradient
improvement, small absolute Gram errors, and geometric almost splitting
remain separate steps; this is not a nonsymmetry contradiction. -/

noncomputable section
namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory WithLp Finset
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Geometry.Connection
  Tensor0SBundle Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Subtract the actual projection row and normalize its positive deficit. -/
def normalizedProjectionResidual {k : ℕ} (a : Fin k → ℝ)
    (f : M → ℝ) (v : Fin k → M → ℝ) : M → ℝ :=
  fun x => (Real.sqrt (1 - ∑ j, (a j) ^ 2))⁻¹ * (f x - ∑ j, a j * v j x)

/-- The canonical normalized projection residual is smooth and harmonic,
with its actual gradient and a quantitative Hessian energy bound. -/
theorem normalizedProjectionResidual_geometry (g : SmoothRiemannianMetric I M)
    {k : ℕ} (a : Fin k → ℝ) (f : M → ℝ) (v : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hv : ∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (v j) U)
    (hfh : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hvh : ∀ j x, x ∈ U → laplacian (LeviCivita g) g (v j) x = 0)
    (hd : 0 < 1 - ∑ j, (a j) ^ 2) :
    let q := normalizedProjectionResidual a f v
    ContMDiffOn I 𝓘(ℝ) ∞ q U ∧
    (∀ x ∈ U, laplacian (LeviCivita g) g q x = 0) ∧
    ∀ x ∈ U,
      gradFun g q x = (Real.sqrt (1 - ∑ j, (a j) ^ 2))⁻¹ •
        (gradFun g f x - ∑ j, a j • gradFun g (v j) x) ∧
      normSq0S g x 2 (hessTensorAt g q x) ≤
        (2 / (1 - ∑ j, (a j) ^ 2)) *
          (normSq0S g x 2 (hessTensorAt g f x) +
            ∑ j, normSq0S g x 2 (hessTensorAt g (v j) x)) := by
  let d := 1 - ∑ j, (a j) ^ 2
  let c : Fin (k + 1) → ℝ := Fin.cons (Real.sqrt d)⁻¹ (fun j => -(Real.sqrt d)⁻¹ * a j)
  let z : Fin (k + 1) → M → ℝ := Fin.cons f v
  have hrow : normalizedProjectionResidual a f v = fun x => ∑ j, c j * z j x := by
    funext x
    simp only [normalizedProjectionResidual, c, z, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, neg_mul, mul_assoc]
    rw [sum_neg_distrib]
    simp only [← mul_sum]
    dsimp [d]
    ring
  have hz : ∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (z j) U :=
    Fin.cases hf hv
  have hzh : ∀ j x, x ∈ U → laplacian (LeviCivita g) g (z j) x = 0 :=
    Fin.cases hfh hvh
  obtain ⟨hqs, hqh⟩ := contMDiffOn_harmonic_combination g z hU hz hzh c
  dsimp only
  refine ⟨by rwa [hrow], by rwa [hrow], ?_⟩
  intro x hx
  have hzd (j : Fin (k + 1)) : MDifferentiableAt I 𝓘(ℝ) (z j) x :=
    ((hz j).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hzc (j : Fin (k + 1)) : ContMDiffAt I 𝓘(ℝ) 2 (z j) x :=
    ((hz j).contMDiffAt (hU.mem_nhds hx)).of_le (by simp)
  let C : Matrix (Fin 1) (Fin (k + 1)) ℝ := fun _ j => c j
  have hgrad := gradFun_matrix_rows g C z hzd (0 : Fin 1)
  have hhess := hessTensorAt_matrix_rows g C z hzc (0 : Fin 1)
  have hd0 : d ≠ 0 := hd.ne'
  have hsqrt : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd.le
  have hc : (∑ j, (c j) ^ 2) ≤ 2 / d := by
    have heq : (∑ j, (c j) ^ 2) = (1 + ∑ j, (a j) ^ 2) / d := by
      simp only [c, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        mul_pow, neg_sq, inv_pow, hsqrt, ← mul_sum]
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  constructor
  · rw [hrow, hgrad]
    simp only [C, c, z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_smul, neg_smul, smul_sub]
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum]
    simp only [d, sub_eq_add_neg]
  · rw [hrow, hhess]
    have hb := (normSq0S_sum_smul_le g x c (fun j => hessTensorAt g (z j) x)).trans
      (mul_le_mul_of_nonneg_right hc (sum_nonneg fun j _ => normSq0S_nonneg g x 2 _))
    simpa only [z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hb
end CheegerJiangNaber

namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory WithLp Finset
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Geometry.Connection
  Tensor0SBundle Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Positive actual gradient projection deficit produces an explicit extra
harmonic coordinate. The enlarged tuple has exactly orthonormal averaged
Gram matrix on the inner ball, and its Hessian energy has an explicit loss.
This statement supplies no splitting-to-symmetry implication. -/
theorem normalizedProjectionResidual_averaged_frame
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M)
    {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ) {k : ℕ} (f : M → ℝ) (v : Fin k → M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g p ρ))
    (hv : ∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (v j) (riemannianBallOf g p ρ))
    (hfh : ∀ x ∈ riemannianBallOf g p ρ, laplacian (LeviCivita g) g f x = 0)
    (hvh : ∀ j x, x ∈ riemannianBallOf g p ρ → laplacian (LeviCivita g) g (v j) x = 0)
    (hfunit : (∫ x, g.inner x (gradFun g f x) (gradFun g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) = 1)
    (hvorth : ∀ i j, (∫ x, g.inner x (gradFun g (v i) x) (gradFun g (v j) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) = if i = j then 1 else 0) :
    let A := fun j => ∫ x, g.inner x (gradFun g f x) (gradFun g (v j) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]
    let d := 1 - ∑ j, (A j) ^ 2
    0 < d →
    let w : Fin (k + 1) → M → ℝ := Fin.cons (normalizedProjectionResidual A f v) v
    (∀ a, ContMDiffOn I 𝓘(ℝ) ∞ (w a) (riemannianBallOf g p ρ)) ∧
    (∀ a x, x ∈ riemannianBallOf g p ρ → laplacian (LeviCivita g) g (w a) x = 0) ∧
    (∀ a b, (∫ x, g.inner x (gradFun g (w a) x) (gradFun g (w b) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) = if a = b then 1 else 0) ∧
    ∀ x ∈ riemannianBallOf g p ρ,
      (∑ a, normSq0S g x 2 (hessTensorAt g (w a) x)) ≤
        (1 + 2 / d) * (normSq0S g x 2 (hessTensorAt g f x) +
          ∑ j, normSq0S g x 2 (hessTensorAt g (v j) x)) := by
  dsimp only
  intro hd
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let W := riemannianBallOf g p ρ
  let ν := μ[|U]
  let A := fun j => ∫ x, g.inner x (gradFun g f x) (gradFun g (v j) x) ∂ν
  let d := 1 - ∑ j, (A j) ^ 2
  let w : Fin (k + 1) → M → ℝ := Fin.cons (normalizedProjectionResidual A f v) v
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen : IsOpen W := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hUopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsub : riemannianClosedBallOf g p r ⊆ W := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (hr.trans hρ) |>.mpr hρ)
  have hUW : U ⊆ W := riemannianBallOf_mono g p hρ.le
  have hint {q h : M → ℝ} (hq : ContMDiffOn I 𝓘(ℝ) ∞ q W)
      (hh : ContMDiffOn I 𝓘(ℝ) ∞ h W) :
      Integrable (fun x => g.inner x (gradFun g q x) (gradFun g h x)) ν := by
    have hc := (contMDiffOn_inner_gradFun g hopen hq hh).continuousOn.mono hsub
    have hi : IntegrableOn (fun x => g.inner x (gradFun g q x) (gradFun g h x)) U μ :=
      (hc.integrableOn_compact (hg.closedEBall_isCompact p r) (μ := μ)).mono_set
        (fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal r from hx).le)
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hinner (x : M) (a b : TangentSpace I x) : inner ℝ a b = g.inner x a b := rfl
  have hframe := InnerProductSpace.averaged_gram_fin_cons_normalized_residual
    (μ := ν) (fun x => gradFun g f x) (fun j x => gradFun g (v j) x)
    (hint hf hf) (fun i j => hint (hv i) (hv j)) (fun j => hint hf (hv j))
    hfunit hvorth hd
  have hgeom := normalizedProjectionResidual_geometry g A f v hopen hf hv hfh hvh hd
  refine ⟨Fin.cases hgeom.1 hv, Fin.cases hgeom.2.1 hvh, ?_, ?_⟩
  · intro a b
    let z : Fin (k + 1) → ∀ x : M, TangentSpace I x :=
      Fin.cons (fun x => (Real.sqrt d)⁻¹ •
        (gradFun g f x - ∑ j, A j • gradFun g (v j) x)) (fun j x => gradFun g (v j) x)
    have hgrad (j : Fin (k + 1)) (x : M) (hx : x ∈ U) : gradFun g (w j) x = z j x := by
      refine Fin.cases ?_ (fun j => ?_) j
      · exact (hgeom.2.2 x (hUW hx)).1
      · rfl
    have heq : (∫ x, g.inner x (gradFun g (w a) x) (gradFun g (w b) x) ∂ν) =
        ∫ x, inner ℝ (z a x) (z b x) ∂ν := by
      apply integral_congr_ae
      exact ProbabilityTheory.ae_cond_of_forall_mem hUopen.measurableSet (fun x hx => by
        change g.inner x (gradFun g (w a) x) (gradFun g (w b) x) = inner ℝ (z a x) (z b x)
        rw [hgrad a x hx, hgrad b x hx, hinner])
    exact heq.trans (hframe.2 a b)
  · intro x hx
    change (∑ a, normSq0S g x 2 (hessTensorAt g (w a) x)) ≤ _
    simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hb := (hgeom.2.2 x hx).2
    have hf0 := normSq0S_nonneg g x 2 (hessTensorAt g f x)
    change normSq0S g x 2 (hessTensorAt g (normalizedProjectionResidual A f v) x) ≤
      (2 / d) * _ at hb
    change _ ≤ (1 + 2 / d) * _
    nlinarith only [hb, hf0]
end CheegerJiangNaber
