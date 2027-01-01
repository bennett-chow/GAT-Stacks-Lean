/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SegmentInequality
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! Actual gradients control variation along smooth curves and minimizing segments. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison

section Curves
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual gradient controls function variation along a C1 curve, with
its metric speed and without an integrability assumption. -/
theorem enorm_sub_le_lintegral_gradient_mul_speed
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hf : ∀ t ∈ Icc a b, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (γ t)) :
    ‖f (γ b) - f (γ a)‖ₑ ≤
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t)))) *
          ENNReal.ofReal (Real.sqrt (g.inner (γ t)
            (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) := by
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (f ∘ γ) (Icc a b) := by
    intro t ht
    exact (hf t ht).comp_contMDiffWithinAt t (hγ t ht)
  have hη : ContDiffOn ℝ 1 (f ∘ γ) (Icc a b) := contMDiffOn_iff_contDiffOn.mp hcomp
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hη hab).trans
  apply lintegral_mono_ae
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hγt := (hγ t ⟨ht.1.le, ht.2.le⟩).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hD := mfderiv_comp t ((hf t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt one_ne_zero)
    (hγt.mdifferentiableAt one_ne_zero)
  have hder : deriv (f ∘ γ) t =
      (mfderiv I 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) : ℝ) := by
    rw [mfderiv_eq_fderiv] at hD
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) hD
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
  have hrealnorm : ‖deriv (f ∘ γ) t‖ₑ =
      ENNReal.ofReal |(mfderiv I 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) : ℝ)| := by
    rw [← ofReal_norm, Real.norm_eq_abs, hder]
  have hcs := abs_inner_le_sqrt_mul_sqrt g (γ t) (gradFun g f (γ t))
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  rw [inner_gradFun] at hcs
  have h := ENNReal.ofReal_le_ofReal hcs
  rw [hrealnorm]
  simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg _)] using h

/-- A locally C1 function has a measurable actual gradient norm when extended
by zero outside its open regularity domain. -/
theorem measurable_indicator_gradient_norm [I.Boundaryless]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U) :
    Measurable (U.indicator (fun x =>
      ENNReal.ofReal (Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))))) := by
  classical
  have hc : ContinuousOn (fun x =>
      ENNReal.ofReal (Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))) U := by
    intro x hx
    have hfx := hf.contMDiffAt (hU.mem_nhds hx)
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
      (continuousAt_inner_gradFun g hfx hfx)).continuousWithinAt
  change Measurable (U.piecewise _ (fun _ => 0))
  exact hc.measurable_piecewise continuous_const.continuousOn hU.measurableSet
end Curves

section Segments
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The actual gradient controls oscillation between the endpoints of the
canonical minimizing segment, with its true length factor. -/
theorem enorm_sub_le_lintegral_gradient_minJoin
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f : M → ℝ} (x y : M)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (minJoin g hEnorm x y t)) :
    ‖f y - f x‖ₑ ≤ riemannianEDist I x y *
      ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (g.inner (minJoin g hEnorm x y t)
          (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t)))) := by
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) :=
    (intrinsicGeodesic_contMDiffOn g hEnorm x (minimizingVec g hEnorm x y)).mono (subset_univ _)
  have h := enorm_sub_le_lintegral_gradient_mul_speed g zero_le_one hc hf
  rw [minJoin_one, minJoin_zero] at h
  apply h.trans_eq
  rw [← lintegral_const_mul' _ _ (riemannianEDist_ne_top (I := I) x y)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  have hs := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) t
  change g.inner (minJoin g hEnorm x y t)
    (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1)
    (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1) = _ at hs
  rw [hs, minimizingVec_len, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y), mul_comm]

/-- Endpoints in one ball have their whole canonical minimizing segment in
the concentric triple ball. -/
theorem minJoin_mem_ball_three_mul
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (o : M) {r : ℝ} (hr : 0 < r) {x y : M}
    (hx : riemannianEDist I o x < ENNReal.ofReal r)
    (hy : riemannianEDist I o y < ENNReal.ofReal r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianEDist I o (minJoin g hEnorm x y t) < ENNReal.ofReal (3 * r) := by
  have hlen : riemannianEDist I x (minJoin g hEnorm x y t) ≤ riemannianEDist I x y := by
    apply (minJoin_edist_le g hEnorm x y ht.1).trans
    calc
      _ ≤ ENNReal.ofReal (riemannianEDist I x y).toReal :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ENNReal.toReal_nonneg ht.2)
      _ = _ := ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y)
  have hxy : riemannianEDist I x y < ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ riemannianEDist I x o + riemannianEDist I o y := riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by rw [riemannianEDist_comm]; exact hx) hy
      _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  calc
    _ ≤ riemannianEDist I o x + riemannianEDist I x (minJoin g hEnorm x y t) :=
      riemannianEDist_triangle
    _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hx (hlen.trans_lt hxy)
    _ = _ := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring

private local instance borelM : MeasurableSpace M := borel M
private local instance borelSpaceM : BorelSpace M := ⟨rfl⟩

/-- The local segment inequality converts the actual gradient into a bound
for the pairwise oscillation of any locally C1 function. -/
theorem lintegral_pair_enorm_sub_le_gradient
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U) :
    (∫⁻ xy in A ×ˢ B, ‖f xy.1 - f xy.2‖ₑ
      ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) * ENNReal.ofReal (2 * r) *
        (Integral.Measure.riemannianVolumeMeasure I M g A +
          Integral.Measure.riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y)))
          ∂Integral.Measure.riemannianVolumeMeasure I M g := by
  let G := U.indicator (fun y =>
    ENNReal.ofReal (Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y))))
  have hG : Measurable G := measurable_indicator_gradient_norm g hU hf
  have hseg := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB
    hAsub hBsub hRic G hG
  have henergy :
      (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
        G y ∂Integral.Measure.riemannianVolumeMeasure I M g) =
      ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
        ENNReal.ofReal (Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y)))
        ∂Integral.Measure.riemannianVolumeMeasure I M g := by
    apply setLIntegral_congr_fun
    · exact (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    · intro y hy
      exact indicator_of_mem (hballU hy) _
  rw [henergy] at hseg
  apply le_trans ?_ hseg
  apply setLIntegral_mono' (hA.prod hB)
  intro xy hxy
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : minJoin g hEnorm xy.1 xy.2 t ∈ U :=
    hballU (minJoin_mem_ball_three_mul g hEnorm o hr (hAsub hxy.1) (hBsub hxy.2) ht)
  have h := enorm_sub_le_lintegral_gradient_minJoin g hEnorm xy.1 xy.2
    (fun t ht => hf.contMDiffAt (hU.mem_nhds (hpath t ht)))
  calc
    ‖f xy.1 - f xy.2‖ₑ = ‖f xy.2 - f xy.1‖ₑ := enorm_sub_rev _ _
    _ ≤ _ := h
    _ = _ := by
      congr 1
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [G]
      rw [indicator_of_mem (hpath t ht)]
end Segments

end DifferentialGeometry
