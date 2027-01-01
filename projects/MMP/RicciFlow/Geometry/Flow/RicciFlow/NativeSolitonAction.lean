/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyLocalization

/-! # Global spatial action of the actual real soliton defect -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

/-- The original covariant soliton defect at positive lag q. -/
def nativeSolitonDefect (g : Met) (ρ : Sc) (q : ℝ) : BilinearField (E := E) (M := M) :=
  fun x => ricciBilinear g x - hessFun g (fun y => Real.log (ρ y)) x -
    (1 / (2 * q)) • (metricFlatMap g x).toLinearMap

/-- Pointwise full real norm using the original time-slice metric. -/
def nativeSolitonSquare (g : Met) (ρ : Sc) (q : ℝ) : M → ℝ :=
  tensorSq g (nativeSolitonDefect g ρ q)

/-- Nonnegative exhaustion on an arbitrary proper window. The
last estimate uses only the minimum lag on that window. -/
def nativeSolitonActionContract (g : ℝ → Met) : Prop :=
  ∀ (ν : ℝ → Measure M) (ρ v : ℝ → Sc) (L : Sc) (s b T A : ℝ),
    s < b → b < T → (∀ x, 1 ≤ L x) → (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    (∀ t ∈ Icc s b, ∀ x, 0 < ρ t x ∧ v t x = (T - t) * Real.log (ρ t x)) →
    let C := fun t => nativeEntropyCost (g t) (v t) (T - t)
    (∀ t ∈ Icc s b, Continuous (C t)) →
    (∀ χ : Sc, HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      let H := fun t => 2 * (∫ x, χ x * C t x ∂ν t)
      (∀ t ∈ Icc s b, Integrable (fun x => χ x * C t x) (ν t)) ∧
        ContinuousOn H (Icc s b) ∧ (∫ t in Ioc s b, H t) ≤ A) →
    let F := fun t => nativeSolitonSquare (g t) (ρ t) (T - t)
    let W := fun t => ∫ x, F t x ∂ν t
    (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (F t) (ν t)) ∧
      IntegrableOn W (Ioc s b) ∧ IntegrableOn (fun t => (T - t) ^ 2 * W t) (Ioc s b) ∧
      2 * (∫ t in Ioc s b, (T - t) ^ 2 * W t) ≤ A ∧
      2 * (T - b) ^ 2 * (∫ t in Ioc s b, W t) ≤ A

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private exhaustion from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private lemma hessian_scale (g : Met) (ρ v : Sc) (q : ℝ)
    (hp : ∀ x, 0 < ρ x ∧ v x = q * Real.log (ρ x)) (x : M) (X Y : TangentSpace II x) :
    hessFun g v x X Y = q * hessFun g (fun y => Real.log (ρ y)) x X Y := by
  let l : Sc := ⟨fun y => Real.log (ρ y), fun y =>
    (Real.contDiffAt_log.mpr (hp y).1.ne').contMDiffAt.comp y (ρ.contMDiff y)⟩
  have hv : (v : M → ℝ) = q • (l : M → ℝ) := funext fun y => (hp y).2
  have hd : (fun y => gradFun g v y) = q • ⇑(gradG g l) := by
    funext y
    rw [hv, Connection.gradFun_const_smul g q (l.contMDiff.mdifferentiable (by simp) y)]
    rfl
  change _ = q * hessFun g l x X Y
  rw [hessFun_eq_cov_grad g v.contMDiff, hessFun_eq_cov_grad g l.contMDiff, hd,
    (LeviCivita g).isCovariantDerivativeOnUniv.smul_const q
      ((gradG g l).contMDiff.mdifferentiable (by simp) x)]
  simp only [smul_apply, map_smul, smul_eq_mul]
  rfl

omit [SigmaCompactSpace M] in
private lemma square_scale (g : Met) (ρ v : Sc) {q : ℝ} (hq : 0 < q)
    (hp : ∀ x, 0 < ρ x ∧ v x = q * Real.log (ρ x)) (x : M) :
    nativeEntropyCost g v q x = q ^ 2 * nativeSolitonSquare g ρ q x := by
  have he (X Y : TangentSpace II x) :
      nativeEntropyForm g v q x X Y = -q * nativeSolitonDefect g ρ q x X Y := by
    simp only [nativeEntropyForm, nativeSolitonDefect, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hessian_scale g ρ v q hp]
    field_simp
    ring
  change tensorSq g (nativeEntropyForm g v q) x = _
  simp only [nativeSolitonSquare, tensorSq, tensorPair, Finset.mul_sum, he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma divide_weight {s b T A : ℝ} (hb : b < T) (W : ℝ → ℝ)
    (hw : ∀ t, 0 ≤ W t)
    (hi : IntegrableOn (fun t => (T - t) ^ 2 * W t) (Ioc s b))
    (h : 2 * (∫ t in Ioc s b, (T - t) ^ 2 * W t) ≤ A) :
    IntegrableOn W (Ioc s b) ∧ 2 * (T - b) ^ 2 * (∫ t in Ioc s b, W t) ≤ A := by
  have hq (t : ℝ) (ht : t ∈ Icc s b) := sub_pos.mpr (ht.2.trans_lt hb)
  have hc : ContinuousOn (fun t => ((T - t) ^ 2)⁻¹) (Icc s b) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀
      fun t ht => (pow_pos (hq t ht) 2).ne'
  have hi' : IntegrableOn W (Ioc s b) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hi
    have hu := IntegrableOn.continuousOn_mul hc hi isCompact_Icc
    refine (hu.mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_mul_cancel_left₀ (pow_pos (hq t (Ioc_subset_Icc_self ht)) 2).ne' _
  have hle : (∫ t in Ioc s b, (T - b) ^ 2 * W t) ≤
      ∫ t in Ioc s b, (T - t) ^ 2 * W t := by
    refine setIntegral_mono_on (hi'.const_mul _) hi measurableSet_Ioc ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_pos.mpr hb).le
      (sub_le_sub_left ht.2 _) 2) (hw t)
  rw [integral_const_mul] at hle
  exact ⟨hi', by linarith only [hle, h]⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [SigmaCompactSpace M] in
private lemma remove_spatial_cutoffs (ν : ℝ → Measure M) (C : ℝ → M → ℝ)
    (L : Sc) {s b A : ℝ} (hL : ∀ x, 1 ≤ L x) (hk : ∀ z : ℝ, IsCompact {x | L x ≤ z})
    (hc : ∀ t ∈ Icc s b, Continuous (C t)) (hn : ∀ t x, 0 ≤ C t x)
    (hm : ∀ χ : Sc, HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      let H := fun t => 2 * (∫ x, χ x * C t x ∂ν t)
      (∀ t ∈ Icc s b, Integrable (fun x => χ x * C t x) (ν t)) ∧
        ContinuousOn H (Icc s b) ∧ (∫ t in Ioc s b, H t) ≤ A) :
    let J := fun t => ∫ x, C t x ∂ν t
    (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (C t) (ν t)) ∧
      IntegrableOn J (Ioc s b) ∧ (∫ t in Ioc s b, J t) ≤ A / 2 := by
  let χ := logCut L
  have hs := logCut_support L hk
  have hχ (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have ht (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := tendsto_cutoff (-L x)
  refine exhaustion (volume.restrict (Ioc s b)) ν C (fun j => χ j) hχ ht ?_
    (tendsto_const_nhds (x := A / 2)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have hi := Ioc_subset_Icc_self h
    exact ⟨(hc t hi).measurable, hn t, fun j => (hm (χ j) (hs j) (hχ j)).1 t hi⟩
  · intro j G
    obtain ⟨_, hi, he⟩ := hm (χ j) (hs j) (hχ j)
    have hu : IntegrableOn (fun t => 2 * G t) (Ioc s b) :=
      hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0))
      G).mp hu, ?_⟩
    rw [integral_const_mul] at he
    exact le_div_iff₀' zero_lt_two |>.mpr he

omit [SigmaCompactSpace M] in
/-- Exhaust before dividing by the lag. The square is spatially
integrable almost everywhere, and its actual mass is integrable in time. -/
theorem native_soliton_action (g : ℝ → Met) : nativeSolitonActionContract g := by
  intro ν ρ v L s b T A _ hb hL hk hp C hc hm F W
  have hn (t : ℝ) (x : M) : 0 ≤ C t x := tensorSq_nonneg (g t) _ x
  obtain ⟨ha, hj, he⟩ := remove_spatial_cutoffs ν C L hL hk hc hn hm
  have hq (t : ℝ) (ht : t ∈ Ioc s b) := sub_pos.mpr (ht.2.trans_lt hb)
  have hx (t : ℝ) (ht : t ∈ Ioc s b) : C t = fun x => (T - t) ^ 2 * F t x :=
    funext (square_scale (g t) (ρ t) (v t) (hq t ht) (hp t (Ioc_subset_Icc_self ht)))
  have hJ : (fun t => ∫ x, C t x ∂ν t) =ᵐ[volume.restrict (Ioc s b)]
      (fun t => (T - t) ^ 2 * W t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hx t ht, integral_const_mul]
  have hi := hj.congr hJ
  rw [integral_congr_ae hJ] at he
  have h : 2 * (∫ t in Ioc s b, (T - t) ^ 2 * W t) ≤ A :=
    (le_div_iff₀' zero_lt_two).mp he
  have hw (t : ℝ) : 0 ≤ W t := integral_nonneg fun x => tensorSq_nonneg (g t) _ x
  obtain ⟨hwI, hwB⟩ := divide_weight hb W hw hi h
  refine ⟨?_, hwI, hi, h, hwB⟩
  filter_upwards [ha, ae_restrict_mem measurableSet_Ioc] with t ht h'
  rw [hx t h'] at ht
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_pos (hq t h') 2).ne')
    (F t)).mp ht

end DifferentialGeometry.PDE.RicciFlow
end
