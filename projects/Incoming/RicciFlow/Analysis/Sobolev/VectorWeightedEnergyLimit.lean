/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux
import RicciFlow.Analysis.Sobolev.VectorQuotientEnergy
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph

/-! # Weak limits of the actual moving weighted covariant energy -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C B : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
  (hconn : ∀ t ∈ K, VectorConnectionBound q (g t) B)
  (φ : ℝ → M → ℝ) (hφ : ∀ t ∈ K, ContMDiff I 𝓘(ℝ) ∞ (φ t))
  (A : ℝ) (hA : 0 ≤ A) (ha : ∀ t ∈ K, ∀ x, |φ t x| ≤ A)

/-- The weight multiplies the actual covariant gradient, in the moving metric and volume. -/
def vectorMetricFamilyWeightedEnergy (t : K) :
    TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  let G := (tensorCovGradL2Compl (g t.val) 1 0).comp
    (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
      (hconn t.val t.property)).toContinuousLinearMap
  let F : TensorL2 1 1 (g t.val) →L[ℝ] TensorL2 1 1 (g t.val) →L[ℝ] ℝ :=
    (innerSL ℝ).comp
      (tensor11L2Mul (g t.val) (φ t.val) (hφ t.val t.property) A hA (ha t.val t.property))
  F.bilinearComp G G

/-- Every weakly convergent native Bochner sequence retains its actual weighted energy bound. -/
def nativeVectorWeightedEnergyLimitContract : Prop :=
  let F := vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha
  ∀ (p : ℝ → K) (_hp : Continuous p) (ν : Measure ℝ),
    (∀ Y : Lp (TensorH1Compl q 1 0) 2 ν,
      Integrable (fun r => F (p r) (Y r) (Y r)) ν ∧
        0 ≤ ∫ r, F (p r) (Y r) (Y r) ∂ν) ∧
    ∀ (X : ℕ → Lp (TensorH1Compl q 1 0) 2 ν)
      (W : Lp (TensorH1Compl q 1 0) 2 ν),
      (∀ ℓ : Lp (TensorH1Compl q 1 0) 2 ν →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (X n)) atTop (𝓝 (ℓ W))) →
      ∀ L : ℝ, (∀ n, (∫ r, F (p r) (X n r) (X n r) ∂ν) ≤ L) →
        (∫ r, F (p r) (W r) (W r) ∂ν) ≤ L

private lemma weighted_bound : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (t : K) (a b : TensorH1Compl q 1 0),
      |vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha t a b| ≤
        L * ‖a‖ * ‖b‖ := by
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  refine ⟨A * (Q + 1) ^ 2, mul_nonneg hA (sq_nonneg _), fun t a b => ?_⟩
  have hC : 0 ≤ C := zero_le_one.trans (hb t.val t.property).1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let F := vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hconn t.val t.property)
  have hN (z : TensorH1Compl q 1 0) : ‖F z‖ ≤ (Q + 1) * ‖z‖ := by
    have hz := (vectorH1MetricEquiv_norm_sq_le q (g t.val)
      (hb t.val t.property) (hconn t.val t.property)).1 z
    change ‖F z‖ ^ 2 ≤ Q * ‖z‖ ^ 2 at hz
    have hh : Q ≤ (Q + 1) ^ 2 := by nlinarith [sq_nonneg Q]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hz.trans (by simpa only [mul_pow] using
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖z‖))
  have hG (z : TensorH1Compl q 1 0) :
      ‖tensorCovGradL2Compl (g t.val) 1 0 (F z)‖ ≤ (Q + 1) * ‖z‖ := by
    apply le_trans ?_ (hN z)
    have he := vectorH1_norm_sq_eq_mass_add_covGrad (g t.val) (F z)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [he, sq_nonneg ‖TensorH1ComplToTensorL2 (g t.val) 1 0 (F z)‖]
  change |⟪tensor11L2Mul (g t.val) (φ t.val) (hφ t.val t.property) A hA
    (ha t.val t.property) (tensorCovGradL2Compl (g t.val) 1 0 (F a)),
      tensorCovGradL2Compl (g t.val) 1 0 (F b)⟫_ℝ| ≤ _
  calc
    _ ≤ ‖tensor11L2Mul (g t.val) (φ t.val) (hφ t.val t.property) A hA
        (ha t.val t.property) (tensorCovGradL2Compl (g t.val) 1 0 (F a))‖ *
        ‖tensorCovGradL2Compl (g t.val) 1 0 (F b)‖ := abs_real_inner_le_norm _ _
    _ ≤ (A * ((Q + 1) * ‖a‖)) * ((Q + 1) * ‖b‖) :=
      mul_le_mul ((tensor11L2Mul_bound _ _ _ _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (hG a) hA)) (hG b) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma weighted_symm (t : K) (a b : TensorH1Compl q 1 0) :
    vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha t a b =
      vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha t b a := by
  dsimp only [vectorMetricFamilyWeightedEnergy, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [tensor11L2Mul_inner, real_inner_comm]

open private tensor_weight_nonneg from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
private lemma weighted_nonneg (hpos : ∀ t ∈ K, ∀ x, 0 ≤ φ t x)
    (t : K) (a : TensorH1Compl q 1 0) :
    0 ≤ vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha t a a :=
  tensor_weight_nonneg (g t.val) (φ t.val) (hφ t.val t.property) A hA
    (ha t.val t.property) (hpos t.val t.property) _

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private abbrev core (m : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :=
  smoothToTensorH1Compl m 1 0 ⟨compactTangentTensorEquiv m U⟩

open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
open private vectorDirichletDensityBilin from RicciFlow.Geometry.Measure.VectorDirichletForm in
private lemma weighted_core (t : K)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha t (core q U) (core q V) =
      ∫ x, φ t.val x * vectorDirichletDensityBilin (g t.val) x U.val V.val
        ∂riemannianVolumeMeasure I M (g t.val) := by
  change ⟪tensor11L2Mul (g t.val) (φ t.val) (hφ t.val t.property) A hA
    (ha t.val t.property) (tensorCovGradL2Compl (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
        (hconn t.val t.property) (core q U))),
    tensorCovGradL2Compl (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
        (hconn t.val t.property) (core q V))⟫_ℝ = _
  rw [vectorH1MetricEquiv_core, vectorH1MetricEquiv_core,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, tensor11L2Mul_core,
    UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  change tensorInnerPointwise (g t.val) 1 1 x
    ((scalarSmul (g t.val) 1 1 ⟨φ t.val, hφ t.val t.property⟩
      (covGrad (g t.val) 1 0 (compactTangentTensorEquiv (g t.val) U))).toFun x)
    ((covGrad (g t.val) 1 0 (compactTangentTensorEquiv (g t.val) V)).toFun x) = _
  have hs : (scalarSmul (g t.val) 1 1 ⟨φ t.val, hφ t.val t.property⟩
      (covGrad (g t.val) 1 0 (compactTangentTensorEquiv (g t.val) U))).toFun x =
      φ t.val x • (covGrad (g t.val) 1 0 (compactTangentTensorEquiv (g t.val) U)).toFun x :=
    scalarSmul_toFun_apply (g t.val) 1 1 ⟨φ t.val, hφ t.val t.property⟩ _ x
  rw [hs, tensorInnerPointwise_smul_left, covariant_pair]
  rfl

open private continuous_bilin_of_dense from
  RicciFlow.Analysis.Sobolev.VectorMetricFamilyForms in
open private vectorDirichletDensityBilin vectorDirichletDensityBilin_continuousOn
  vectorDirichletDensityBilin_zero_off_support from
  RicciFlow.Geometry.Measure.VectorDirichletForm in
private lemma weighted_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hc : ContinuousOn (fun z : ℝ × M => φ z.1 z.2) (K ×ˢ (univ : Set M))) :
    Continuous (fun z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha z.1 z.2.1 z.2.2) := by
  obtain ⟨L, _, hL⟩ := weighted_bound q g hb hconn φ hφ A hA ha
  apply continuous_bilin_of_dense _ hL (denseRange_compactTangentTensorH1 q)
  rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
  have hi : ContinuousOn (fun t => ∫ x, φ t x *
      vectorDirichletDensityBilin (g t) x U.val V.val
        ∂riemannianVolumeMeasure I M (g t)) K := by
    apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    · intro α i j
      apply ((chartGramMatrix_joint_contMDiffOn g D.regular
        (fun p hp => (hg.metricCLMSmoothAt
          (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt) α i j).continuousOn).mono
      exact Set.prod_mono hKD subset_rfl
    · exact hc.mul ((vectorDirichletDensityBilin_continuousOn hg U.val V.val).mono
        (Set.prod_mono hKD subset_rfl))
    · exact U.property
    · intro t _ x hx
      rw [vectorDirichletDensityBilin_zero_off_support (g t) U.val V.val hx, mul_zero]
  exact (hi.comp_continuous continuous_subtype_val (fun t : K => t.property)).congr
    (fun t => (weighted_core q g hb hconn φ hφ A hA ha t U V).symm)

open private pair_aestronglyMeasurable integral_pair_integrable integrated_bilin_test
  from RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux in
/-- Weak native Bochner limits preserve the sharp upper bound for actual weighted gradients. -/
theorem vector_weighted_energy_weak_limit
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hc : ContinuousOn (fun z : ℝ × M => φ z.1 z.2) (K ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ K, ∀ x, 0 ≤ φ t x) :
    nativeVectorWeightedEnergyLimitContract q g hb hconn φ hφ A hA ha := by
  let F := vectorMetricFamilyWeightedEnergy q g hb hconn φ hφ A hA ha
  have hFc := weighted_continuous q g hb hconn φ hφ A hA ha hg hKD hc
  obtain ⟨N, hN, hNb⟩ := weighted_bound q g hb hconn φ hφ A hA ha
  intro p hp ν
  have hm := pair_aestronglyMeasurable F hFc p hp ν
  have hbound := fun r a b => hNb (p r) a b
  have hi := integral_pair_integrable (fun r => F (p r)) hm hbound
  have hn := fun r a => weighted_nonneg q g hb hconn φ hφ A hA ha hpos (p r) a
  refine ⟨fun Y => ⟨hi Y Y, integral_nonneg fun r => hn r (Y r)⟩, ?_⟩
  intro X W hweak L hL
  have ht := hweak (integrated_bilin_test (fun r => F (p r)) hm hbound hN W)
  change Tendsto (fun n => ∫ r, F (p r) (X n r) (W r) ∂ν) atTop
    (𝓝 (∫ r, F (p r) (W r) (W r) ∂ν)) at ht
  have he (n : ℕ) :
      2 * (∫ r, F (p r) (X n r) (W r) ∂ν) -
        (∫ r, F (p r) (W r) (W r) ∂ν) ≤ L := by
    have hpw : ∀ r, 2 * F (p r) (X n r) (W r) - F (p r) (W r) (W r) ≤
        F (p r) (X n r) (X n r) := by
      intro r
      have hz := hn r (X n r - W r)
      have hs := weighted_symm q g hb hconn φ hφ A hA ha (p r) (W r) (X n r)
      change F (p r) (W r) (X n r) = F (p r) (X n r) (W r) at hs
      simp only [map_sub, sub_apply] at hz
      rw [hs] at hz
      linarith only [hz]
    have hh := integral_mono (((hi (X n) W).const_mul 2).sub (hi W W)) (hi (X n) (X n)) hpw
    simp only [Pi.sub_apply] at hh
    rw [integral_sub ((hi (X n) W).const_mul 2) (hi W W), integral_const_mul] at hh
    exact hh.trans (hL n)
  have hlim : Tendsto (fun n => 2 * (∫ r, F (p r) (X n r) (W r) ∂ν) -
      (∫ r, F (p r) (W r) (W r) ∂ν)) atTop
      (𝓝 (∫ r, F (p r) (W r) (W r) ∂ν)) := by
    have hl := (ht.const_mul 2).sub_const (∫ r, F (p r) (W r) (W r) ∂ν)
    have heq : 2 * (∫ r, F (p r) (W r) (W r) ∂ν) -
        (∫ r, F (p r) (W r) (W r) ∂ν) = (∫ r, F (p r) (W r) (W r) ∂ν) := by ring
    rw [heq] at hl
    exact hl
  exact le_of_tendsto hlim (Eventually.of_forall he)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
