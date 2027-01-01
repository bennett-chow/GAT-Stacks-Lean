/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinH1Compactness
import RicciFlow.Analysis.Sobolev.VectorH1ProjectionApproximation
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition
import DifferentialGeometry.Analysis.Integration.Lp.Compact

/-! # Actual reversed vector weak PDE with its original initial mass -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace VectorWeakPDEAux
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace P] [TopologicalSpace.PseudoMetrizableSpace P]
  (F : P → V →L[ℝ] V →L[ℝ] ℝ)
  (hc : Continuous (fun p : P × (V × V) => F p.1 p.2.1 p.2.2))
  {L : ℝ} (hb : ∀ p a b, |F p a b| ≤ L * ‖a‖ * ‖b‖)
  (p : ℝ → P) (hp : Continuous p) (ν : Measure ℝ)
  (θ : ℝ → ℝ) (hθ : MemLp θ 2 ν) (W : Lp V 2 ν)

include hc hb hp hθ in
private lemma pair_integrable (z : V) :
    Integrable (fun t => θ t * F (p t) (W t) z) ν := by
  have hi := hθ.norm.integrable_mul (Lp.memLp W).norm
  have hpair : AEStronglyMeasurable (fun t => F (p t) (W t) z) ν :=
    hc.comp_aestronglyMeasurable (hp.aestronglyMeasurable.prodMk
      ((Lp.memLp W).aestronglyMeasurable.prodMk aestronglyMeasurable_const))
  apply (hi.const_mul (L * ‖z‖)).mono' (hθ.aestronglyMeasurable.mul hpair)
  exact ae_of_all _ fun t => by
    calc
      ‖θ t * F (p t) (W t) z‖ = |θ t| * |F (p t) (W t) z| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |θ t| * (L * ‖W t‖ * ‖z‖) := mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)
      _ = (L * ‖z‖) * (‖θ t‖ * ‖W t‖) := by rw [Real.norm_eq_abs]; ring

private def weightedTestIntegral : V →L[ℝ] ℝ := by
  let ℓ : V →ₗ[ℝ] ℝ := {
    toFun := fun z => ∫ t, θ t * F (p t) (W t) z ∂ν
    map_add' := by
      intro a b
      simp only [map_add, mul_add]
      exact integral_add (pair_integrable F hc hb p hp ν θ hθ W a)
        (pair_integrable F hc hb p hp ν θ hθ W b)
    map_smul' := by
      intro r z
      simp only [RingHom.id_apply, map_smul, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring }
  apply ℓ.mkContinuous (L * ∫ t, ‖θ t‖ * ‖W t‖ ∂ν)
  intro z
  change ‖∫ t, θ t * F (p t) (W t) z ∂ν‖ ≤ _
  have hi := hθ.norm.integrable_mul (Lp.memLp W).norm
  calc
    _ ≤ ∫ t, ‖θ t * F (p t) (W t) z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (L * ‖z‖) * (‖θ t‖ * ‖W t‖) ∂ν := by
      apply integral_mono (pair_integrable F hc hb p hp ν θ hθ W z).norm
        (hi.const_mul (L * ‖z‖))
      intro t
      calc
        ‖θ t * F (p t) (W t) z‖ = |θ t| * |F (p t) (W t) z| := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |θ t| * (L * ‖W t‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)
        _ = (L * ‖z‖) * (‖θ t‖ * ‖W t‖) := by rw [Real.norm_eq_abs]; ring
    _ = (L * ∫ t, ‖θ t‖ * ‖W t‖ ∂ν) * ‖z‖ := by rw [integral_const_mul]; ring

end VectorWeakPDEAux

namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

/-- Smooth-time weak PDE tests pass with the actual mass and actual flux. -/
private theorem smooth_time_test_passage
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    {lo hi : ℝ} (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    {C B KR : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hKR : 0 ≤ KR)
    (X : ℕ → Lp (TensorH1Compl q 1 0) 2 (volume.restrict (Icc lo hi)))
    (W : Lp (TensorH1Compl q 1 0) 2 (volume.restrict (Icc lo hi)))
    (hweak : ∀ ℓ : Lp (TensorH1Compl q 1 0) 2 (volume.restrict (Icc lo hi)) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (X n)) atTop (𝓝 (ℓ W)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (z : TensorH1Compl q 1 0) :
    let ν : Measure ℝ := volume.restrict (Icc lo hi)
    let pt : ℝ → Icc lo hi := projIcc lo hi hlt.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let test := fun Y : Lp (TensorH1Compl q 1 0) 2 ν =>
      fun r => deriv η r * m (pt r) (Y r) z + η r * f (pt r) (Y r) z
    Integrable (test W) ν ∧ (∀ n, Integrable (test (X n)) ν) ∧
      Tendsto (fun n => ∫ r, test (X n) r ∂ν) atTop (𝓝 (∫ r, test W r ∂ν)) := by
  intro ν pt m f test
  have hZ₀ : MemLp (fun r => η r • z) 2 ν :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc
      (hη.continuous.smul continuous_const).continuousOn 2
  have hZ₁ : MemLp (fun r => deriv η r • z) 2 ν :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc
      (hη.continuous_deriv_one.smul continuous_const).continuousOn 2
  let Z₀ := hZ₀.toLp _
  let Z₁ := hZ₁.toLp _
  have hp := vectorMetricFamilyFlux_weak_tests q g hb hA hR hg hKD hKR
    pt continuous_projIcc ν X W hweak
  have hm := hp.1 Z₁
  have hf := hp.2.2 Z₀
  have he (Y : Lp (TensorH1Compl q 1 0) 2 ν) :
      (fun r => m (pt r) (Y r) (Z₁ r) + f (pt r) (Y r) (Z₀ r)) =ᵐ[ν] test Y := by
    filter_upwards [hZ₀.coeFn_toLp, hZ₁.coeFn_toLp] with r hr₀ hr₁
    simp only [Z₀, Z₁, hr₀, hr₁, map_smul, smul_eq_mul]
    rfl
  have hiW := (hm.1.add hf.1).congr (he W)
  have hiX := fun n => ((hm.2.1 n).add (hf.2.1 n)).congr (he (X n))
  have hi (Y : Lp (TensorH1Compl q 1 0) 2 ν)
      (hmY : Integrable (fun r => m (pt r) (Y r) (Z₁ r)) ν)
      (hfY : Integrable (fun r => f (pt r) (Y r) (Z₀ r)) ν) :
      (∫ r, m (pt r) (Y r) (Z₁ r) ∂ν) + (∫ r, f (pt r) (Y r) (Z₀ r) ∂ν) =
        ∫ r, test Y r ∂ν :=
    (integral_add hmY hfY).symm.trans (integral_congr_ae (he Y))
  refine ⟨hiW, hiX, ?_⟩
  have hh := hm.2.2.add hf.2.2
  rw [hi W hm.1 hf.1] at hh
  exact hh.congr' (Filter.Eventually.of_forall (fun n => hi (X n) (hm.2.1 n) (hf.2.1 n)))

private lemma native_mass_finite
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (t : K) (u v : V) :
    vectorMetricFamilyMass q g hb hA t
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u))
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)) =
        vectorGalerkinMass (g t.val) J hJ u v := by
  have ht (z : V) :
      vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ z)) =
      smoothToTensorH1Compl (g t.val) 1 0 (vectorCoreToTensorH1 (g t.val) J hJ z) :=
    vectorH1MetricEquiv_core q (g t.val) (hb t.val t.property) (hA t.val t.property) _
  change ⟪TensorH1ComplToTensorL2 (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u))),
    TensorH1ComplToTensorL2 (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)))⟫_ℝ = _
  rw [ht, ht, TensorH1ComplToTensorL2_vectorCoreToTensorH1,
    TensorH1ComplToTensorL2_vectorCoreToTensorH1, inner_vectorCoreToTensor]
  rfl

private theorem finite_initial_identity
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T R C B KR : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -R ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) (u : TensorL2 1 0 (S.family.metric c))
    (z : V) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let γ := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
    let X := fun t => smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (γ t))
    let zH := smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ z)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    (∫ t, deriv η t * m (pt t) (X t) zH + η t * f (pt t) (X t) zH ∂ν) =
      -η 0 * ⟪u, TensorH1ComplToTensorL2 q 1 0 zH⟫_ℝ := by
  intro q g ν pt γ X zH m f
  have ht := vectorGalerkinPath_weak_identity S hS J hJ hJi hT hreg hscalar u z η hη
  dsimp only at ht
  have he := ht.2.2.2.2.2.1
  simp only [hηT, zero_mul, zero_sub, sub_zero, vectorGalerkinPath_initial,
    vectorL2ProjectionCoeff_normal] at he
  have heq : (fun t => deriv η t * m (pt t) (X t) zH + η t * f (pt t) (X t) zH) =ᵐ[ν]
      (fun t => deriv η t * vectorGalerkinMass (g t) J hJ (γ t) z + η t *
        ((∫ x, ricciTensor (g t) x (J (γ t) x) (J z x)
          ∂riemannianVolumeMeasure I M (g t)) - vectorDirichletForm (g t) J hJ (γ t) z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [m, f, X, zH, pt]
    rw [projIcc_of_mem hT.le ht, native_mass_finite, vectorMetricFamilyFlux_finite,
      vectorGalerkinDualDerivative_apply]
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc] at he
  calc
    _ = _ := integral_congr_ae heq
    _ = -η 0 * ⟪u, vectorCoreToL2 q J hJ z⟫_ℝ := by
      simpa only [neg_mul] using he.symm
    _ = _ := by
      rw [show zH = smoothToTensorH1Compl q 1 0
        (vectorCoreToTensorH1 q J hJ z) from rfl, TensorH1ComplToTensorL2_vectorCoreToTensorH1]
      rfl

theorem exists_native_vector_weak_pde
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T R C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -R ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
      ∃ W : Lp (TensorH1Compl q 1 0) 2 ν, ‖W‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∀ (z : TensorH1Compl q 1 0) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
          Integrable (fun t => deriv η t * m (pt t) (W t) z) ν ∧
          Integrable (fun t => η t * f (pt t) (W t) z) ν ∧
          (∫ t, deriv η t * m (pt t) (W t) z + η t * f (pt t) (W t) z ∂ν) =
            -η 0 * ⟪u, TensorH1ComplToTensorL2 q 1 0 z⟫_ℝ := by
  intro q g ν pt m f
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorMetricFamilyFlux_continuous q g hb hA hR hg hreg hKR
  obtain ⟨L, _, hL⟩ := vectorMetricFamilyFlux_bound q g hb hA hR hKR
  have hmB := fun t a b => (hL t a b).1
  have hfB := fun t a b => (hL t a b).2.2
  obtain ⟨U, J, hJ, hF, hproj⟩ := exists_vectorH1Projection_family q
  have hJi := hF.2.2.1
  have hH := hF.2.2.2.1
  obtain ⟨A, hA1, hlimit⟩ := exists_vectorGalerkinH1_weak_limit S hS hT hreg hscalar hb hA
  refine ⟨A, hA1, fun u => ?_⟩
  let F := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar u
  let X := fun n t => smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q (J n) (hJ n) (F n t))
  obtain ⟨hX, W, σ, hσ, hw, hlo, hhi⟩ := hlimit (fun n => vectorH1CountableSpan q U n) J hJ hJi u
  let Y : ℕ → Lp (TensorH1Compl q 1 0) 2 ν := fun n => (hX n).toLp (X n)
  change ∀ ℓ : Lp (TensorH1Compl q 1 0) 2 ν →L[ℝ] ℝ,
    Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ W)) at hw
  refine ⟨W, hlo.trans hhi, fun z η hη hηT => ?_⟩
  have hθ₀ : MemLp η 2 ν :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc hη.continuous.continuousOn 2
  have hθ₁ : MemLp (deriv η) 2 ν :=
    ContinuousOn.memLp_restrict_compact isCompact_Icc hη.continuous_deriv_one.continuousOn 2
  let ℓm := VectorWeakPDEAux.weightedTestIntegral m hc.1 hmB pt continuous_projIcc
    ν (deriv η) hθ₁ W
  let ℓf := VectorWeakPDEAux.weightedTestIntegral f hc.2.2 hfB pt continuous_projIcc
    ν η hθ₀ W
  let ℓi := (innerSL ℝ u).comp (TensorH1ComplToTensorL2 q 1 0)
  let ℓ := ℓm + ℓf + η 0 • ℓi
  have hmi (v : TensorH1Compl q 1 0) :
      Integrable (fun t => deriv η t * m (pt t) (W t) v) ν :=
    VectorWeakPDEAux.pair_integrable m hc.1 hmB pt continuous_projIcc ν (deriv η) hθ₁ W v
  have hfi (v : TensorH1Compl q 1 0) :
      Integrable (fun t => η t * f (pt t) (W t) v) ν :=
    VectorWeakPDEAux.pair_integrable f hc.2.2 hfB pt continuous_projIcc ν η hθ₀ W v
  have he (v : TensorH1Compl q 1 0) :
      ℓ v = (∫ t, deriv η t * m (pt t) (W t) v + η t * f (pt t) (W t) v ∂ν) +
        η 0 * ⟪u, TensorH1ComplToTensorL2 q 1 0 v⟫_ℝ := by
    change (∫ t, deriv η t * m (pt t) (W t) v ∂ν) +
      (∫ t, η t * f (pt t) (W t) v ∂ν) + η 0 * ⟪u, _⟫_ℝ = _
    rw [integral_add (hmi v) (hfi v)]
    rfl
  have hfixed (k : ℕ) (v : vectorH1CountableSpan q U k) : ℓ v.val = 0 := by
    have hp := smooth_time_test_passage q g hg hT hreg hb hA hR hKR
      (fun n => Y (σ n)) W hw η hη v.val
    dsimp only at hp
    have hev : ∀ᶠ n in atTop,
        (∫ t, deriv η t * m (pt t) (Y (σ n) t) v.val +
          η t * f (pt t) (Y (σ n) t) v.val ∂ν) =
        -η 0 * ⟪u, TensorH1ComplToTensorL2 q 1 0 v.val⟫_ℝ := by
      filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
      let vn : vectorH1CountableSpan q U (σ n) :=
        Submodule.inclusion (vectorH1CountableSpan_mono q U hn) v
      have hi := finite_initial_identity S hS hT hreg hscalar hb hA hR
        (J (σ n)) (hJ (σ n)) (hJi (σ n)) u vn η hη hηT
      dsimp only at hi
      rw [hH (σ n) vn] at hi
      change (∫ t, deriv η t * m (pt t) (X (σ n) t) v.val +
          η t * f (pt t) (X (σ n) t) v.val ∂ν) =
        -η 0 * ⟪u, TensorH1ComplToTensorL2 q 1 0 v.val⟫_ℝ at hi
      apply Eq.trans (b := ∫ t, deriv η t * m (pt t) (X (σ n) t) v.val +
        η t * f (pt t) (X (σ n) t) v.val ∂ν) ?_ hi
      apply integral_congr_ae
      filter_upwards [(hX (σ n)).coeFn_toLp] with t ht
      change Y (σ n) t = X (σ n) t at ht
      rw [ht]
    have hid : (∫ t, deriv η t * m (pt t) (W t) v.val +
        η t * f (pt t) (W t) v.val ∂ν) =
        -η 0 * ⟪u, TensorH1ComplToTensorL2 q 1 0 v.val⟫_ℝ :=
      tendsto_nhds_unique hp.2.2
        (tendsto_const_nhds.congr' (Filter.Eventually.mono hev (fun _ h => h.symm)))
    rw [he, hid]
    ring
  have hz : Tendsto (fun n => ℓ (vectorH1Projection q U n z)) atTop (𝓝 (ℓ z)) :=
    (ℓ.continuous.tendsto z).comp (hproj z).1
  have hzero (n : ℕ) : ℓ (vectorH1Projection q U n z) = 0 :=
    hfixed n (vectorH1ProjectionCoeff q U n z)
  have hℓz : ℓ z = 0 := tendsto_nhds_unique hz
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hzero n).symm)))
  refine ⟨hmi z, hfi z, ?_⟩
  rw [he] at hℓz
  linarith

end DifferentialGeometry.PDE.RicciFlow
