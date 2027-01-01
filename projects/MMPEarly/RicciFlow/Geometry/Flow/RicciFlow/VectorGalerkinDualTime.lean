/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinWeakIdentity
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import DifferentialGeometry.Analysis.Integration.Lp.Compact
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Physical finite-dual time estimates

Quadratic Ricci control and physical integral Schwarz inequalities control the actual
Ricci-minus-Dirichlet derivative in the finite coefficient dual. All time estimates
retain their closed slab and explicit common physical constants.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem bilin_abs_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R Q : X →L[ℝ] X →L[ℝ] ℝ) (hR : ∀ u z, R u z = R z u)
    {K : ℝ} (h : ∀ v, |R v v| ≤ K * Q v v) (u z : X) :
    |R u z| ^ 2 ≤ K ^ 2 * Q u u * Q z z := by
  have hp : ∀ a : ℝ, 0 ≤ (K * Q z z) * (a * a) + (-2 * R u z) * a + K * Q u u := by
    intro a
    have h₁ := (le_abs_self (R (u + a • z) (u + a • z))).trans (h (u + a • z))
    have h₂ := (neg_le_abs (R (u - a • z) (u - a • z))).trans (h (u - a • z))
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
      smul_eq_mul, hR z u] at h₁ h₂
    nlinarith
  have hd := discrim_le_zero hp
  rw [discrim] at hd
  rw [sq_abs]
  nlinarith

private theorem compact_vector_pair_domains
    (g : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    Integrable (fun x => g.inner x (U x) (W x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun W x).toLinearMap) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => ricciTensor g x (U x) (W x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => metricScalarAt g x * g.inner x (U x) (W x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hg := metricFamilySmoothOn_stationary g (RealTimeInterval.univ 0)
  have he : Continuous (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun W x).toLinearMap) := by
    rw [← continuousOn_univ]
    exact (hg.covariantEnergyPair_jointContMDiffOn U W).continuousOn.comp
      (f := fun x : M => (x, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨mem_univ x, by simp [RealTimeInterval.univ]⟩)
  have hr : Continuous (fun x => ricciTensor g x (U x) (W x)) := by
    rw [← continuousOn_univ]
    exact (hg.ricciPair_continuousOn U W).comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hR : Continuous (fun x => metricScalarAt g x) := by
    rw [← continuousOn_univ]
    exact hg.metricScalar_continuousOn.comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hc : ∀ x ∉ tsupport (U : ∀ y, TangentSpace I y),
      (LeviCivita g).toFun U x = 0 := by
    intro x hx
    have h := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (U.contMDiff.mdifferentiable (by simp) x) (mdifferentiableAt_zeroSection ..)
      univ_mem (notMem_tsupport_iff_eventuallyEq.mp hx)
    change (LeviCivita g) U x = (LeviCivita g) 0 x at h
    simpa using h
  refine ⟨(contMDiff_metric_inner g U W).continuous.integrable_of_hasCompactSupport ?_,
    he.integrable_of_hasCompactSupport ?_, hr.integrable_of_hasCompactSupport ?_,
    (hR.mul (contMDiff_metric_inner g U W).continuous).integrable_of_hasCompactSupport ?_⟩
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (g.inner x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      rw [hc x hx]
      simp [MetricFiberData.inner]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (ricciTensor g x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      change metricScalarAt g x * g.inner x (U x) (W x) = 0
      rw [hz, (g.inner x).map_zero₂, mul_zero]

omit [I.Boundaryless] in
/-- Physical mass Schwarz uses the actual metric-volume pairing, without injectivity. -/
theorem vectorGalerkinMass_abs_sq_le (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u z : V) :
    |vectorGalerkinMass g J hJ u z| ^ 2 ≤
      vectorGalerkinMass g J hJ u u * vectorGalerkinMass g J hJ z z := by
  have hs : ∀ v w, vectorGalerkinMass g J hJ v w = vectorGalerkinMass g J hJ w v := by
    intro v w
    exact integral_congr_ae (Eventually.of_forall fun x => g.symm x _ _)
  have hn : ∀ v, 0 ≤ vectorGalerkinMass g J hJ v v := by
    intro v
    exact integral_nonneg fun x => metric_inner_self_nonneg g x (J v x)
  simpa using bilin_abs_sq_le (vectorGalerkinMass g J hJ) (vectorGalerkinMass g J hJ)
    hs (K := 1) (fun v => by rw [abs_of_nonneg (hn v), one_mul]) u z

/-- Physical covariant-gradient Schwarz uses the actual Hom metric and volume. -/
theorem vectorDirichletForm_abs_sq_le (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u z : V) :
    |vectorDirichletForm g J hJ u z| ^ 2 ≤
      vectorDirichletForm g J hJ u u * vectorDirichletForm g J hJ z z := by
  have hs : ∀ v w, vectorDirichletForm g J hJ v w = vectorDirichletForm g J hJ w v := by
    intro v w
    simp only [vectorDirichletForm_apply]
    apply integral_congr_ae
    filter_upwards with x
    exact MetricFiberData.inner_comm _ _ _
  have hn : ∀ v, 0 ≤ vectorDirichletForm g J hJ v v := by
    intro v
    rw [vectorDirichletForm_apply]
    exact integral_nonneg fun x => MetricFiberData.inner_nonneg _ _
  simpa using bilin_abs_sq_le (vectorDirichletForm g J hJ) (vectorDirichletForm g J hJ)
    hs (K := 1) (fun v => by rw [abs_of_nonneg (hn v), one_mul]) u z

private def vectorRicciForm (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u z => ∫ x, ricciTensor g x (J u x) (J z x) ∂riemannianVolumeMeasure I M g)
    (fun u v z => by
      simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply,
        (ricciTensor g _).map_add₂]
      exact integral_add (compact_vector_pair_domains g (J u) (J z) (hJ u)).2.2.1
        (compact_vector_pair_domains g (J v) (J z) (hJ v)).2.2.1)
    (fun a u z => by
      simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
        (ricciTensor g _).map_smul₂, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun u v z => by
      simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add]
      exact integral_add (compact_vector_pair_domains g (J u) (J v) (hJ u)).2.2.1
        (compact_vector_pair_domains g (J u) (J z) (hJ u)).2.2.1)
    (fun a u z => by
      simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
        smul_eq_mul]
      exact integral_const_mul _ _)).toContinuousBilinearMap

omit [SigmaCompactSpace M] in
/-- A physical quadratic Ricci bound controls the mixed pairing with coefficient one. -/
theorem abs_ricciTensor_le_of_quadratic (g : SmoothRiemannianMetric I M)
    {K : ℝ} (hK : 0 ≤ K)
    (hRic : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (x : M) (v w : TangentSpace I x) :
    |ricciTensor g x v w| ≤ K * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  have hb := bilin_abs_sq_le (ricciTensor g x) (g.inner x)
    (ricciTensor_symm g x) (hRic x) v w
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  simpa only [mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g x v),
    Real.sq_sqrt (metric_inner_self_nonneg g x w)] using hb

/-- The actual integrated Ricci pairing satisfies physical mass Schwarz under a quadratic bound. -/
theorem integral_ricci_abs_sq_le (g : SmoothRiemannianMetric I M)
    {K : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u z : V) :
    |∫ x, ricciTensor g x (J u x) (J z x) ∂riemannianVolumeMeasure I M g| ^ 2 ≤
      K ^ 2 * vectorGalerkinMass g J hJ u u * vectorGalerkinMass g J hJ z z := by
  have hs : ∀ v w, vectorRicciForm g J hJ v w = vectorRicciForm g J hJ w v := by
    intro v w
    exact integral_congr_ae (Eventually.of_forall fun x => ricciTensor_symm g x _ _)
  have hd : ∀ v, |vectorRicciForm g J hJ v v| ≤ K * vectorGalerkinMass g J hJ v v := by
    intro v
    obtain ⟨hm, _, hr, _⟩ := compact_vector_pair_domains g (J v) (J v) (hJ v)
    change |∫ x, ricciTensor g x (J v x) (J v x) ∂riemannianVolumeMeasure I M g| ≤
      K * ∫ x, g.inner x (J v x) (J v x) ∂riemannianVolumeMeasure I M g
    apply abs_le.mpr
    constructor
    · have hi := integral_mono (hm.const_mul (-K)) hr (fun x => by
        simpa only [neg_mul] using (abs_le.mp (hRic x (J v x))).1)
      simpa only [neg_mul, integral_neg, integral_const_mul] using hi
    · have hi := integral_mono hr (hm.const_mul K) (fun x => (abs_le.mp (hRic x (J v x))).2)
      simpa only [integral_const_mul] using hi
  exact bilin_abs_sq_le (vectorRicciForm g J hJ) (vectorGalerkinMass g J hJ) hs hd u z

/-- The finite dual derivative is the actual Ricci integral minus the covariant Dirichlet form. -/
def vectorGalerkinDualDerivative (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u : V) : V →L[ℝ] ℝ :=
  vectorRicciForm g J hJ u - vectorDirichletForm g J hJ u

/-- Evaluation fixes the finite dual derivative to its physical Ricci-minus-Dirichlet formula. -/
@[simp] theorem vectorGalerkinDualDerivative_apply (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u z : V) :
    vectorGalerkinDualDerivative g J hJ u z =
      (∫ x, ricciTensor g x (J u x) (J z x) ∂riemannianVolumeMeasure I M g) -
        vectorDirichletForm g J hJ u z := rfl

private theorem clm_norm_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ z, |f z| ^ 2 ≤ a * ‖z‖ ^ 2) : ‖f‖ ^ 2 ≤ a := by
  have hb : ‖f‖ ≤ Real.sqrt a := by
    apply f.opNorm_le_bound (Real.sqrt_nonneg _)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [Real.norm_eq_abs, mul_pow, Real.sq_sqrt ha] using hf z
  simpa only [Real.sq_sqrt ha] using
    (sq_le_sq₀ (norm_nonneg f) (Real.sqrt_nonneg a)).mpr hb

/-- Physical quadratic/test bounds control the actual finite-dual derivative, without coercivity. -/
theorem vectorGalerkinDualDerivative_norm_sq_le (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {K A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hRic : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (hm : ∀ z : V, vectorGalerkinMass g J hJ z z ≤ A * ‖z‖ ^ 2)
    (he : ∀ z : V, vectorDirichletForm g J hJ z z ≤ C * ‖z‖ ^ 2) (u : V) :
    ‖vectorGalerkinDualDerivative g J hJ u‖ ^ 2 ≤
      2 * K ^ 2 * A * vectorGalerkinMass g J hJ u u +
        2 * C * vectorDirichletForm g J hJ u u := by
  have hm0 : 0 ≤ vectorGalerkinMass g J hJ u u :=
    integral_nonneg fun x => metric_inner_self_nonneg g x (J u x)
  have he0 : 0 ≤ vectorDirichletForm g J hJ u u := by
    rw [vectorDirichletForm_apply]
    exact integral_nonneg fun x => MetricFiberData.inner_nonneg _ _
  apply clm_norm_sq_le _ (by positivity)
  intro z
  have hr := (integral_ricci_abs_sq_le g hRic J hJ u z).trans
    (mul_le_mul_of_nonneg_left (hm z) (mul_nonneg (sq_nonneg K) hm0))
  have hh := (vectorDirichletForm_abs_sq_le g J hJ u z).trans
    (mul_le_mul_of_nonneg_left (he z) he0)
  rw [vectorGalerkinDualDerivative_apply, sq_abs]
  rw [sq_abs] at hr hh
  nlinarith [sq_nonneg ((∫ x, ricciTensor g x (J u x) (J z x)
    ∂riemannianVolumeMeasure I M g) + vectorDirichletForm g J hJ u z)]

omit [I.Boundaryless] in
/-- The physical mass functional is controlled by the supplied test mass bound. -/
theorem vectorGalerkinMass_norm_le (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ z : V, vectorGalerkinMass g J hJ z z ≤ A * ‖z‖ ^ 2) (u : V) :
    ‖vectorGalerkinMass g J hJ u‖ ≤ Real.sqrt A * Real.sqrt (vectorGalerkinMass g J hJ u u) := by
  have hm0 : 0 ≤ vectorGalerkinMass g J hJ u u :=
    integral_nonneg fun x => metric_inner_self_nonneg g x (J u x)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hm0]
  apply clm_norm_sq_le _ (mul_nonneg hA hm0)
  intro z
  have h := (vectorGalerkinMass_abs_sq_le g J hJ u z).trans
    (mul_le_mul_of_nonneg_left (hm z) hm0)
  nlinarith

/-- The physical dual mass of any actual finite solution has the constructed right derivative.
    Continuity includes the terminal endpoint; differentiability does not require that endpoint. -/
theorem IsReversedVectorGalerkinOn.dual_regularity
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)}
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {γ : ℝ → V} (hγ : IsReversedVectorGalerkinOn S J hJ c T γ) :
    ContinuousOn (fun t => vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t))
      (Icc (0 : ℝ) T) ∧
    ContinuousOn (fun t => vectorGalerkinDualDerivative (S.family.metric (c - t)) J hJ (γ t))
      (Icc (0 : ℝ) T) ∧
    ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun s => vectorGalerkinMass (S.family.metric (c - s)) J hJ (γ s))
        (vectorGalerkinDualDerivative (S.family.metric (c - t)) J hJ (γ t)) (Ici (0 : ℝ)) t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [continuousOn_clm_apply]
    intro z
    exact (hγ.weak_identity hS hT hreg z).2.1
  · rw [continuousOn_clm_apply]
    intro z
    exact (hγ.weak_identity hS hT hreg z).2.2.2.1.sub
      (hγ.weak_identity hS hT hreg z).2.2.1
  · intro t ht
    apply hasDerivWithinAt_clm_apply.mpr
    intro z
    exact hγ.hasDerivWithinAt_mass_pairing hS ht (hreg t ⟨ht.1, ht.2.le⟩) z

private theorem time_dual_ftc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {m d : ℝ → X} {T : ℝ}
    (hm : ContinuousOn m (Icc (0 : ℝ) T)) (hd : ContinuousOn d (Icc (0 : ℝ) T))
    (hder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt m (d t) (Ici (0 : ℝ)) t)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable d volume s t ∧ m t - m s = ∫ τ in s..t, d τ := by
  have hsub : uIcc s t ⊆ Icc (0 : ℝ) T := uIcc_subset_Icc hs ht
  have hi : IntervalIntegrable d volume s t := (hd.mono hsub).intervalIntegrable
  refine ⟨hi, (intervalIntegral.integral_eq_sub_of_hasDeriv_right (hm.mono hsub) ?_ hi).symm⟩
  intro x hx
  have hx0 : 0 ≤ x := (le_min hs.1 ht.1).trans hx.1.le
  have hxT : x < T := hx.2.trans_le (max_le hs.2 ht.2)
  exact (hder x ⟨hx0, hxT⟩).mono (fun y hy => hx0.trans hy.le)

private theorem time_dual_holder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {m d : ℝ → X} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hm : ContinuousOn m (Icc (0 : ℝ) T)) (hd : ContinuousOn d (Icc (0 : ℝ) T))
    (hder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt m (d t) (Ici (0 : ℝ)) t)
    (hb : (∫ τ in (0 : ℝ)..T, ‖d τ‖ ^ 2) ≤ R ^ 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖m t - m s‖ ≤ R * Real.sqrt |t - s| := by
  have hordered {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb' : b ∈ Icc (0 : ℝ) T)
      (hab : a ≤ b) : ‖m b - m a‖ ≤ R * Real.sqrt (b - a) := by
    have hdab := hd.mono (Icc_subset_Icc ha.1 hb'.2)
    have hcs := DifferentialGeometry.Analysis.integral_sq_le_measure_mul_integral_sq
      (ContinuousOn.memLp_restrict_compact (μ := volume) isCompact_Icc hdab 2).norm
    have hmeasure : (volume.restrict (Icc a b)).real univ = b - a := by
      rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [hmeasure, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hcs
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := d) hab
    rw [← (time_dual_ftc hm hd hder ha hb').2] at hnorm
    have hnonneg : 0 ≤ ∫ τ in a..b, ‖d τ‖ :=
      intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hnorm
    have hi : IntervalIntegrable (fun τ => ‖d τ‖ ^ 2) volume 0 T :=
      (hd.norm.pow 2).intervalIntegrable_of_Icc hT
    have hmono := intervalIntegral.integral_mono_interval ha.1 hab hb'.2
      (Eventually.of_forall fun τ => sq_nonneg ‖d τ‖) hi
    have hupper := hmono.trans hb
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]
    have hprod := mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr hab)
    nlinarith [hsq.trans hcs]
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hordered hs ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hordered ht hs hts

/-- Physical finite-dual estimates with exact spatial and temporal domains.
    The producer below uses the native path and the actual Ricci-minus-Dirichlet derivative. -/
def VectorGalerkinDualTimeBounds
    (S : SolutionOn (I := I) (M := M) D)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (c T B K A C : ℝ)
    (F : TensorL2 1 0 (S.family.metric c) → ℝ → V)
    (d : TensorL2 1 0 (S.family.metric c) → ℝ → V →L[ℝ] ℝ) : Prop :=
  let g := fun t => S.family.metric (c - t)
  let m := fun u t => vectorGalerkinMass (g t) J hJ (F u t)
  let mass := fun u t => vectorGalerkinMass (g t) J hJ (F u t) (F u t)
  let energy := fun u t => vectorDirichletForm (g t) J hJ (F u t) (F u t)
  let E0 := Real.exp (max B 0 * T)
  let E1 := (1 + max B 0 * T * E0) / 2
  let L := 2 * K ^ 2 * A * T * E0 + 2 * C * E1
  0 ≤ E0 ∧ 0 ≤ E1 ∧ 0 ≤ L ∧
  (∀ u t z, d u t z =
    (∫ x, ricciTensor (g t) x (J (F u t) x) (J z x)
      ∂riemannianVolumeMeasure I M (g t)) - vectorDirichletForm (g t) J hJ (F u t) z) ∧
  (∀ (u : TensorL2 1 0 (S.family.metric c)),
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z : V,
      Integrable (fun x => (g t).inner x (J (F u t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => (MetricFiberData.hom (tangentMetricData (g t) x).metric
        (tangentMetricData (g t) x).metric).inner
        ((LeviCivita (g t)).toFun (J (F u t)) x).toLinearMap
        ((LeviCivita (g t)).toFun (J z) x).toLinearMap)
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => ricciTensor (g t) x (J (F u t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => metricScalarAt (g t) x *
        (g t).inner x (J (F u t) x) (J z x)) (riemannianVolumeMeasure I M (g t))) ∧
    ContinuousOn (m u) (Icc (0 : ℝ) T) ∧
    ContinuousOn (d u) (Icc (0 : ℝ) T) ∧
    (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (m u) (d u t) (Ici (0 : ℝ)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      ‖d u t‖ ^ 2 ≤ 2 * K ^ 2 * A * mass u t + 2 * C * energy u t) ∧
    IntervalIntegrable (d u) volume 0 T ∧
    IntervalIntegrable (fun t => ‖d u t‖ ^ 2) volume 0 T ∧
    IntervalIntegrable (mass u) volume 0 T ∧
    IntervalIntegrable (energy u) volume 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, mass u t ≤ E0 * ‖u‖ ^ 2) ∧
    (∫ t in (0 : ℝ)..T, energy u t) ≤ E1 * ‖u‖ ^ 2 ∧
    (∫ t in (0 : ℝ)..T, ‖d u t‖ ^ 2) ≤ L * ‖u‖ ^ 2 ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (d u) volume s t ∧
      m u t - m u s = ∫ τ in s..t, d u τ) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖m u t - m u s‖ ≤ Real.sqrt L * ‖u‖ * Real.sqrt |t - s|) ∧
    (∀ z : V, m u 0 z = ⟪u, vectorCoreToL2 (S.family.metric c) J hJ z⟫_ℝ) ∧
    ‖m u 0‖ ≤ Real.sqrt A * ‖u‖ ∧
    ∀ t ∈ Icc (0 : ℝ) T, ‖m u t‖ ≤ Real.sqrt A * Real.sqrt E0 * ‖u‖) ∧
  ∀ (u v : TensorL2 1 0 (S.family.metric c)),
    (∀ t ∈ Icc (0 : ℝ) T, m u t - m v t = m (u - v) t ∧
      d u t - d v t = d (u - v) t) ∧
    IntervalIntegrable (fun t => ‖d u t - d v t‖ ^ 2) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ‖d u t - d v t‖ ^ 2) ≤ L * ‖u - v‖ ^ 2 ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun τ => d u τ - d v τ) volume s t ∧
      (m u t - m v t) - (m u s - m v s) = ∫ τ in s..t, d u τ - d v τ) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖(m u t - m v t) - (m u s - m v s)‖ ≤
        Real.sqrt L * ‖u - v‖ * Real.sqrt |t - s|) ∧
    (∀ z : V, (m u 0 - m v 0) z = ⟪u - v, vectorCoreToL2 (S.family.metric c) J hJ z⟫_ℝ) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ‖m u t - m v t‖ ≤ Real.sqrt A * Real.sqrt E0 * ‖u - v‖

/-- Native finite evolution has physical dual time estimates with explicit dimension-independent
    constants. The constructed derivative is the actual Ricci-minus-Dirichlet functional. -/
theorem vectorGalerkinPath_dual_time
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {c T B K A C : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v)
    (hMass : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : V,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ z z ≤ A * ‖z‖ ^ 2)
    (hEnergy : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : V,
      vectorDirichletForm (S.family.metric (c - t)) J hJ z z ≤ C * ‖z‖ ^ 2) :
    VectorGalerkinDualTimeBounds S J hJ c T B K A C
      (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar)
      (fun u t => vectorGalerkinDualDerivative (S.family.metric (c - t)) J hJ
        (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u t)) := by
  let F := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar
  let g := fun t => S.family.metric (c - t)
  let m := fun u t => vectorGalerkinMass (g t) J hJ (F u t)
  let d := fun u t => vectorGalerkinDualDerivative (g t) J hJ (F u t)
  let mass := fun u t => vectorGalerkinMass (g t) J hJ (F u t) (F u t)
  let energy := fun u t => vectorDirichletForm (g t) J hJ (F u t) (F u t)
  let E0 := Real.exp (max B 0 * T)
  let E1 := (1 + max B 0 * T * E0) / 2
  let L := 2 * K ^ 2 * A * T * E0 + 2 * C * E1
  have hE0 : 0 ≤ E0 := (Real.exp_pos _).le
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hKsq : 0 ≤ K ^ 2 := by simpa only [pow_two] using mul_nonneg hK hK
  have hL : 0 ≤ L := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKsq) hA) hT.le) hE0)
    (mul_nonneg (mul_nonneg (by norm_num) hC) hE1)
  have hsingle : ∀ (u : TensorL2 1 0 (S.family.metric c)),
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z : V,
      Integrable (fun x => (g t).inner x (J (F u t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => (MetricFiberData.hom (tangentMetricData (g t) x).metric
        (tangentMetricData (g t) x).metric).inner
        ((LeviCivita (g t)).toFun (J (F u t)) x).toLinearMap
        ((LeviCivita (g t)).toFun (J z) x).toLinearMap)
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => ricciTensor (g t) x (J (F u t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => metricScalarAt (g t) x *
        (g t).inner x (J (F u t) x) (J z x)) (riemannianVolumeMeasure I M (g t))) ∧
    ContinuousOn (m u) (Icc (0 : ℝ) T) ∧
    ContinuousOn (d u) (Icc (0 : ℝ) T) ∧
    (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (m u) (d u t) (Ici (0 : ℝ)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      ‖d u t‖ ^ 2 ≤ 2 * K ^ 2 * A * mass u t + 2 * C * energy u t) ∧
    IntervalIntegrable (d u) volume 0 T ∧
    IntervalIntegrable (fun t => ‖d u t‖ ^ 2) volume 0 T ∧
    IntervalIntegrable (mass u) volume 0 T ∧
    IntervalIntegrable (energy u) volume 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, mass u t ≤ E0 * ‖u‖ ^ 2) ∧
    (∫ t in (0 : ℝ)..T, energy u t) ≤ E1 * ‖u‖ ^ 2 ∧
    (∫ t in (0 : ℝ)..T, ‖d u t‖ ^ 2) ≤ L * ‖u‖ ^ 2 ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (d u) volume s t ∧
      m u t - m u s = ∫ τ in s..t, d u τ) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖m u t - m u s‖ ≤ Real.sqrt L * ‖u‖ * Real.sqrt |t - s|) ∧
    (∀ z : V, m u 0 z = ⟪u, vectorCoreToL2 (S.family.metric c) J hJ z⟫_ℝ) ∧
    ‖m u 0‖ ≤ Real.sqrt A * ‖u‖ ∧
    ∀ t ∈ Icc (0 : ℝ) T, ‖m u t‖ ≤ Real.sqrt A * Real.sqrt E0 * ‖u‖ := by
    intro u
    have hγ := vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u
    obtain ⟨hm, hd, hder⟩ := hγ.dual_regularity hS hT hreg
    change ContinuousOn (m u) (Icc (0 : ℝ) T) at hm
    change ContinuousOn (d u) (Icc (0 : ℝ) T) at hd
    change ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (m u) (d u t) (Ici (0 : ℝ)) t at hder
    have hMc : ContinuousOn (mass u) (Icc (0 : ℝ) T) := hm.clm_apply hγ.1
    have hHc : ContinuousOn (energy u) (Icc (0 : ℝ) T) := by
      have hf := vectorDirichletForm_continuousOn hS.smoothMetric
        (K := D.regular) Subset.rfl J hJ
      exact ((hf.comp (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
        hγ.1).clm_apply hγ.1
    have hiD := hd.intervalIntegrable_of_Icc (μ := volume) hT.le
    have hiSq : IntervalIntegrable (fun t => ‖d u t‖ ^ 2) volume 0 T :=
      (hd.norm.pow 2).intervalIntegrable_of_Icc hT.le
    have hiM := hMc.intervalIntegrable_of_Icc (μ := volume) hT.le
    have hiH := hHc.intervalIntegrable_of_Icc (μ := volume) hT.le
    have hpoint : ∀ t ∈ Icc (0 : ℝ) T,
        ‖d u t‖ ^ 2 ≤ 2 * K ^ 2 * A * mass u t + 2 * C * energy u t :=
      fun t ht => vectorGalerkinDualDerivative_norm_sq_le (g t) J hJ hA hC
        (hRic t ht) (hMass t ht) (hEnergy t ht) (F u t)
    have hn := (exists_reversed_vectorGalerkin_from_completed_initial_norm
      S hS J hJ hJi hT hreg hscalar u).choose_spec.2.2.2
    have hMb : ∀ t ∈ Icc (0 : ℝ) T, mass u t ≤ E0 * ‖u‖ ^ 2 := by
      intro t ht
      have he : Real.exp (B * t) ≤ E0 := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_max_left B 0) ht.1).trans
          (mul_le_mul_of_nonneg_left ht.2 hB))
      exact (hn.1 t ht).trans (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (sq_nonneg ‖u‖))
    have hHb : (∫ t in (0 : ℝ)..T, energy u t) ≤ E1 * ‖u‖ ^ 2 := by
      have hb := hn.2.2 T ⟨hT.le, le_rfl⟩
      change 2 * (∫ t in (0 : ℝ)..T, energy u t) ≤
        ‖u‖ ^ 2 * (1 + max B 0 * T * E0) at hb
      dsimp only [E1]
      nlinarith
    have hMi : (∫ t in (0 : ℝ)..T, mass u t) ≤ T * (E0 * ‖u‖ ^ 2) := by
      have hi := intervalIntegral.integral_mono_on hT.le hiM
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => E0 * ‖u‖ ^ 2) volume 0 T)
        hMb
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi
    have hDi : (∫ t in (0 : ℝ)..T, ‖d u t‖ ^ 2) ≤ L * ‖u‖ ^ 2 := by
      have hi := intervalIntegral.integral_mono_on hT.le hiSq
        ((hiM.const_mul (2 * K ^ 2 * A)).add (hiH.const_mul (2 * C))) hpoint
      rw [intervalIntegral.integral_add (hiM.const_mul _) (hiH.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
      have hm' := mul_le_mul_of_nonneg_left hMi (show 0 ≤ 2 * K ^ 2 * A by positivity)
      have hh' := mul_le_mul_of_nonneg_left hHb (show 0 ≤ 2 * C by positivity)
      dsimp only [L]
      nlinarith
    have hinit : ∀ z : V, m u 0 z = ⟪u, vectorCoreToL2 (S.family.metric c) J hJ z⟫_ℝ := by
      intro z
      dsimp only [m, g, F]
      rw [sub_zero, vectorGalerkinPath_initial]
      exact vectorL2ProjectionCoeff_normal _ _ _ hJi u z
    have hinitMass : mass u 0 ≤ ‖u‖ ^ 2 := by
      dsimp only [mass, g, F]
      rw [sub_zero, vectorGalerkinPath_initial]
      exact vectorL2ProjectionCoeff_mass_le _ _ _ hJi u
    have hnorm : ∀ t ∈ Icc (0 : ℝ) T, ‖m u t‖ ≤ Real.sqrt A * Real.sqrt E0 * ‖u‖ := by
      intro t ht
      have hb := (vectorGalerkinMass_norm_le (g t) J hJ hA (hMass t ht) (F u t)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hMb t ht)) (Real.sqrt_nonneg A))
      simpa only [Real.sqrt_mul hE0, Real.sqrt_sq (norm_nonneg u), mul_assoc] using hb
    have hnorm0 : ‖m u 0‖ ≤ Real.sqrt A * ‖u‖ := by
      have hb := (vectorGalerkinMass_norm_le (g 0) J hJ hA (hMass 0 ⟨le_rfl, hT.le⟩)
        (F u 0)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinitMass) (Real.sqrt_nonneg A))
      simpa only [Real.sqrt_sq (norm_nonneg u)] using hb
    refine ⟨fun t _ z => compact_vector_pair_domains (g t) (J (F u t)) (J z) (hJ (F u t)),
      hm, hd, hder, hpoint, hiD, hiSq, hiM, hiH, hMb, hHb, hDi,
      fun s hs t ht => time_dual_ftc hm hd hder hs ht, ?_, hinit, hnorm0, hnorm⟩
    intro s hs t ht
    exact time_dual_holder hT.le (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg u))
      hm hd hder (by simpa only [mul_pow, Real.sq_sqrt hL] using hDi) hs ht
  refine ⟨hE0, hE1, hL, fun _ _ _ => rfl, hsingle, ?_⟩
  intro u v
  have hlinear : ∀ t ∈ Icc (0 : ℝ) T,
      m u t - m v t = m (u - v) t ∧ d u t - d v t = d (u - v) t := by
    intro t ht
    have hf : F (u - v) t = F u t - F v t :=
      (vectorGalerkinEvolution S J hJ hS hJi hT hreg hscalar ⟨t, ht⟩).map_sub u v
    refine ⟨?_, ?_⟩
    · dsimp only [m]
      rw [hf, map_sub]
    · dsimp only [d, vectorGalerkinDualDerivative]
      rw [hf, map_sub, map_sub]
      abel
  obtain ⟨_, _, _, _, _, _, hiSq, _, _, _, _, hDi, hFTC, hHolder, hinit, _, hnorm⟩ :=
    hsingle (u - v)
  have hEq : EqOn (fun t => d (u - v) t) (fun t => d u t - d v t) (Icc (0 : ℝ) T) :=
    fun t ht => (hlinear t ht).2.symm
  have hSqEq : EqOn (fun t => ‖d (u - v) t‖ ^ 2)
      (fun t => ‖d u t - d v t‖ ^ 2) (Icc (0 : ℝ) T) :=
    fun _ ht => congrArg (fun f : V →L[ℝ] ℝ => ‖f‖ ^ 2) (hEq ht)
  have hiDiff : IntervalIntegrable (fun t => ‖d u t - d v t‖ ^ 2) volume 0 T :=
    hiSq.congr (hSqEq.mono (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self))
  have hIntEq : (∫ t in (0 : ℝ)..T, ‖d u t - d v t‖ ^ 2) =
      ∫ t in (0 : ℝ)..T, ‖d (u - v) t‖ ^ 2 :=
    intervalIntegral.integral_congr (hSqEq.symm.mono (by rw [uIcc_of_le hT.le]))
  refine ⟨hlinear, hiDiff, hIntEq.trans_le hDi, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht
    have hi := (hFTC s hs t ht).1.congr
      (hEq.mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)))
    refine ⟨hi, ?_⟩
    rw [(hlinear t ht).1, (hlinear s hs).1, (hFTC s hs t ht).2]
    exact intervalIntegral.integral_congr (hEq.mono (uIcc_subset_Icc hs ht))
  · intro s hs t ht
    rw [(hlinear t ht).1, (hlinear s hs).1]
    exact hHolder s hs t ht
  · intro z
    rw [(hlinear 0 ⟨le_rfl, hT.le⟩).1]
    exact hinit z
  · intro t ht
    rw [(hlinear t ht).1]
    exact hnorm t ht

variable {W : ℕ → Type*} [∀ n, NormedAddCommGroup (W n)]
  [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]

/-- Arbitrary native finite trials share exactly their supplied physical constants.
    No trial-dependent coefficient bound is substituted for a uniform physical hypothesis. -/
theorem vectorGalerkinPath_dual_time_family
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : ∀ n, W n →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) {c T B K A C : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v)
    (hMass : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : W n,
      vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n) z z ≤ A * ‖z‖ ^ 2)
    (hEnergy : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : W n,
      vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n) z z ≤ C * ‖z‖ ^ 2) :
    ∀ n, VectorGalerkinDualTimeBounds S (J n) (hJ n) c T B K A C
      (vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar)
      (fun u t => vectorGalerkinDualDerivative (S.family.metric (c - t)) (J n) (hJ n)
        (vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar u t)) :=
  fun n => vectorGalerkinPath_dual_time S hS (J n) (hJ n) (hJi n) hT hreg hscalar
    hK hA hC hRic (hMass n) (hEnergy n)

end DifferentialGeometry.PDE.RicciFlow
end
