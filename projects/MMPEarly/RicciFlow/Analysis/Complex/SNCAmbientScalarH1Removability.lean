/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SNCSectionVolumeNull
import RicciFlow.Analysis.Complex.GeometricSNCCutoffH1
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-! Minimal scalar H¹ restriction across an SNC divisor for a smooth ambient metric. -/

noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Bundle Manifold ContDiff Topology BigOperators RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.MixedLogCapacity
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.MixedMass
open ContinuousAlternatingMap
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
open DifferentialGeometry.ComplexDifferential.FiniteSNCChartCover
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.ComplexDifferential.SNCAmbientScalarH1Removability

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The existing actual compact scalar core, with its native completion map. -/
def core (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0)
private theorem core_sub_norm_sq (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hfc : HasCompactSupport f)
    (hhc : HasCompactSupport h) :
    ‖core g f hf hfc - core g h hh hhc‖ ^ 2 =
      (∫ x, (f x - h x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, normGradSqFun g (fun y => f y - h y) x ∂riemannianVolumeMeasure I M g := by
  let Sf : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
  let Sh : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g h hh hhc⟩
  change ‖smoothToTensorH1Compl g 0 0 Sf - smoothToTensorH1Compl g 0 0 Sh‖ ^ 2 = _
  rw [← map_sub, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  have hs : TensorRSField.scalar0 (Sf - Sh).toCcTensor.toSection =
      fun x => f x - h x := by
    simp only [SmoothCcTensorH1.toCcTensor_sub, SmoothCcTensor.toSection_sub,
      TensorRSField.scalar0_sub, Sf, Sh, SmoothCcTensor.scalar0_ofScalar]
    rfl
  rw [hs]
  simp only [pow_two, normGradSqFun]


omit [I.Boundaryless] in
private lemma scalar_sq_integrable (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc).integrable_sq

private lemma gradient_integrable (g q : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => q.inner x (gradFun q f x) (gradFun q f x))
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Z := gradG q ⟨f, hf⟩
  have hc := TangentBundle.continuous_g_inner_of_smooth_sections q Z Z
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hn
  have hz : gradFun q f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset q f hne)
  apply hx
  change q.inner x (gradFun q f x) (gradFun q f x) = 0
  rw [hz]
  simp


end Core

section OpenRestriction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem gradient_restrict (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : M → ℝ) (x : U) :
    gradFun (g.restrictOpen U) (fun y : U => f y.val) x = gradFun g f x.val := by
  apply metricFlatLinear_injective g x.val
  apply LinearMap.ext
  intro v
  change (g.restrictOpen U).inner x
    (gradFun (g.restrictOpen U) (fun y : U => f y.val) x) v =
    g.inner x.val (gradFun g f x.val) v
  erw [inner_gradFun, inner_gradFun]
  rw [mfderiv_restrict_open]
  rfl

variable [I.Boundaryless] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private theorem open_volume_map_eq (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (hU : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U)) =
      riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  rw [map_riemannianVolumeMeasure_restrictOpen g U,
    Measure.restrict_eq_self_of_ae_mem hU]

private theorem open_integral_eq (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (hU : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U)
    {f : M → ℝ} (hf : Integrable f (riemannianVolumeMeasure I M g)) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    Integrable (fun x : U => f x.val)
      (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
    (∫ x : U, f x.val ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
      ∫ x, f x ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hp : MeasurePreserving (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))
      (riemannianVolumeMeasure I M g) :=
    ⟨continuous_subtype_val.measurable, open_volume_map_eq g U hU⟩
  refine ⟨hp.integrable_comp_of_integrable hf, ?_⟩
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (hp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm

end OpenRestriction

private theorem localCut_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model (n + 2))} (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω) :
    tsupport (localCut n r hr) ⊆ Ω := by
  rw [(localCut n r hr).tsupport_eq]
  exact (Metric.closedBall_subset_closedBall hR.le).trans hb

private theorem physicalEnergy_eq_of_fderiv_eq {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ} (x : U)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1)))
    (hv : DifferentiableAt ℝ v (x : Model (n + 1)))
    (hd : fderiv ℝ u x = fderiv ℝ v x) : physicalEnergy g u x = physicalEnergy g v x := by
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (n.factorial : ℝ) ≠ 0)
    (density_pos g x.property).ne')
  rw [← weightedEnergy_eq_physicalEnergy hg x hu, ← weightedEnergy_eq_physicalEnergy hg x hv]
  simp only [weightedEnergy, hd]

private theorem continuous_physicalEnergy {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    {u : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    Continuous (fun x : U => physicalEnergy g u x) := by
  exact normGradSqFun_continuous (metricOnOpen g)
    (hu.contMDiffOn.comp_contMDiff
      (contMDiff_subtype_val (I := 𝓘(ℝ, Model (n + 1)))) (fun x => x.property))

private theorem localCut_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) {r : ℝ} (hr : 0 < r)
    (x : regularSet n Ω s) (hx : x ∈ UniformCrossingCapacity.innerRegion n Ω s r) :
    (localCut n r hr : Model (n + 2) → ℝ) =ᶠ[𝓝 (x : Model (n + 2))] fun _ => 1 := by
  apply (localCut n r hr).eventuallyEq_one_of_mem_ball
  simpa only [Metric.mem_ball, dist_zero_right, localCut,
    UniformCrossingCapacity.innerRegion, Set.mem_ofPred_eq] using hx

private theorem sectionError_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ) (x : regularSet n Ω s)
    (hx : x ∈ UniformCrossingCapacity.innerRegion n Ω s r) :
    SNCSectionCapacity.sectionError n s m a ψ r hr k x = localProfile n s m a ψ k x - 1 := by
  have hc := (localCut_inner s hr x hx).self_of_nhds
  simp only [SNCSectionCapacity.sectionError, SNCSectionCapacity.sectionCut, divisorCut,
    hc, one_mul, localProfile]

private theorem physicalEnergy_profile_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    (k : ℕ) (x : regularSet n Ω s)
    (hx : x ∈ UniformCrossingCapacity.innerRegion n Ω s r) :
    physicalEnergy g (SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) k) x =
      physicalEnergy g (localProfile n s m a ψ k) x := by
  have hc := SNCSectionCapacity.sectionCut_contDiff s m ha hψ
    (localCut n r hr).contDiff (localCut_subset hr hR hb) k
  have hxΩ := ((mem_regularSet_iff Ω s x).mp x.property).1
  have hp := ((localProfile_contDiffOn Ω s m ha hψ k).contDiffAt
    (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp)
  apply physicalEnergy_eq_of_fderiv_eq hg x (hc.differentiable (by simp) x) hp
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [localCut_inner s hr x hx] with y hy
  simp only [SNCSectionCapacity.sectionCut, divisorCut, hy, one_mul, localProfile]


private theorem local_signed_error :
  ∀ (B : ℝ), 1 ≤ B → ∀ (n : ℕ) (r R : ℝ), 0 < r → r < R → R ≤ 1 / 2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ), (∀ i ∈ s, 0 < m i) →
  ∀ (a : Model (n + 2) → ℂ) (ψ θ : Model (n + 2) → ℝ),
    ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
    ContDiffOn ℝ ∞ ψ Ω → ContDiffOn ℝ ∞ θ Ω →
    (∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R, θ x ^ 2 ≤ B) →
    let D := regularSet n Ω s
    let J := UniformCrossingCapacity.innerRegion n Ω s r
    let p := localProfile n s m a ψ
    let e := fun (k : ℕ) (x : Model (n + 2)) => θ x * (p k x - 1)
    (∀ (k : ℕ) (x : D), fderiv ℝ (e k) x =
      θ x • fderiv ℝ (p k) x + (p k x - 1) • fderiv ℝ θ x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : Type) (v : τ → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
      (∀ t, ContDiffOn ℝ ∞ (v t) Ω) → (∀ t, IsPSHOn (v t) Ω) →
      (∀ t x, x ∈ Metric.closedBall 0 R → |v t x| ≤ A) →
    ∀ g : τ → LocalMetric (n + 1) D,
      (∀ t, Hermitian (g t)) →
      (∀ t x, x ∈ (D : Set (Model (n + 2))) → fundamentalForm (g t) x = ddC (v t) x) →
      (∀ (t : τ) (k : ℕ),
        IntegrableOn (fun x : D => (p k x - 1)^2 * physicalEnergy (g t) θ x) J
          (physicalMeasure (g t)) ∧
        IntegrableOn (fun x : D => e k x ^ 2) J (physicalMeasure (g t)) ∧
        IntegrableOn (fun x : D => physicalEnergy (g t) (e k) x) J (physicalMeasure (g t)) ∧
        (∀ x : D, physicalEnergy (g t) (e k) x ≤
          2 * (θ x ^ 2 * physicalEnergy (g t) (p k) x +
            (p k x - 1)^2 * physicalEnergy (g t) θ x)) ∧
        (∫ x : D in J, (p k x - 1)^2 * physicalEnergy (g t) θ x ∂physicalMeasure (g t)) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
        (∫ x : D in J, e k x ^ 2 ∂physicalMeasure (g t)) ≤
          C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
        (∫ x : D in J, physicalEnergy (g t) (e k) x ∂physicalMeasure (g t)) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1)) := by
  intro B hB n r R hr hR hR1 Ω hb s m hm a ψ θ ha hne hψ hθ hθb
  refine ⟨?_, ?_⟩
  · intro k x
    exact fderiv_localized_profile_error Ω s m ha hψ hθ k
      ((mem_regularSet_iff Ω s x).mp x.property).1
  obtain ⟨C₀, hC₀, hC₀b⟩ := SNCSectionCapacity.physical_recovery n r R hr hR hR1 Ω hb
    s m hm a ψ ha hne hψ
  obtain ⟨C₁, hC₁, hC₁b⟩ := localization_physical_extra n r R hr hR hR1 Ω hb
    s m hm a ψ θ ha hne hψ hθ
  let C := 2 * (B * C₀ + C₁)
  have hC₀C : B * C₀ ≤ C := by dsimp [C]; nlinarith
  have hC₁C : C₁ ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by dsimp [C]; nlinarith, ?_⟩
  intro τ v A hA hv hp hvb g hg hw t k
  let U := regularSet n Ω s
  let J := UniformCrossingCapacity.innerRegion n Ω s r
  let p := localProfile n s m a ψ k
  let e := fun y => θ y * (p y - 1)
  let μ := physicalMeasure (g t)
  have hrec := hC₀b (v t) A hA (hv t) (hp t) (hvb t) (g t) (hg t) (hw t) k
  have hext := hC₁b (v t) A hA (hv t) (hp t) (hvb t) (g t) (hg t) (hw t) k
  have hJ : MeasurableSet J :=
    (isOpen_lt continuous_subtype_val.norm continuous_const).measurableSet
  have hΩD : (U : Set (Model (n + 2))) ⊆ Ω :=
    fun x hx => ((mem_regularSet_iff Ω s x).mp hx).1
  have hθJ (x : U) (hx : x ∈ J) : θ x ^ 2 ≤ B := by
    have hxnorm : ‖(x : Model (n + 2))‖ < r / 2 := hx
    apply hθb
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have heq : (fun x : U => SNCSectionCapacity.sectionError n s m a ψ r hr k x) =ᵐ[μ.restrict J]
      (fun x : U => p x - 1) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    exact sectionError_inner s m a ψ hr k x hx
  have hpEq : (fun x : U => physicalEnergy (g t)
      (SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) k) x) =ᵐ[μ.restrict J]
      (fun x : U => physicalEnergy (g t) p x) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    exact physicalEnergy_profile_inner s m hr hR hb ha hψ (hg t) k x hx
  have hi₀ : IntegrableOn (fun x : U => (p x - 1)^2) J μ :=
    hrec.1.integrableOn.congr (heq.fun_comp (fun z : ℝ => z^2))
  have hi₁ : IntegrableOn (fun x : U => (p x - 1)^2 * physicalEnergy (g t) θ x) J μ := by
    apply hext.1.integrableOn.congr
    filter_upwards [heq] with x hx
    rw [hx]
  have hip : IntegrableOn (fun x : U => physicalEnergy (g t) p x) J μ :=
    hrec.2.2.1.congr hpEq
  have hb₀ : (∫ x : U in J, (p x - 1)^2 ∂μ) ≤ C₀ * A^(n + 2) / ((k : ℝ) + 1) := by
    calc
      _ = ∫ x : U in J, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 ∂μ :=
        integral_congr_ae (heq.fun_comp (fun z : ℝ => z^2)).symm
      _ ≤ ∫ x : U, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 ∂μ :=
        setIntegral_le_integral hrec.1 (Eventually.of_forall (fun _ => sq_nonneg _))
      _ ≤ _ := hrec.2.2.2.1
  have hb₁ : (∫ x : U in J, (p x - 1)^2 * physicalEnergy (g t) θ x ∂μ) ≤
      C₁ * A^(n + 1) / ((k : ℝ) + 1) := by
    calc
      _ = ∫ x : U in J, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
          physicalEnergy (g t) θ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [heq] with x hx
        rw [hx]
      _ ≤ ∫ x : U, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
          physicalEnergy (g t) θ x ∂μ := setIntegral_le_integral hext.1
            (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (physicalEnergy_nonneg _ _ x)))
      _ ≤ _ := hext.2
  have hbp : (∫ x : U in J, physicalEnergy (g t) p x ∂μ) ≤
      C₀ * A^(n + 1) / ((k : ℝ) + 1) := by
    rw [← integral_congr_ae hpEq]
    exact hrec.2.2.2.2.2
  have heD : ContDiffOn ℝ ∞ e U :=
    (hθ.mul ((localProfile_contDiffOn Ω s m ha hψ k).sub contDiffOn_const)).mono hΩD
  have hesq : AEStronglyMeasurable (fun x : U => e x ^ 2) (μ.restrict J) :=
    ((continuousOn_iff_continuous_domRestrict.mp heD.continuousOn).pow 2).aestronglyMeasurable
  have heE : AEStronglyMeasurable (fun x : U => physicalEnergy (g t) e x) (μ.restrict J) :=
    (continuous_physicalEnergy (g := g t) heD).aestronglyMeasurable
  have hdom₀ : (fun x : U => e x ^ 2) ≤ᵐ[μ.restrict J] (fun x : U => B * (p x - 1)^2) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    have ht := hθJ x hx
    change (θ x * (p x - 1)) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have hprod (x : U) : physicalEnergy (g t) e x ≤
      2 * (θ x ^ 2 * physicalEnergy (g t) p x +
        (p x - 1)^2 * physicalEnergy (g t) θ x) :=
    physicalEnergy_localized_error_le Ω s m ha hψ hθ (hg t) k x
  have hdomE : (fun x : U => physicalEnergy (g t) e x) ≤ᵐ[μ.restrict J]
      (fun x : U => 2 * (B * physicalEnergy (g t) p x +
        (p x - 1)^2 * physicalEnergy (g t) θ x)) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    have ht := hθJ x hx
    have hle : θ x ^ 2 * physicalEnergy (g t) p x ≤ B * physicalEnergy (g t) p x :=
      mul_le_mul_of_nonneg_right ht (physicalEnergy_nonneg _ _ x)
    exact (hprod x).trans (by linarith)
  have hie₀ : IntegrableOn (fun x : U => e x ^ 2) J μ := (hi₀.const_mul B).mono' hesq (by
    filter_upwards [hdom₀] with x hx
    change e x ^ 2 ≤ B * (p x - 1)^2 at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e x))]
    exact hx)
  have hieE : IntegrableOn (fun x : U => physicalEnergy (g t) e x) J μ :=
    (((hip.const_mul B).add hi₁).const_mul 2).mono' heE (by
      filter_upwards [hdomE] with x hx
      change physicalEnergy (g t) e x ≤
        2 * (B * physicalEnergy (g t) p x + (p x - 1)^2 * physicalEnergy (g t) θ x) at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (physicalEnergy_nonneg (g t) e x)]
      exact hx)
  refine ⟨hi₁, hie₀, hieE, hprod, ?_, ?_, ?_⟩
  · exact hb₁.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁C (pow_nonneg hA _)) (by positivity))
  · calc
      _ ≤ ∫ x : U in J, B * (p x - 1)^2 ∂μ :=
        integral_mono_ae hie₀ (hi₀.const_mul B) hdom₀
      _ = B * ∫ x : U in J, (p x - 1)^2 ∂μ := integral_const_mul B _
      _ ≤ B * (C₀ * A^(n + 2) / ((k : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hb₀ (by linarith)
      _ ≤ C * A^(n + 2) / ((k : ℝ)+1) := by
        have hh := mul_le_mul_of_nonneg_right hC₀C (pow_nonneg hA (n + 2))
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [hh]
  · calc
      _ ≤ ∫ x : U in J, 2 * (B * physicalEnergy (g t) p x +
          (p x - 1)^2 * physicalEnergy (g t) θ x) ∂μ :=
        integral_mono_ae hieE (((hip.const_mul B).add hi₁).const_mul 2) hdomE
      _ = 2 * (B * (∫ x : U in J, physicalEnergy (g t) p x ∂μ) +
          ∫ x : U in J, (p x - 1)^2 * physicalEnergy (g t) θ x ∂μ) := by
        rw [integral_const_mul, integral_add (hip.const_mul B) hi₁, integral_const_mul]
      _ ≤ 2 * (B * (C₀ * A^(n + 1) / ((k : ℝ) + 1)) + C₁ * A^(n + 1) / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hbp (by linarith)) hb₁) (by norm_num)
      _ = _ := by dsimp [C]; ring



private def referencePotential (d : ℕ) (x : Model d) : ℝ := ‖x‖^2 / 2

private theorem referencePotential_smooth (d : ℕ) :
    ContDiff ℝ ∞ (referencePotential d) := (contDiff_id.norm_sq ℝ).div_const 2

private theorem referencePotential_diag (d : ℕ) (x w : Model d) :
    ddC (referencePotential d) x ![w,complexJ d w] = ‖w‖^2 := by
  have he : referencePotential d = (1 / 2 : ℝ) • (fun y : Model d => ‖y‖^2) := by
    funext y
    simp only [referencePotential, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, ddC_smul, ContinuousAlternatingMap.smul_apply, ddC_norm_sq]
  ring

private theorem referencePotential_psh (d : ℕ) (Ω : Set (Model d)) :
    IsPSHOn (referencePotential d) Ω := by
  intro x _ w
  rw [referencePotential_diag]
  positivity

private theorem referencePotential_bound {d : ℕ} {R : ℝ} (hR : R ≤ 1 / 2)
    {x : Model d} (hx : x ∈ Metric.closedBall 0 R) : |referencePotential d x| ≤ 1 := by
  have hn : ‖x‖ ≤ (1 / 2 : ℝ) :=
    (show ‖x‖ ≤ R by simpa only [Metric.mem_closedBall,dist_zero_right] using hx).trans hR
  change |‖x‖^2/2| ≤ 1
  rw [abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg x]

private def referenceLocalMetric {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 1))) :
    LocalMetric n Ω := localMetricOfOpen ((euclideanMetric (E := Model (n + 1))).restrictOpen Ω)

private theorem referenceLocalMetric_inner {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 1))) (x : Ω) (v w : Model (n + 1)) :
    (referenceLocalMetric Ω).inner x.val v w = inner ℝ v w := by
  rw [referenceLocalMetric,localMetricOfOpen_inner]
  rfl

private theorem referenceLocalMetric_hermitian {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 1))) : Hermitian (referenceLocalMetric Ω) := by
  intro x hx v w
  rw [referenceLocalMetric_inner Ω ⟨x,hx⟩,referenceLocalMetric_inner Ω ⟨x,hx⟩]
  simp [PiLp.inner_apply, Complex.inner, complexJ_apply, Complex.mul_re, Complex.mul_im]

private theorem referenceLocalMetric_form {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 1))) {x : Model (n + 1)} (hx : x ∈ Ω) :
    fundamentalForm (referenceLocalMetric Ω) x = ddC (referencePotential (n + 1)) x := by
  apply sub_eq_zero.mp
  apply form_eq_zero_of_complex_diagonal
  · intro v w
    simp only [ContinuousAlternatingMap.sub_apply]
    rw [fundamentalForm_apply_raw,fundamentalForm_apply_raw,
      referenceLocalMetric_inner Ω ⟨x,hx⟩,referenceLocalMetric_inner Ω ⟨x,hx⟩,
      referenceLocalMetric_inner Ω ⟨x,hx⟩,referenceLocalMetric_inner Ω ⟨x,hx⟩,
      ddC_complexJ (referencePotential_smooth (n + 1)).contDiffAt]
    simp [PiLp.inner_apply, Complex.inner, complexJ_apply, Complex.mul_re, Complex.mul_im]
  · intro w
    simp only [ContinuousAlternatingMap.sub_apply]
    rw [fundamentalForm_apply (referenceLocalMetric_hermitian Ω) hx,
      referenceLocalMetric_inner Ω ⟨x,hx⟩,referencePotential_diag]
    simp only [real_inner_self_eq_norm_sq,norm_complexJ,sub_self]

section ChartComparison
variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Model d) N]
  [IsManifold 𝓘(ℝ, Model d) ∞ N] [T2Space N]

omit [T2Space N] in
private theorem compact_chart_comparison
    (q : PartialDiffeomorph 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (Model d) N ∞)
    (Ω : TopologicalSpace.Opens (Model d)) (hΩ : (Ω : Set (Model d)) ⊆ q.source)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model d) N)
    (R : ℝ) (hb : Metric.closedBall (0 : Model d) R ⊆ Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : Model d) R, ∀ v : Model d,
      C⁻¹ * inner ℝ v v ≤ g.inner (q x)
        (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) q x v)
        (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) q x v) ∧
      g.inner (q x) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) q x v)
        (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) q x v) ≤ C * inner ℝ v v := by
  let Q : Ω → N := fun x => q x
  have hs : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) ∞ Q :=
    q.contMDiffOn_toFun.comp_contMDiff
      (contMDiff_subtype_val (I := 𝓘(ℝ, Model d))) (fun x => hΩ x.property)
  have hd (x : Ω) : mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) Q x =
      mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) q x.val :=
    DifferentialGeometry.mfderiv_restrict_open q Ω x
  have hi (x : Ω) : Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) Q x) := by
    rw [hd]
    have hh : IsLocalDiffeomorphAt 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) ∞ q x.val :=
      ⟨q, hΩ x.property, Set.eqOn_refl _ _⟩
    exact (hh.mfderivToContinuousLinearEquiv (by simp)).injective
  let G := g.pullback Q hs hi
  let G₀ := (euclideanMetric (E := Model d)).restrictOpen Ω
  have hK : IsCompact ((Subtype.val : Ω → Model d) ⁻¹' Metric.closedBall 0 R) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall 0 R) (by
      simpa only [Subtype.range_coe] using hb)
  obtain ⟨C,hC⟩ := CheegerGromovCompactness.equivOn_compact hK G₀ G
  refine ⟨C,hC.1,fun x hx v => ?_⟩
  have hh := hC.2 ⟨x,hb hx⟩ hx v
  change C⁻¹ * inner ℝ v v ≤ g.inner (Q ⟨x,hb hx⟩)
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) Q ⟨x,hb hx⟩ v)
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) Q ⟨x,hb hx⟩ v) ∧
    g.inner (Q ⟨x,hb hx⟩) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) Q ⟨x,hb hx⟩ v)
      (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) Q ⟨x,hb hx⟩ v) ≤ C * inner ℝ v v at hh
  rw [hd] at hh
  exact hh
end ChartComparison

private theorem cast_measure_restrict_le {X : Type*} {m b : MeasurableSpace X}
    (hb : m = b) (μ ν : @Measure X b) (J : Set X) (c : ℝ≥0∞)
    (hh : ν.restrict J ≤ c • μ.restrict J) :
    letI : MeasurableSpace X := m
    (Eq.mp (congrArg (fun z => @Measure X z) hb.symm) ν).restrict J ≤
      c • (Eq.mp (congrArg (fun z => @Measure X z) hb.symm) μ).restrict J := by
  subst b
  exact hh

private theorem physical_measure_compare {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (g₀ g₁ : LocalMetric n Ω)
    {C : ℝ} (hC : 0 < C) {J : Set Ω} (hJ : IsOpen J)
    (hb : ∀ x ∈ J, ∀ v : Model (n + 1), g₁.inner x.val v v ≤ C * g₀.inner x.val v v) :
    (physicalMeasure g₁).restrict J ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ (Model (n + 1)))) •
        (physicalMeasure g₀).restrict J := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : SigmaCompactSpace Ω := inferInstance
  have hJb : @MeasurableSet Ω (borel Ω) J := by
    let : MeasurableSpace Ω := borel Ω
    let : BorelSpace Ω := ⟨rfl⟩
    exact hJ.measurableSet
  have hh := volumeMeasure_restrict_le (metricOnOpen g₀) (metricOnOpen g₁) hC
    hJb hb
  exact cast_measure_restrict_le BorelSpace.measurable_eq _ _ J _ hh

private theorem physical_gradient_compare {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} (g₀ g₁ : LocalMetric n Ω)
    {C : ℝ} {x : Ω}
    (hb : ∀ v : Model (n + 1), g₀.inner x.val v v ≤ C * g₁.inner x.val v v)
    (f : Model (n + 1) → ℝ) : physicalEnergy g₁ f x ≤ C * physicalEnergy g₀ f x :=
  inner_gradFun_le_of_metric_lower_bound (metricOnOpen g₀) (metricOnOpen g₁)
    (fun y : Ω => f y) x C hb

private theorem integral_transfer {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {C : ℝ} (hC : 0 ≤ C)
    (hμ : ν ≤ ENNReal.ofReal C • μ) {f F : X → ℝ}
    (hF : Integrable F μ) (hf : AEStronglyMeasurable f μ)
    (hn : ∀ x, 0 ≤ f x) (hle : ∀ᵐ x ∂μ, f x ≤ F x) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ C * ∫ x, F x ∂μ := by
  have hi : Integrable f μ := hF.mono' hf (by
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
    exact hx)
  have hic : Integrable f (ENNReal.ofReal C • μ) := hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hic.mono_measure hμ, ?_⟩
  have hh := integral_mono_measure hμ (Eventually.of_forall hn) hic
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (integral_mono_ae hi hF hle) hC)

private theorem reference_signed_bounds (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ θ : Model (n + 2) → ℝ)
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hθ : ContDiffOn ℝ ∞ θ Ω) :
    let D := regularSet n Ω s
    let J := UniformCrossingCapacity.innerRegion n Ω s r
    let G := referenceLocalMetric D
    let e := fun (k : ℕ) (x : Model (n + 2)) => θ x * (localProfile n s m a ψ k x - 1)
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      IntegrableOn (fun x : D => e k x ^ 2) J (physicalMeasure G) ∧
      IntegrableOn (physicalEnergy G (e k)) J (physicalMeasure G) ∧
      (∫ x : D in J, e k x ^ 2 ∂physicalMeasure G) ≤ C / ((k : ℝ)+1) ∧
      (∫ x : D in J, physicalEnergy G (e k) x ∂physicalMeasure G) ≤ C / ((k : ℝ)+1) := by
  obtain ⟨b,hbθ⟩ := (isCompact_closedBall (0 : Model (n + 2)) R).exists_bound_of_continuousOn
    ((hθ.continuousOn.pow 2).mono hb)
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have hθB (x : Model (n + 2)) (hx : x ∈ Metric.closedBall 0 R) : θ x ^ 2 ≤ B := by
    have hh := hbθ x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
    exact hh.trans (le_max_right _ _)
  obtain ⟨C,hC,hbound⟩ := (local_signed_error B hB n r R hr hR hR1 Ω hb
    s m hm a ψ θ ha hne hψ hθ hθB).2
  refine ⟨C,hC,fun k => ?_⟩
  have H := hbound Unit (fun _ => referencePotential (n + 2)) 1 (by norm_num)
    (fun _ => (referencePotential_smooth (n + 2)).contDiffOn)
    (fun _ => referencePotential_psh (n + 2) Ω)
    (fun _ _ hx => referencePotential_bound hR1 hx)
    (fun _ => referenceLocalMetric (regularSet n Ω s))
    (fun _ => referenceLocalMetric_hermitian _)
    (fun _ _ hx => referenceLocalMetric_form _ hx) () k
  simpa only [one_pow,mul_one] using
    And.intro H.2.1 (And.intro H.2.2.1 (And.intro H.2.2.2.2.2.1 H.2.2.2.2.2.2))

private theorem local_metric_signed_bounds (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ θ : Model (n + 2) → ℝ)
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hθ : ContDiffOn ℝ ∞ θ Ω)
    (g : LocalMetric (n + 1) (regularSet n Ω s)) {C : ℝ} (hC : 1 ≤ C)
    (hcomp : ∀ x : regularSet n Ω s, x ∈ UniformCrossingCapacity.innerRegion n Ω s r →
      ∀ v : Model (n + 2), C⁻¹ * inner ℝ v v ≤ g.inner x.val v v ∧
        g.inner x.val v v ≤ C * inner ℝ v v) :
    let D := regularSet n Ω s
    let J := UniformCrossingCapacity.innerRegion n Ω s r
    let e := fun (k : ℕ) (x : Model (n + 2)) => θ x * (localProfile n s m a ψ k x - 1)
    ∃ K : ℝ, 0 < K ∧ ∀ k,
      IntegrableOn (fun x : D => e k x ^ 2) J (physicalMeasure g) ∧
      IntegrableOn (physicalEnergy g (e k)) J (physicalMeasure g) ∧
      (∫ x : D in J, e k x ^ 2 ∂physicalMeasure g) ≤ K / ((k : ℝ)+1) ∧
      (∫ x : D in J, physicalEnergy g (e k) x ∂physicalMeasure g) ≤ K / ((k : ℝ)+1) := by
  let D := regularSet n Ω s
  let J := UniformCrossingCapacity.innerRegion n Ω s r
  let g₀ := referenceLocalMetric D
  let e := fun (k : ℕ) (x : Model (n + 2)) => θ x * (localProfile n s m a ψ k x - 1)
  obtain ⟨K,hK,hbound⟩ := reference_signed_bounds n r R hr hR hR1 Ω hb s m hm
    a ψ θ ha hne hψ hθ
  let V := Real.sqrt (C ^ Module.finrank ℝ (Model (n + 2)))
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hVp : 0 < V := Real.sqrt_pos.mpr (pow_pos hCp _)
  have hJ : IsOpen J := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hvol : (physicalMeasure g).restrict J ≤ ENNReal.ofReal V • (physicalMeasure g₀).restrict J :=
    physical_measure_compare g₀ g hCp hJ (by
      intro x hx v
      rw [referenceLocalMetric_inner]
      exact (hcomp x hx v).2)
  refine ⟨V * C * K, by positivity, fun k => ?_⟩
  have heD : ContDiffOn ℝ ∞ (e k) D :=
    (hθ.mul ((localProfile_contDiffOn Ω s m ha hψ k).sub contDiffOn_const)).mono
      (fun x hx => ((mem_regularSet_iff Ω s x).mp hx).1)
  have hmass := integral_transfer hVp.le hvol (hbound k).1
    ((continuousOn_iff_continuous_domRestrict.mp heD.continuousOn).pow 2).aestronglyMeasurable
    (fun x => sq_nonneg (e k x)) (Eventually.of_forall (fun _ => le_rfl))
  have hgrad (x : D) (hx : x ∈ J) : physicalEnergy g (e k) x ≤ C * physicalEnergy g₀ (e k) x := by
    apply physical_gradient_compare
    intro v
    rw [referenceLocalMetric_inner]
    have hh := mul_le_mul_of_nonneg_left (hcomp x hx v).1 hCp.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hCp.ne',one_mul] using hh
  have hener := integral_transfer hVp.le hvol ((hbound k).2.1.const_mul C)
    (continuous_physicalEnergy (g := g) heD).aestronglyMeasurable
    (physicalEnergy_nonneg g (e k)) (by
      filter_upwards [ae_restrict_mem hJ.measurableSet] with x hx
      exact hgrad x hx)
  refine ⟨hmass.1,hener.1,?_,?_⟩
  · calc
      _ ≤ V * ∫ x : D in J, e k x ^ 2 ∂physicalMeasure g₀ := hmass.2
      _ ≤ V * (K / ((k : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (hbound k).2.2.1 hVp.le
      _ ≤ V * C * K / ((k : ℝ)+1) := by
        have hh := mul_le_mul_of_nonneg_left hC (mul_nonneg hVp.le hK.le)
        have hden : 0 ≤ (k : ℝ)+1 := by positivity
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hden
        nlinarith only [hh]
  · calc
      _ ≤ V * ∫ x : D in J, C * physicalEnergy g₀ (e k) x ∂physicalMeasure g₀ := hener.2
      _ = V * C * ∫ x : D in J, physicalEnergy g₀ (e k) x ∂physicalMeasure g₀ := by
        rw [integral_const_mul];ring
      _ ≤ V * C * (K / ((k : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (hbound k).2.2.2 (mul_nonneg hVp.le hCp.le)
      _ = _ := by ring

private theorem finite_cover_integral {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i))
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (hn : ∀ x, 0 ≤ f x)
    (hc : ∀ x, f x ≠ 0 → ∃ i, x ∈ S i) (hi : ∀ i, IntegrableOn f (S i) μ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∑ i, ∫ x in S i, f x ∂μ := by
  classical
  let F : X → ℝ := fun x => ∑ i, (S i).indicator f x
  have hF : Integrable F μ := integrable_finsetSum _ (fun i _ =>
    (hi i).integrable_indicator (hS i))
  have hnon (i : ι) (x : X) : 0 ≤ (S i).indicator f x :=
    Set.indicator_nonneg (fun y _ => hn y) x
  have hle (x : X) : f x ≤ F x := by
    by_cases hx : f x = 0
    · rw [hx]
      exact Finset.sum_nonneg (fun i _ => hnon i x)
    · obtain ⟨i, hi⟩ := hc x hx
      calc
        f x = (S i).indicator f x := (Set.indicator_of_mem hi f).symm
        _ ≤ F x := Finset.single_le_sum (fun j _ => hnon j x) (Finset.mem_univ i)
  have hfi : Integrable f μ := hF.mono' hf (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact hle x))
  refine ⟨hfi, (integral_mono hfi hF hle).trans_eq ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).integrable_indicator (hS i))]
  exact Finset.sum_congr rfl (fun i _ => integral_indicator (hS i))


private theorem cast_integrable {X : Type*} {m b : MeasurableSpace X}
    (hb : m = b) (μ : @Measure X b) (f : X → ℝ) :
    (letI : MeasurableSpace X := m
     Integrable f (Eq.mp (congrArg (fun z => @Measure X z) hb.symm) μ)) ↔
    (letI : MeasurableSpace X := b; Integrable f μ) := by
  subst b
  rfl

private theorem cast_integral {X : Type*} {m b : MeasurableSpace X}
    (hb : m = b) (μ : @Measure X b) (f : X → ℝ) :
    (letI : MeasurableSpace X := m
     ∫ x, f x ∂(Eq.mp (congrArg (fun z => @Measure X z) hb.symm) μ)) =
    (letI : MeasurableSpace X := b; ∫ x, f x ∂μ) := by
  subst b
  rfl


universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]


/-- The SAME global Hermitian-norm profile, multiplied by an arbitrary signed test. -/
def cut (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (f : M → ℝ) (k : ℕ) (x : M) : ℝ := f x * globalProfile h σ k x

/-- The actual raw scalar error on the original ambient manifold. -/
def error (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (f : M → ℝ) (k : ℕ) (x : M) : ℝ := cut h σ f k x - f x

/-- Geometric approximation of EVERY actual compact ambient scalar core.
No scalar, gradient, capacity, approximation, or relative-domain witness is an input.
The one constant is produced before all natural cutoff indices. -/
def CoreContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  ∀ (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f),
    ∃ (hs : ∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (cut h σ f k))
      (hcs : ∀ k, HasCompactSupport (cut h σ f k))
      (hsU : ∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞
        (fun x : U => cut h σ f k x.val))
      (hcU : ∀ k, HasCompactSupport (fun x : U => cut h σ f k x.val))
      (C : ℝ), 0 < C ∧
      (∀ k, tsupport (cut h σ f k) ⊆ tsupport f ∩ (U : Set M)) ∧
      (∀ k, (Subtype.val : U → M).extend (fun x : U => cut h σ f k x.val) 0 =
        cut h σ f k) ∧
      (∀ k, scalarOpenH1Isometry g U
        (core (g.restrictOpen U) (fun x : U => cut h σ f k x.val) (hsU k) (hcU k)) =
        core g (cut h σ f k) (hs k) (hcs k)) ∧
      (∀ k, Integrable (fun x => error h σ f k x ^ 2) μ ∧
        Integrable (normGradSqFun g (error h σ f k)) μ ∧
        (∫ x, error h σ f k x ^ 2 ∂μ) +
          (∫ x, normGradSqFun g (error h σ f k) x ∂μ) ≤ C / ((k : ℝ) + 1) ∧
        ‖core g (cut h σ f k) (hs k) (hcs k) - core g f hf hc‖ ^ 2 =
          (∫ x, error h σ f k x ^ 2 ∂μ) +
            (∫ x, normGradSqFun g (error h σ f k) x ∂μ)) ∧
      Tendsto (fun k => core g (cut h σ f k) (hs k) (hcs k)) atTop
        (𝓝 (core g f hf hc))

/-- Literal inherited-metric, physical-volume and smooth-gradient identities.
The equality to the full ambient measure is produced using actual divisor-nullity. -/
def PhysicalRestrictionContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  let μU := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g.restrictOpen U)
  μ {x | σ x = 0} = 0 ∧ μ.restrict (U : Set M) = μ ∧
    Measure.map (Subtype.val : U → M) μU = μ ∧
    (∀ (x : U) (v w : Model (n + 2)), (g.restrictOpen U).inner x v w = g.inner x.val v w) ∧
    (∀ (f : M → ℝ) (x : U),
      gradFun (g.restrictOpen U) (fun y : U => f y.val) x = gradFun g f x.val) ∧
    (∀ f : M → ℝ, Integrable f μ →
      Integrable (fun x : U => f x.val) μU ∧
        (∫ x : U, f x.val ∂μU) = ∫ x, f x ∂μ)

/-- SAME produced H¹ and L² restriction equivalences, characterized by their existing
native zero extensions; raw representatives, physical energies and cores are retained. -/
def RemovabilityContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let gU := g.restrictOpen U
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  let μU := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U gU
  scalarRelativeFormDomain g (U : Set M) = ⊤ ∧
  ∃ (R1 : TensorH1Compl g 0 0 ≃ₗᵢ[ℝ] TensorH1Compl gU 0 0)
    (R2 : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μU),
    (∀ a : TensorH1Compl gU 0 0, R1.symm a = scalarOpenH1Isometry g U a) ∧
    (∀ w : Lp ℝ 2 μU, R2.symm w = scalarOpenL2Isometry g U w) ∧
    (∀ (w : Lp ℝ 2 μ) (f : M → ℝ), (w : M → ℝ) =ᵐ[μ] f →
      (R2 w : U → ℝ) =ᵐ[μU] (fun x : U => f x.val)) ∧
    (∀ a : TensorH1Compl g 0 0, scalarH1ToL2 gU (R1 a) = R2 (scalarH1ToL2 g a)) ∧
    (∀ a b : TensorH1Compl g 0 0,
      scalarMinimalEnergy gU (R1 a) (R1 b) = scalarMinimalEnergy g a b) ∧
    (∀ a : TensorH1Compl g 0 0,
      (∫ x : U, (scalarH1ToL2 gU (R1 a) x)^2 ∂μU) =
        (∫ x : M, (scalarH1ToL2 g a x)^2 ∂μ) ∧
      Integrable (fun x : U => gU.inner x (scalarGlobalGradient gU (R1 a) x)
        (scalarGlobalGradient gU (R1 a) x)) μU ∧
      Integrable (fun x : M => g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g a x)) μ ∧
      (∫ x : U, gU.inner x (scalarGlobalGradient gU (R1 a) x)
        (scalarGlobalGradient gU (R1 a) x) ∂μU) =
      (∫ x : M, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g a x) ∂μ)) ∧
    (∀ (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ f)
      (hc : HasCompactSupport f),
      (fun x : U => scalarH1ToL2 gU (R1 (core g f hf hc)) x) =ᵐ[μU]
        (fun x : U => f x.val) ∧
      Integrable (normGradSqFun gU (fun x : U => f x.val)) μU ∧
      (∫ x : U, normGradSqFun gU (fun y : U => f y.val) x ∂μU) =
        (∫ x : M, normGradSqFun g f x ∂μ) ∧
      ∃ (hsU : ∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞
          (fun x : U => cut h σ f k x.val))
        (hcU : ∀ k, HasCompactSupport (fun x : U => cut h σ f k x.val)),
        Tendsto (fun k => core gU (fun x : U => cut h σ f k x.val) (hsU k) (hcU k))
          atTop (𝓝 (R1 (core g f hf hc)))) ∧
    (∀ (q : U → ℝ) (hq : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ q)
      (hqc : HasCompactSupport q),
      ∃ (he : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞
          ((Subtype.val : U → M).extend q 0))
        (hec : HasCompactSupport ((Subtype.val : U → M).extend q 0)),
        R1.symm (core gU q hq hqc) = core g ((Subtype.val : U → M).extend q 0) he hec) ∧
    (∀ (S1 : TensorH1Compl g 0 0 ≃ₗᵢ[ℝ] TensorH1Compl gU 0 0)
      (S2 : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μU),
      (∀ a, S1.symm a = scalarOpenH1Isometry g U a) →
      (∀ w, S2.symm w = scalarOpenL2Isometry g U w) → S1 = R1 ∧ S2 = R2)

/-- All geometry remains on the original ambient carrier. Its smooth metric is arbitrary;
no completeness, finite volume, global compactness, Kähler potential or lift is assumed. -/
def FullProp (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : Prop :=
  IsHermitian h → (∀ x : M, Nonempty (LocalSNCChartAt σ x)) →
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M,
    CoreContract h σ g ∧ PhysicalRestrictionContract h σ g ∧ RemovabilityContract h σ g

/-- Entire original context, explicitly quantified once to prevent dropped antecedents. -/
def NativeContract : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
    (V : M → Type v) [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousConstSMul ℝ (V x)]
    [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]
    (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)), FullProp h σ

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Restriction to the actual nonvanishing locus preserves ambient physical volume,
scalar integrals, the inherited metric, and its smooth gradient. -/
theorem physical_restriction (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) :
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  let μU := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g.restrictOpen U)
  μ {x | σ x = 0} = 0 ∧ μ.restrict (U : Set M) = μ ∧
    Measure.map (Subtype.val : U → M) μU = μ ∧
    (∀ (x : U) (v w : Model (n + 2)), (g.restrictOpen U).inner x v w = g.inner x.val v w) ∧
    (∀ (f : M → ℝ) (x : U),
      gradFun (g.restrictOpen U) (fun y : U => f y.val) x = gradFun g f x.val) ∧
    (∀ f : M → ℝ, Integrable f μ →
      Integrable (fun x : U => f x.val) μU ∧
        (∫ x : U, f x.val ∂μU) = ∫ x, f x ∂μ) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  have ha : ∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g, x ∈ U :=
    SNCSectionVolumeNull.ae_ne_zero_of_localSNC σ hσ g
  refine ⟨SNCSectionVolumeNull.volume_zero_of_localSNC σ hσ g,
    Measure.restrict_eq_self_of_ae_mem ha, open_volume_map_eq g U ha,
    (fun _ _ _ => rfl), (fun f x => gradient_restrict g U f x), ?_⟩
  exact fun f hf => open_integral_eq g U ha hf

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
private theorem regularMetric_compact_comparison
    (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type*}
    (d : SNCData σ α) (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) (i : α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : coordinateDomain d i,
      x ∈ UniformCrossingCapacity.innerRegion n (d.Ω i) (d.s i) (d.r i) →
      ∀ v : Model (n + 2), C⁻¹ * inner ℝ v v ≤
          (regularMetric h d (g.restrictOpen (sectionDomain h σ)) i).inner x.val v v ∧
        (regularMetric h d (g.restrictOpen (sectionDomain h σ)) i).inner x.val v v ≤
          C * inner ℝ v v := by
  obtain ⟨C,hC,hcomp⟩ := compact_chart_comparison (d.realChart i) (d.Ω i)
    (d.source_subset i) g (d.R i) (d.closedBall_subset i)
  refine ⟨C,hC,fun x hx v => ?_⟩
  have hball : (x : Model (n + 2)) ∈ Metric.closedBall 0 (d.R i) := by
    change ‖(x : Model (n + 2))‖ < d.r i / 2 at hx
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [d.r_pos i,d.r_lt_R i]
  have hd : mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularMap h d i) x v =
      mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (d.realChart i) x.val v := by
    apply DifferentialGeometry.PartialDiffeomorph.opensMap_mfderiv
    intro z hz
    exact d.source_subset i ((mem_regularSet_iff (d.Ω i) (d.s i) z).mp hz).1
  rw [regularMetric_inner,hd]
  exact hcomp x hball v

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
private theorem localizedError_zero_off_support
    (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ) (k : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ))
    (x : sectionDomain h σ) (hx : x.val ∉ tsupport χ) :
    localizedError h σ χ k x = 0 ∧ normGradSqFun g (localizedError h σ χ k) x = 0 := by
  have he : localizedError h σ χ k =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have ht := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
      (continuous_subtype_val.continuousAt (x := x))
    filter_upwards [ht] with y hy
    change χ y.val = 0 at hy
    simp only [localizedError, localizedProfile, hy, zero_mul, sub_self]
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g he]
  simp


omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsTopologicalAddGroup (V x)] [∀ x : M, ContinuousConstSMul ℝ (V x)] in
private theorem finite_ambient_error_bounds
    (h : LineMetric (E := Model (n + 2)) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type*} [Finite α]
    (d : SNCData σ α) (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ χ)
    (hcover : ∀ x ∈ tsupport χ, ∃ i : α, x ∈ d.q i '' Metric.ball 0 (d.r i / 2))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) :
    let U := sectionDomain h σ
    let gU := g.restrictOpen U
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      Integrable (fun x : U => localizedError h σ χ k x ^ 2) (volumeOn U gU) ∧
      Integrable (normGradSqFun gU (localizedError h σ χ k)) (volumeOn U gU) ∧
      (∫ x : U, localizedError h σ χ k x ^ 2 ∂volumeOn U gU) ≤ C / ((k : ℝ)+1) ∧
      (∫ x : U, normGradSqFun gU (localizedError h σ χ k) x ∂volumeOn U gU) ≤ C / ((k : ℝ)+1) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let gU := g.restrictOpen (sectionDomain h σ)
  let θ : α → Model (n + 2) → ℝ := fun i x => χ (d.q i x)
  have hθ (i : α) : ContDiffOn ℝ ∞ (θ i) (d.Ω i) :=
    (hχ.comp_contMDiffOn ((d.realChart i).contMDiffOn_toFun.mono (d.source_subset i))).contDiffOn
  have hmetric (i : α) := regularMetric_compact_comparison h d g i
  choose A hA hcomp using hmetric
  have hloc (i : α) := local_metric_signed_bounds n (d.r i) (d.R i) (d.r_pos i)
    (d.r_lt_R i) (d.R_le i) (d.Ω i) (d.closedBall_subset i) (d.s i) (d.m i)
    (d.multiplicity_pos i) (d.a i) (chartGauge h d i) (θ i) (d.unit_smooth i)
    (d.unit_ne_zero i) (chartGauge_smooth h d i) (hθ i)
    (regularMetric h d gU i) (hA i) (hcomp i)
  choose C hC hlocal using hloc
  refine ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => (hC i).le)), fun k => ?_⟩
  let μ := volumeOn (sectionDomain h σ) gU
  let J : ∀ i : α, Set (coordinateDomain d i) :=
    fun i => UniformCrossingCapacity.innerRegion n (d.Ω i) (d.s i) (d.r i)
  let S : α → Set (sectionDomain h σ) := fun i => regularMap h d i '' J i
  let e : ℕ → sectionDomain h σ → ℝ := localizedError h σ χ
  let ε : ∀ i : α, ℕ → Model (n + 2) → ℝ := fun i k x =>
    θ i x * (localProfile n (d.s i) (d.m i) (d.a i) (chartGauge h d i) k x - 1)
  have hS (i : α) : MeasurableSet (S i) :=
    ((regularMap_geometry h d i).1.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)).measurableSet
  have heq (i : α) : e k ∘ regularMap h d i = fun x : coordinateDomain d i => ε i k x :=
    localizedError_chart h hh d χ i k
  have henergy (i : α) (x : coordinateDomain d i) :
      normGradSqFun gU (e k) (regularMap h d i x) =
        physicalEnergy (regularMetric h d gU i) (ε i k) x := by
    rw [← regularMetric_gradient h d gU i (e k) (localizedError_smooth h σ χ hχ k) x, heq]
    rfl
  have hlocal' (i : α) := hlocal i k
  have hmass (i : α) : IntegrableOn (fun x => e k x ^ 2) (S i) μ ∧
      (∫ x in S i, e k x ^ 2 ∂μ) ≤ C i / ((k : ℝ)+1) := by
    rcases hlocal' i with ⟨hi, _, hb, _⟩
    have hfun : (fun x => e k x ^ 2) ∘ regularMap h d i =
        fun x : coordinateDomain d i => ε i k x ^ 2 := by
      funext x
      exact congrArg (fun z : ℝ => z^2) (congrFun (heq i) x)
    refine ⟨(regular_integrableOn_image h d gU i _ (J i)).mpr ?_, ?_⟩
    · rw [hfun]
      exact hi
    · rw [regular_integral_image h d gU i _ (J i)]
      exact (integral_congr_ae (Filter.Eventually.of_forall
        (fun x => congrFun hfun x))).trans_le hb
  have hener (i : α) : IntegrableOn (normGradSqFun gU (e k)) (S i) μ ∧
      (∫ x in S i, normGradSqFun gU (e k) x ∂μ) ≤ C i / ((k : ℝ)+1) := by
    rcases hlocal' i with ⟨_, hi, _, hb⟩
    have hfun : normGradSqFun gU (e k) ∘ regularMap h d i =
        physicalEnergy (regularMetric h d gU i) (ε i k) := funext (henergy i)
    refine ⟨(regular_integrableOn_image h d gU i _ (J i)).mpr ?_, ?_⟩
    · rw [hfun]
      exact hi
    · rw [regular_integral_image h d gU i _ (J i)]
      exact (integral_congr_ae (Filter.Eventually.of_forall (henergy i))).trans_le hb
  have hcovered (x : sectionDomain h σ) (hx : x.val ∈ tsupport χ) : ∃ i, x ∈ S i := by
    obtain ⟨i, y, hy, heq⟩ := hcover x.val hx
    have hyR : y ∈ Metric.closedBall (0 : Model (n + 2)) (d.R i) :=
      (Metric.ball_subset_closedBall).trans
        (Metric.closedBall_subset_closedBall (by linarith [d.r_pos i, d.r_lt_R i])) hy
    have hyΩ := d.closedBall_subset i hyR
    have hyD : y ∈ coordinateDomain d i := (d.chart_regular_iff i hyΩ).mp (heq ▸ x.property)
    refine ⟨i, ⟨y, hyD⟩, ?_, Subtype.ext heq⟩
    change ‖y‖ < d.r i / 2
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hm := finite_cover_integral μ S hS (fun x => e k x ^ 2)
    ((localizedError_smooth h σ χ hχ k).continuous.pow 2).aestronglyMeasurable
    (fun x => sq_nonneg _) (fun x hx => hcovered x (by
      by_contra hnot
      have hz := (localizedError_zero_off_support h σ χ k gU x hnot).1
      exact hx (by change localizedError h σ χ k x ^ 2 = 0; rw [hz]; simp))) (fun i => (hmass i).1)
  have he' := finite_cover_integral μ S hS (normGradSqFun gU (e k))
    (normGradSqFun_continuous gU (localizedError_smooth h σ χ hχ k)).aestronglyMeasurable
    (normGradSqFun_nonneg _ _) (fun x hx => hcovered x (by
      by_contra hnot
      exact hx (localizedError_zero_off_support h σ χ k gU x hnot).2))
    (fun i => (hener i).1)
  have hsum : (∑ i, C i / ((k : ℝ)+1)) ≤ (1 + ∑ i, C i) / ((k : ℝ)+1) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨hm.1,he'.1,
    (hm.2.trans (Finset.sum_le_sum (fun i _ => (hmass i).2))).trans hsum,
    (he'.2.trans (Finset.sum_le_sum (fun i _ => (hener i).2))).trans hsum⟩

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The actual geometric profiles approximate every signed compact ambient scalar core,
with a produced quantitative physical error bound and the coefficient-one native norm identity. -/
theorem core_approximation (h : LineMetric (E := Model (n + 2)) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : CoreContract h σ g := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  intro f hf hc
  have hgeom (k : ℕ) := globalProfile_mul h σ f hf hc k
  let hs := fun k => (hgeom k).1
  let hcs := fun k => (hgeom k).2.1
  have hsupport (k : ℕ) : tsupport (cut h σ f k) ⊆ tsupport f ∩ (U : Set M) :=
    (hgeom k).2.2
  have hrestrict (k : ℕ) := restrict_compactTest U (cut h σ f k) (hs k) (hcs k)
    (fun x hx => (hsupport k hx).2)
  let hsU := fun k => (hrestrict k).1
  let hcU := fun k => (hrestrict k).2.1
  have hex (k : ℕ) : (Subtype.val : U → M).extend (fun x : U => cut h σ f k x.val) 0 =
      cut h σ f k := (hrestrict k).2.2.2
  obtain ⟨N,d,_,hcover⟩ := exists_finite_normalized (tsupport f) hc (fun x _ => hσ x)
  obtain ⟨C,hC,hbound⟩ := finite_ambient_error_bounds h hh σ d f hf hcover g
  have ha : ∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g, x ∈ U :=
    SNCSectionVolumeNull.ae_ne_zero_of_localSNC σ hσ g
  have herr (k : ℕ) :
      Integrable (fun x => error h σ f k x ^ 2) (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g) ∧
      Integrable (normGradSqFun g (error h σ f k))
        (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g) ∧
      (∫ x, error h σ f k x ^ 2 ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g) +
        (∫ x, normGradSqFun g (error h σ f k) x ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g) ≤
        (2*C) / ((k : ℝ)+1) := by
    have he : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (error h σ f k) := (hs k).sub hf
    have hec : HasCompactSupport (error h σ f k) := (hcs k).sub hc
    have hv := scalar_sq_integrable g he hec
    have hg : Integrable (normGradSqFun g (error h σ f k))
        (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g) := gradient_integrable g g he hec
    have hvi := (open_integral_eq g U ha hv).2
    have hgi := (open_integral_eq g U ha hg).2
    have hGe : normGradSqFun (g.restrictOpen U) (localizedError h σ f k) =
        fun x : U => normGradSqFun g (error h σ f k) x.val := by
      funext x
      change g.inner x.val (gradFun (g.restrictOpen U) (fun y : U => error h σ f k y.val) x)
        (gradFun (g.restrictOpen U) (fun y : U => error h σ f k y.val) x) = _
      rw [gradient_restrict]
      rfl
    have H := hbound k
    unfold volumeOn at H
    have hb : (borel M).comap (Subtype.val : U → M) = borel U := borel_comap.symm
    have Hv := H.2.2.1
    have Hg := H.2.2.2
    rw [cast_integral hb
      (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g.restrictOpen U))
      (fun x => localizedError h σ f k x ^ 2)] at Hv
    rw [cast_integral hb
      (riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g.restrictOpen U))
      (normGradSqFun (g.restrictOpen U) (localizedError h σ f k))] at Hg
    rw [hGe] at Hg
    have hvmass : (∫ x : U, localizedError h σ f k x ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U (g.restrictOpen U)) =
        ∫ x, error h σ f k x ^ 2 ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g := hvi
    rw [hvmass] at Hv
    rw [hgi] at Hg
    refine ⟨hv,hg,?_⟩
    calc
      _ ≤ C / ((k : ℝ)+1) + C / ((k : ℝ)+1) := add_le_add Hv Hg
      _ = _ := by ring
  refine ⟨hs,hcs,hsU,hcU,2*C,by positivity,hsupport,hex,?_,?_,?_⟩
  · intro k
    have hm := scalarOpenH1Isometry_ofScalar g U (fun x : U => cut h σ f k x.val) (hsU k) (hcU k)
    simpa only [core,hex] using hm
  · intro k
    exact ⟨(herr k).1,(herr k).2.1,(herr k).2.2,
      core_sub_norm_sq g (cut h σ f k) f (hs k) hf (hcs k) hc⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hrate : Tendsto (fun k : ℕ => (2*C) / ((k : ℝ)+1)) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*C)
    have hsq := squeeze_zero
      (fun k => sq_nonneg ‖core g (cut h σ f k) (hs k) (hcs k) - core g f hf hc‖)
      (fun k => (core_sub_norm_sq g (cut h σ f k) f (hs k) hf (hcs k) hc).le.trans (herr k).2.2)
      hrate
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero,Function.comp_def] using ht

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Native minimal H¹ and L² restriction equivalences, produced by the actual
geometric core approximation and native physical divisor-nullity. -/
theorem removability (h : LineMetric (E := Model (n + 2)) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : RemovabilityContract h σ g := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let gU := g.restrictOpen U
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  let μU := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U gU
  have happ := core_approximation h hh σ hσ g
  have honto : Function.Surjective (scalarOpenH1Isometry g U) := by
    intro a
    change a ∈ Set.range (scalarOpenH1Isometry g U)
    refine UniformSpace.Completion.induction_on a (isClosed_range_scalarOpenH1Isometry g U) ?_
    intro S
    let f := TensorRSField.scalar0 S.toCcTensor.toSection
    have hf := TensorRSField.scalar0_smooth S.toCcTensor.toSection
    have hfc := SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor
    obtain ⟨hs,hcs,hsU,hcU,C,_,_,_,hext,_,ht⟩ := happ f hf hfc
    have hrange := (isClosed_range_scalarOpenH1Isometry g U).mem_of_tendsto ht
      (Eventually.of_forall (fun k => ⟨core gU (fun x : U => cut h σ f k x.val)
        (hsU k) (hcU k),hext k⟩))
    change smoothToTensorH1Compl g 0 0 S ∈ _
    convert hrange using 1
    exact congrArg (smoothToTensorH1Compl g 0 0)
      (SmoothCcTensorH1.eq_ofScalar_scalar0 g S)
  have htop : scalarRelativeFormDomain g (U : Set M) = ⊤ := by
    rw [← scalarOpenH1Isometry_range]
    exact LinearMap.range_eq_top.mpr honto
  have ha : ∀ᵐ x ∂μ, x ∈ U := SNCSectionVolumeNull.ae_ne_zero_of_localSNC σ hσ g
  have hm : MeasurePreserving (Subtype.val : U → M) μU μ :=
    ⟨continuous_subtype_val.measurable,open_volume_map_eq g U ha⟩
  have hL2 (w : Lp ℝ 2 μ) : scalarOpenL2Isometry g U
      (Lp.compMeasurePreserving (Subtype.val : U → M) hm w) = w := by
    apply Lp.ext
    have hv := scalarOpenL2Isometry_coe_of_ae g U
      (Lp.compMeasurePreserving (Subtype.val : U → M) hm w)
      ((w : M → ℝ) ∘ Subtype.val) (Lp.coeFn_compMeasurePreserving w hm)
    filter_upwards [hv,ha] with x hx hxU
    exact hx.trans (Subtype.val_injective.extend_apply
      ((w : M → ℝ) ∘ (Subtype.val : U → M)) 0 (⟨x,hxU⟩ : U))
  let R1 := (LinearIsometryEquiv.ofSurjective (scalarOpenH1Isometry g U) honto).symm
  let R2 := (LinearIsometryEquiv.ofSurjective (scalarOpenL2Isometry g U)
    (fun w => ⟨Lp.compMeasurePreserving (Subtype.val : U → M) hm w,hL2 w⟩)).symm
  have hR1 (a : TensorH1Compl gU 0 0) : R1.symm a = scalarOpenH1Isometry g U a := rfl
  have hR2 (w : Lp ℝ 2 μU) : R2.symm w = scalarOpenL2Isometry g U w := rfl
  have hrep (w : Lp ℝ 2 μ) (f : M → ℝ) (hf : (w : M → ℝ) =ᵐ[μ] f) :
      (R2 w : U → ℝ) =ᵐ[μU] (fun x : U => f x.val) := by
    have hw : R2 w = Lp.compMeasurePreserving (Subtype.val : U → M) hm w := by
      apply R2.symm.injective
      rw [R2.symm_apply_apply,hR2,hL2]
    rw [hw]
    exact (Lp.coeFn_compMeasurePreserving w hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hf)
  have hsquare (a : TensorH1Compl g 0 0) :
      scalarH1ToL2 gU (R1 a) = R2 (scalarH1ToL2 g a) := by
    apply R2.symm.injective
    rw [R2.symm_apply_apply,hR2]
    have H := scalarOpenH1Isometry_scalar g U (R1 a)
    change scalarH1ToL2 g (R1.symm (R1 a)) =
      scalarOpenL2Isometry g U (scalarH1ToL2 gU (R1 a)) at H
    simpa only [R1.symm_apply_apply] using H.symm
  have henergy (a b : TensorH1Compl g 0 0) :
      scalarMinimalEnergy gU (R1 a) (R1 b) = scalarMinimalEnergy g a b := by
    change inner ℝ (R1 a) (R1 b) - inner ℝ (scalarH1ToL2 gU (R1 a)) (scalarH1ToL2 gU (R1 b)) =
      inner ℝ a b - inner ℝ (scalarH1ToL2 g a) (scalarH1ToL2 g b)
    rw [R1.inner_map_map,hsquare,hsquare,R2.inner_map_map]
  refine ⟨htop,R1,R2,hR1,hR2,hrep,hsquare,henergy,?_,?_,?_,?_⟩
  · intro a
    have hgu := scalarMinimalEnergy_eq_integral_globalGradient gU (R1 a) (R1 a)
    have hgm := scalarMinimalEnergy_eq_integral_globalGradient g a a
    refine ⟨?_,hgu.1,hgm.1,hgu.2.symm.trans ((henergy a a).trans hgm.2)⟩
    have H := R2.inner_map_map (scalarH1ToL2 g a) (scalarH1ToL2 g a)
    rw [← hsquare] at H
    simpa only [L2.inner_def,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using H
  · intro f hf hc
    have hfcore : (scalarH1ToL2 g (core g f hf hc) : M → ℝ) =ᵐ[μ] f := by
      rw [core,scalarH1ToL2_smoothToTensorH1Compl]
      simpa only [SmoothCcTensor.scalar0_ofScalar] using
        (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f hf hc) 2).coeFn_toLp
    have hgrad : normGradSqFun gU (fun x : U => f x.val) =
        fun x : U => normGradSqFun g f x.val := by
      funext x
      change g.inner x.val (gradFun gU (fun y : U => f y.val) x)
        (gradFun gU (fun y : U => f y.val) x) = _
      rw [gradient_restrict]
      rfl
    have hg : Integrable (normGradSqFun g f) μ := gradient_integrable g g hf hc
    have hgi := open_integral_eq g U ha hg
    refine ⟨?_,?_,?_,?_⟩
    · rw [hsquare]
      exact hrep _ _ hfcore
    · rw [hgrad]
      exact hgi.1
    · rw [hgrad]
      exact hgi.2
    · obtain ⟨hs,hcs,hsU,hcU,C,_,_,_,hext,_,ht⟩ := happ f hf hc
      refine ⟨hsU,hcU,?_⟩
      have hlim := R1.continuous.continuousAt.tendsto.comp ht
      apply hlim.congr'
      exact Eventually.of_forall (fun k => by
        change R1 (core g (cut h σ f k) (hs k) (hcs k)) = _
        rw [← hext k,← hR1,R1.apply_symm_apply])
  · intro q hq hqc
    have he := zeroExtend_compactTest g U q hq hqc
    exact ⟨he.1,he.2.1,scalarOpenH1Isometry_ofScalar g U q hq hqc⟩
  · intro S1 S2 hS1 hS2
    constructor
    · ext a
      apply S1.symm.injective
      rw [S1.symm_apply_apply,hS1,← hR1,R1.symm_apply_apply]
    · apply LinearIsometryEquiv.ext
      intro w
      apply S2.symm.injective
      rw [S2.symm_apply_apply,hS2,← hR2,R2.symm_apply_apply]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The complete approved native geometric removability family. -/
theorem fullProp (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : FullProp h σ := by
  intro hh hσ g
  exact ⟨core_approximation h hh σ hσ g,physical_restriction h σ hσ g,
    removability h hh σ hσ g⟩

/-- All original geometric contexts of the native contract, with no added hypothesis. -/
theorem nativeContract : NativeContract.{u,v} := by
  intro n M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ h σ
  exact fullProp h σ

end DifferentialGeometry.ComplexDifferential.SNCAmbientScalarH1Removability
