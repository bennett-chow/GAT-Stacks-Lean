/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TensorSplit
import RicciFlow.Bamler.Entropy.PointedPerelmanEndpoints
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-! # Theorem 15.69, (T-1a): Perelman's monotonicity integrated over a scale band (J698)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69, second paragraph
(l.5607–5614), with Perelman's formula (`eq_ddt_2_NN`, l.1864–1866):
`d/dτ 𝒲(τ) = -2τ ∫ |Ric + ∇²f - g/(2τ)|² dν_{T-τ}`, integrated over `[a, b]`.

`Thm1569RowTensorBandStatement` (`Thm1569TensorSplit.lean:195`, frozen) is proved here
(`thm1569RowTensorBand`), in three steps.

* (T-1a-id) `thm1569FrameDefect_eq_ofReal_normSq0S`: for a model-general manifold the frame
  supremum `thm1569FrameDefect` is the tensor norm `normSq0S` of `Ric + ∇²f - c g`
  (model/universe port of `frameSolitonDefect_eq_ofReal_normSq0S`); no `hessTensorAt`.
* (T-1a-port) `thm1569Row_wEntropy_hasDerivWithinAt`: on a row containing `[T - A, T]`,
  `𝒲` has derivative `-(row inner defect)` within `(0, A]`, from the library identity
  `pointedWEntropy_hasDerivWithinAt_scale` (model `E`, `M : Type u`), the kernel measure
  `dν = K dg` and `kernelPotential = perelmanPotential`.
* (T-1a-int) `thm1569_setLIntegral_le_of_hasDerivWithinAt`: FTC for a function whose
  derivative is minus a finite nonnegative function (the derivative is automatically integrable).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (T-1a-id): the frame supremum is the tensor norm, model-general -/

section Frame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The tensor norm `|Ric + ∇²f - c g|²_g` at `p`, `∇²f = hessianSec`. -/
def thm1569SolitonNormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (p : M) : ℝ :=
  normSq0S g p 2 (metricRicciAt g p + hessianSec (metricCov g) (metricCov_smooth g) f hf p -
    c • metricTensor0S g p)

theorem thm1569SolitonNormSq_nonneg (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (p : M) : 0 ≤ thm1569SolitonNormSq g hf c p :=
  normSq0S_nonneg g p 2 _

/-- The tensor norm of `Ric + ∇²f - c g` is continuous. -/
theorem thm1569SolitonNormSq_continuous (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) :
    Continuous (thm1569SolitonNormSq g hf c) := by
  have h := normSq0S_cont g
    (metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf - c • metricTensorField g)
  unfold thm1569SolitonNormSq
  convert h using 3 with x
  ext v
  simp [metricTensorField_apply, metricTensor0S_apply]

variable [I.Boundaryless] in
/-- In a `g`-orthonormal frame, the sum of squared entries of `Ric + ∇²f - c g` is its tensor
norm. -/
theorem thm1569FrameSum_eq_normSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) {p : M}
    (e : Fin (Module.finrank ℝ E') → TangentSpace I p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    ∑ j, ∑ k, (metricRicciAt g p (vec2 (e j) (e k)) + hessFun g f p (e j) (e k) -
        c * g.inner p (e j) (e k)) ^ 2 = thm1569SolitonNormSq g hf c p := by
  have hON : ∀ j k, g.inner p (thm1569OrthonormalFrameBasis g e he j)
      (thm1569OrthonormalFrameBasis g e he k) = if j = k then 1 else 0 := by
    intro j k
    rw [thm1569OrthonormalFrameBasis_apply, thm1569OrthonormalFrameBasis_apply, he]
  unfold thm1569SolitonNormSq
  rw [normSq0S_two_eq_sum_sq_of_orthonormal g (thm1569OrthonormalFrameBasis g e he) hON]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hv : (fun i : Fin 2 => if i = 0 then thm1569OrthonormalFrameBasis g e he j
      else thm1569OrthonormalFrameBasis g e he k) = vec2 (e j) (e k) := by
    funext i
    simp only [thm1569OrthonormalFrameBasis_apply, vec2]
  rw [hv]
  congr 1
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    hessianSec_metricCov_eq_hessFun, metricTensor0S_apply, smul_eq_mul]
  rfl

variable [I.Boundaryless] in
/-- **(T-1a-id)** The frame supremum `thm1569FrameDefect` is the tensor norm. -/
theorem thm1569FrameDefect_eq_ofReal_normSq [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (p : M) : thm1569FrameDefect g f c p = ENNReal.ofReal (thm1569SolitonNormSq g hf c p) := by
  obtain ⟨e₀, he₀⟩ := thm1569_exists_orthonormalFrame g p
  unfold thm1569FrameDefect
  apply le_antisymm
  · exact iSup₂_le fun e he => le_of_eq (by rw [thm1569FrameSum_eq_normSq g hf c e he])
  · exact le_iSup₂_of_le e₀ he₀ (le_of_eq (by rw [thm1569FrameSum_eq_normSq g hf c e₀ he₀]))

end Frame

/-! ## The weighted defect against a density -/

section Density

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Against the density `u dg`, the lintegral of `2τ · (frame defect of the Perelman potential
of `u`)` is `2τ ∫ u |Ric + ∇²f - g/(2τ)|² dg`. -/
theorem thm1569_lintegral_frameDefect_withDensity (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x, ENNReal.ofReal (2 * τ) *
        thm1569FrameDefect g (perelmanPotential (Module.finrank ℝ E') τ u) (1 / (2 * τ)) x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (u x)) =
    ENNReal.ofReal (2 * τ * ∫ x, u x * thm1569SolitonNormSq g
      (perelmanPotential_contMDiff (Module.finrank ℝ E') hτ hu hpos) (1 / (2 * τ)) x
        ∂riemannianVolumeMeasure I M g) := by
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E') hτ hu hpos
  have hNc := thm1569SolitonNormSq_continuous g hf (1 / (2 * τ))
  have hpt : ∀ x, ENNReal.ofReal (2 * τ) *
      thm1569FrameDefect g (perelmanPotential (Module.finrank ℝ E') τ u) (1 / (2 * τ)) x =
      ENNReal.ofReal (2 * τ * thm1569SolitonNormSq g hf (1 / (2 * τ)) x) := by
    intro x
    rw [thm1569FrameDefect_eq_ofReal_normSq g hf, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt]
  have hmN : Measurable fun x =>
      ENNReal.ofReal (2 * τ * thm1569SolitonNormSq g hf (1 / (2 * τ)) x) :=
    (continuous_const.mul hNc).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hu.continuous.measurable.ennreal_ofReal hmN]
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hint : Integrable (fun x => 2 * τ * (u x * thm1569SolitonNormSq g hf (1 / (2 * τ)) x))
      (riemannianVolumeMeasure I M g) :=
    (continuous_const.mul (hu.continuous.mul hNc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => mul_nonneg (by positivity)
      (mul_nonneg (hpos x).le (thm1569SolitonNormSq_nonneg g hf _ x)))]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hpos x).le]
  congr 1
  ring

end Density

/-! ## (T-1a-int): the fundamental theorem of calculus for a dissipated quantity -/

/-- **(T-1a-int)** If `w' = -F` within `(0, A]` with `F` finite, then for `0 < a ≤ b < A`,
`∫_a^b F ≤ w(a) - w(b)` (in fact equality; `F ≥ 0` makes `-w` monotone, so `F` is integrable). -/
theorem thm1569_setLIntegral_le_of_hasDerivWithinAt {w : ℝ → ℝ} {F : ℝ → ℝ≥0∞} {A a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbA : b < A)
    (hd : ∀ τ ∈ Ioc 0 A, HasDerivWithinAt w (-(F τ).toReal) (Ioc 0 A) τ)
    (hF : ∀ τ ∈ Ioc 0 A, F τ ≠ ⊤) :
    ∫⁻ τ in Icc a b, F τ ≤ ENNReal.ofReal (w a - w b) := by
  have hsub : Icc a b ⊆ Ioc 0 A := fun τ hτ => ⟨ha.trans_le hτ.1, hτ.2.trans hbA.le⟩
  have hcont : ContinuousOn (fun τ => -w τ) (Icc a b) := fun τ hτ =>
    ((hd τ (hsub hτ)).continuousWithinAt.mono hsub).neg
  have hderiv : ∀ τ ∈ Ioo a b, HasDerivAt (fun τ => -w τ) (F τ).toReal τ := by
    intro τ hτ
    have h := ((hd τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Ioc_mem_nhds (ha.trans hτ.1) (hτ.2.trans hbA))).neg
    rwa [neg_neg] at h
  have hint : IntegrableOn (fun τ => (F τ).toReal) (Icc a b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := fun τ => (F τ).toReal) (a := a) (b := b)
      (μ := volume)).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun _ _ => ENNReal.toReal_nonneg)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hFTC
  calc ∫⁻ τ in Icc a b, F τ = ∫⁻ τ in Icc a b, ENNReal.ofReal (F τ).toReal :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ =>
          (ENNReal.ofReal_toReal (hF τ (hsub hτ))).symm
    _ = ENNReal.ofReal (∫ τ in Icc a b, (F τ).toReal) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
    _ = ENNReal.ofReal (w a - w b) := by
        rw [hFTC]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (w a - w b) := le_rfl

/-! ## (T-1a-port) and (T-1a) on a row -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- The row inner defect at scale `τ`: `∫ 2τ |Ric + ∇²f - g/(2τ)|² dν_{p,T; T-τ}`, the integrand
of `thm1569RowTensorDefect`. -/
def thm1569RowInnerDefect {Y : ℝ} (X : LimitRow.{u} E Y) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (2 * τ) *
      thm1569FrameDefect (X.S.base.metric (X.T - τ))
        (kernelPotential X.S.base.metric X.K (X.T - τ) X.T X.p) (1 / (2 * τ)) x
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - τ)

/-- **(T-1a-port) Perelman's formula on a row**, model `E`, `M : Type u`: on a row containing
`[T - A, T]`, `𝒲(τ) = 𝒲(g_{T-τ}, K(p, T; ·, T - τ), τ)` has derivative minus the (finite) row
inner defect within `(0, A]`. -/
theorem thm1569Row_wEntropy_hasDerivWithinAt {Y : ℝ} (X : LimitRow.{u} E Y) {A : ℝ}
    (hA : 0 < A) (hslab : Icc (X.T - A) X.T ⊆ X.D.carrier) {τ : ℝ} (hτ : τ ∈ Ioc 0 A) :
    HasDerivWithinAt (fun r => densityWEntropy (X.S.base.metric (X.T - r)) r
        (fun x => X.K X.p X.T x (X.T - r)))
      (-(thm1569RowInnerDefect X τ).toReal) (Ioc 0 A) τ ∧ thm1569RowInnerDefect X τ ≠ ⊤ := by
  have hlt : X.T - A < X.T := sub_lt_self _ hA
  have hK := X.kernel _ _ hlt hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn X.flow.metric_local_extension hslab
  have hflow : Ioo (X.T - A) X.T ⊆ X.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans X.regular
  have hIoc : Ioc (0 : ℝ) (X.T - (X.T - A)) = Ioc 0 A := by rw [sub_sub_cancel]
  have hτ' : τ ∈ Ioc 0 (X.T - (X.T - A)) := by rw [hIoc]; exact hτ
  have hd := pointedWEntropy_hasDerivWithinAt_scale X.S X.isSolutionOn hK hg le_rfl hflow
    hslab hτ' X.p
  dsimp only at hd
  rw [hIoc] at hd
  have has : X.T - A ≤ X.T - τ := by linarith [hτ.2]
  have hst : X.T - τ < X.T := by linarith [hτ.1]
  have hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => X.K X.p X.T y (X.T - τ)) :=
    (hK.smooth.contMDiff_spatial has hst le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos : ∀ y, 0 < X.K X.p X.T y (X.T - τ) := hK.positive (X.T - τ) X.T has hst le_rfl X.p
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ.1 hk hpos
  have hpot : kernelPotential X.S.base.metric X.K (X.T - τ) X.T X.p =
      perelmanPotential (Module.finrank ℝ E) τ (fun y => X.K X.p X.T y (X.T - τ)) := by
    have h := perelmanPotential_eq_kernelPotential hK has hst le_rfl X.p
    rw [sub_sub_cancel] at h
    exact h.symm
  have hval : thm1569RowInnerDefect X τ = ENNReal.ofReal (2 * τ * ∫ x,
      X.K X.p X.T x (X.T - τ) * thm1569SolitonNormSq (X.S.base.metric (X.T - τ)) hf
        (1 / (2 * τ)) x ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.M (X.S.base.metric (X.T - τ))) := by
    rw [thm1569RowInnerDefect, hpot, conjugateKernelMeasure_of_lt X.S.base.metric X.K hst X.p]
    exact thm1569_lintegral_frameDefect_withDensity (X.S.base.metric (X.T - τ)) hk hpos hτ.1
  have hnn : 0 ≤ 2 * τ * ∫ x, X.K X.p X.T x (X.T - τ) *
      thm1569SolitonNormSq (X.S.base.metric (X.T - τ)) hf (1 / (2 * τ)) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.M (X.S.base.metric (X.T - τ)) :=
    mul_nonneg (by linarith [hτ.1]) (integral_nonneg fun x =>
      mul_nonneg (hpos x).le (thm1569SolitonNormSq_nonneg _ hf _ x))
  rw [hval, ENNReal.toReal_ofReal hnn, ← neg_mul, ← neg_mul]
  unfold thm1569SolitonNormSq
  exact ⟨hd, ENNReal.ofReal_ne_top⟩

variable (E) in
/-- **(T-1a) PROVED.** On a row containing `[T - 2b, T]`, `0 < a ≤ b`, the band defect
`∫_a^b ∫ 2τ |Ric + ∇²f - g/(2τ)|² dν_{T-τ} dτ` is at most `𝒲(a) - 𝒲(b)`. -/
theorem thm1569RowTensorBand : Thm1569RowTensorBandStatement.{u} E := by
  intro _ Y X a b ha hab hslab
  have hb : 0 < b := ha.trans_le hab
  have hA : 0 < 2 * b := by positivity
  change ∫⁻ τ in Icc a b, thm1569RowInnerDefect X τ ≤ _
  exact thm1569_setLIntegral_le_of_hasDerivWithinAt
    (w := fun r => densityWEntropy (X.S.base.metric (X.T - r)) r
      (fun x => X.K X.p X.T x (X.T - r)))
    ha hab (by linarith) (fun τ hτ => (thm1569Row_wEntropy_hasDerivWithinAt X hA hslab hτ).1)
    (fun τ hτ => (thm1569Row_wEntropy_hasDerivWithinAt X hA hslab hτ).2)

end RicciFlow.Bamler.Structure
