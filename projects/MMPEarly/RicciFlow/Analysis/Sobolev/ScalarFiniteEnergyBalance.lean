/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteForcedEvolution
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-!
# Physical energy balance for finite compact scalar trials

Actual compact scalar trial functions define the native trial map. Differentiation
of the changing-volume mass is derived from the metric family and compact support.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
section FinitePairing
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def trialEntry (i j : Fin (Module.finrank ℝ V)) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ (stdOrthonormalBasis ℝ V i)).smulRight
    (innerSL ℝ (stdOrthonormalBasis ℝ V j))

private def trialPairing (φ : Fin (Module.finrank ℝ V) → X → ℝ)
    (μ : Measure X) (ρ : X → ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i, ∑ j, (∫ x, ρ x * φ i x * φ j x ∂μ) • trialEntry i j

private lemma trialPairing_apply (φ : Fin (Module.finrank ℝ V) → X → ℝ)
    (μ : Measure X) (ρ : X → ℝ)
    (hρ : ∀ i j, Integrable (fun x => ρ x * φ i x * φ j x) μ) (u v : V) :
    trialPairing φ μ ρ u v = ∫ x, ρ x *
      (∑ i, ⟪stdOrthonormalBasis ℝ V i, u⟫_ℝ * φ i x) *
      (∑ j, ⟪stdOrthonormalBasis ℝ V j, v⟫_ℝ * φ j x) ∂μ := by
  let c := fun i => ⟪stdOrthonormalBasis ℝ V i, u⟫_ℝ
  let d := fun j => ⟪stdOrthonormalBasis ℝ V j, v⟫_ℝ
  have he : (fun x => ρ x * (∑ i, c i * φ i x) * (∑ j, d j * φ j x)) =
      fun x => ∑ i, ∑ j, (c i * d j) * (ρ x * φ i x * φ j x) := by
    funext x
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change trialPairing φ μ ρ u v =
    ∫ x, ρ x * (∑ i, c i * φ i x) * (∑ j, d j * φ j x) ∂μ
  rw [he, integral_finsetSum]
  · have hj (i) := integral_finsetSum Finset.univ
      (fun j _ => (hρ i j).const_mul (c i * d j))
    simp_rw [hj, integral_const_mul]
    simp only [trialPairing, sum_apply, smul_apply, trialEntry,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [c, d]
    ring
  · intro i _
    exact integrable_finsetSum Finset.univ (fun j _ => (hρ i j).const_mul (c i * d j))
end FinitePairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar represented by a finite family in the canonical orthonormal coordinates. -/
def scalarCompactTrialFunction (φ : Fin (Module.finrank ℝ W) → M → ℝ) (w : W) : M → ℝ :=
  fun x => ∑ i, ⟪stdOrthonormalBasis ℝ W i, w⟫_ℝ * φ i x

/-- The actual compact scalar lifts define a continuous native H¹ trial map. -/
def scalarCompactTrialMap (g₀ : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) : W →L[ℝ] TensorH1Compl g₀ 0 0 :=
  ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ W i)).smulRight
    (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ (φ i) (hφ i) (hφc i)⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma trial_smooth (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i)) (w : W) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCompactTrialFunction φ w) :=
  ContMDiff.sum fun i _ => contMDiff_const.mul (hφ i)

omit [SigmaCompactSpace M] in
/-- One compact set contains the support of every actual trial scalar, before time or data. -/
theorem scalarCompactTrialFunction_support
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφc : ∀ i, HasCompactSupport (φ i)) :
    ∃ Kx : Set M, IsCompact Kx ∧ ∀ w : W, tsupport (scalarCompactTrialFunction φ w) ⊆ Kx := by
  let Kx := ⋃ i, tsupport (φ i)
  have hK : IsCompact Kx := isCompact_iUnion hφc
  refine ⟨Kx, hK, fun w => closure_minimal ?_ hK.isClosed⟩
  intro x hx
  by_contra hn
  have hz (i) : φ i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩))
  exact hx (by simp [scalarCompactTrialFunction, hz])

omit [SigmaCompactSpace M] in
private lemma trial_compact (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    HasCompactSupport (scalarCompactTrialFunction φ w) := by
  obtain ⟨Kx, hK, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  exact hK.of_isClosed_subset isClosed_closure (hsub w)

private lemma scalar_lift_ae (g₀ : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (fun x => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩) x) =ᵐ[riemannianVolumeMeasure I M g₀] f := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ f hf hfc) 2).coeFn_toLp

/-- The native trial map represents the original actual finite scalar sum. -/
theorem scalarCompactTrialMap_scalar (g₀ : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    (fun x => scalarH1ToL2 g₀ (scalarCompactTrialMap g₀ φ hφ hφc w) x)
      =ᵐ[riemannianVolumeMeasure I M g₀] scalarCompactTrialFunction φ w := by
  simp only [scalarCompactTrialMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_sum, map_smul]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hi (i : Fin (Module.finrank ℝ W)) :
      (fun x => (⟪stdOrthonormalBasis ℝ W i, w⟫_ℝ •
        scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
          ⟨SmoothCcTensor.ofScalar g₀ (φ i) (hφ i) (hφc i)⟩)) x)
        =ᵐ[riemannianVolumeMeasure I M g₀]
          (fun x => ⟪stdOrthonormalBasis ℝ W i, w⟫_ℝ * φ i x) := by
    filter_upwards [Lp.coeFn_smul ⟪stdOrthonormalBasis ℝ W i, w⟫_ℝ
      (scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
        ⟨SmoothCcTensor.ofScalar g₀ (φ i) (hφ i) (hφc i)⟩)),
      scalar_lift_ae g₀ (φ i) (hφ i) (hφc i)] with x hx hy
    simpa only [Pi.smul_apply, smul_eq_mul, hy] using hx
  filter_upwards [Filter.eventually_all.mpr hi] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

private lemma trial_core (g₀ : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    scalarCompactTrialMap g₀ φ hφ hφc w = smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ (scalarCompactTrialFunction φ w)
        (trial_smooth φ hφ w) (trial_compact φ hφc w)⟩ := by
  apply scalarH1ToL2_injective g₀
  apply Lp.ext
  exact (scalarCompactTrialMap_scalar g₀ φ hφ hφc w).trans
    (scalar_lift_ae g₀ _ (trial_smooth φ hφ w) (trial_compact φ hφc w)).symm

/-- The finite native compact trial retains the actual physical mass and gradient energy. -/
theorem scalarCompactTrialMap_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (t : K) (u v : W) :
    let raw := scalarCompactTrialFunction φ
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    Integrable (fun x => raw u x * raw v x) (riemannianVolumeMeasure I M (g t.val)) ∧
    Integrable (fun x => (g t.val).inner x (gradFun (g t.val) (raw u) x)
      (gradFun (g t.val) (raw v) x)) (riemannianVolumeMeasure I M (g t.val)) ∧
    scalarMetricFamilyMass g₀ g hb t (J u) (J v) =
      ∫ x, raw u x * raw v x ∂riemannianVolumeMeasure I M (g t.val) ∧
    scalarMetricFamilyEnergy g₀ g hb t (J u) (J v) =
      ∫ x, (g t.val).inner x (gradFun (g t.val) (raw u) x)
        (gradFun (g t.val) (raw v) x) ∂riemannianVolumeMeasure I M (g t.val) := by
  dsimp only
  rw [trial_core, trial_core]
  exact scalarMetricFamilyForms_core g₀ g hb _ _
    (trial_smooth φ hφ u) (trial_smooth φ hφ v) (trial_compact φ hφc u)
    (trial_compact φ hφc v) t

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gram_smooth {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
      (D.regular ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  apply chartGramMatrix_joint_contMDiffOn g D.regular
  intro p hp
  exact (hg.metricCLMSmoothAt (t := p.1) (x := p.2)
    (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma trace_joint_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric (I := I) g p.1 p.2)
      (D.regular ×ˢ (univ : Set M)) :=
  continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    (I := I) (g := g) D.regular_isOpen (gram_smooth hg)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma trace_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular) :
    Continuous (fun x : M => traceTimeDerivMetric (I := I) g t x) := by
  have hs : Continuous (fun x : M => (t, x)) := continuous_const.prodMk continuous_id
  exact ContinuousOn.comp_continuous
    (g := fun p : ℝ × M => traceTimeDerivMetric (I := I) g p.1 p.2)
    (f := fun x : M => (t, x)) (s := D.regular ×ˢ (univ : Set M))
    (trace_joint_continuous hg) hs (fun x => ⟨ht, mem_univ x⟩)

omit [I.Boundaryless] in
/-- Compact support and actual metric-volume variation produce the physical mass derivative. -/
theorem scalarCompactMass_hasDerivAt {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hfc : HasCompactSupport f)
    {t : ℝ} (ht : t ∈ D.regular) :
    Integrable (fun x => traceTimeDerivMetric (I := I) g t x * f x * h x)
      (riemannianVolumeMeasure I M (g t)) ∧
    HasDerivAt (fun r => ∫ x, f x * h x ∂riemannianVolumeMeasure I M (g r))
      ((1 / 2) * ∫ x, traceTimeDerivMetric (I := I) g t x * f x * h x
        ∂riemannianVolumeMeasure I M (g t)) t := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hc := ((trace_continuous hg ht).mul hf.continuous).mul hh.continuous
  refine ⟨hc.integrable_of_hasCompactSupport hfc.mul_left.mul_right, ?_⟩
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support g
    D.regular_isOpen (gram_smooth hg) (fun _ x => f x * h x)
    (((hf.mul hh).comp contMDiff_snd).contMDiffOn.of_le (by simp)) hfc
    (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]) ht
  simp only [deriv_const, zero_add, riemannianMeasureFamily_def] at hd
  have he : (fun x => (1 / 2) * traceTimeDerivMetric (I := I) g t x * (f x * h x)) =
      fun x => (1 / 2) * (traceTimeDerivMetric (I := I) g t x * f x * h x) := by
    funext x
    ring
  rwa [he, integral_const_mul] at hd

omit [I.Boundaryless] [FiniteDimensional ℝ W] in
private lemma trial_pair_integrable (q : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (i j : Fin (Module.finrank ℝ W)) :
    Integrable (fun x => (1 : ℝ) * φ i x * φ j x) (riemannianVolumeMeasure I M q) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  simp only [one_mul]
  exact ((hφ i).continuous.mul (hφ j).continuous).integrable_of_hasCompactSupport
    (hφc i).mul_right

omit [I.Boundaryless] in
private lemma trial_mass_deriv {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun r => trialPairing φ (riemannianVolumeMeasure I M (g r)) (fun _ => 1))
      ((1 / 2 : ℝ) • trialPairing φ (riemannianVolumeMeasure I M (g t))
        (traceTimeDerivMetric (I := I) g t)) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      ((scalarCompactMass_hasDerivAt hg (φ i) (φ j) (hφ i) (hφ j) (hφc i) ht).2).smul_const
        (trialEntry (V := W) i j)))
  simpa only [trialPairing, one_mul, Finset.smul_sum, smul_smul] using hd

omit [I.Boundaryless] in
/-- The actual moving-volume mass of differentiable finite trial coefficients has the
physical product derivative, including the metric trace term. -/
theorem scalarCompactTrialMass_hasDerivWithinAt {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    {S : Set ℝ} {t : ℝ} (ht : t ∈ D.regular)
    {U : ℝ → W} {u' : W} (hU : HasDerivWithinAt U u' S t) :
    let raw := scalarCompactTrialFunction φ
    HasDerivWithinAt (fun r => ∫ x, (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r))
      (2 * (∫ x, raw u' x * raw (U t) x ∂riemannianVolumeMeasure I M (g t)) +
        (1 / 2) * ∫ x, traceTimeDerivMetric (I := I) g t x * (raw (U t) x)^2
          ∂riemannianVolumeMeasure I M (g t)) S t := by
  dsimp only
  have hm (r : ℝ) (u v : W) :
      trialPairing φ (riemannianVolumeMeasure I M (g r)) (fun _ => 1) u v =
        ∫ x, scalarCompactTrialFunction φ u x * scalarCompactTrialFunction φ v x
          ∂riemannianVolumeMeasure I M (g r) := by
    simpa only [one_mul, scalarCompactTrialFunction] using
      trialPairing_apply φ (riemannianVolumeMeasure I M (g r)) (fun _ => 1)
        (trial_pair_integrable (g r) φ hφ hφc) u v
  have hT (u v : W) :
      trialPairing φ (riemannianVolumeMeasure I M (g t))
        (traceTimeDerivMetric (I := I) g t) u v =
      ∫ x, traceTimeDerivMetric (I := I) g t x *
        scalarCompactTrialFunction φ u x * scalarCompactTrialFunction φ v x
        ∂riemannianVolumeMeasure I M (g t) :=
    trialPairing_apply φ _ _ (fun i j =>
      (scalarCompactMass_hasDerivAt hg (φ i) (φ j) (hφ i) (hφ j) (hφc i) ht).1) u v
  have hd := ((trial_mass_deriv hg φ hφ hφc ht).hasDerivWithinAt.clm_apply hU).clm_apply hU
  simp only [add_apply, smul_apply, smul_eq_mul, hm, hT] at hd
  have hs : (∫ x, scalarCompactTrialFunction φ (U t) x *
      scalarCompactTrialFunction φ u' x ∂riemannianVolumeMeasure I M (g t)) =
      ∫ x, scalarCompactTrialFunction φ u' x * scalarCompactTrialFunction φ (U t) x
        ∂riemannianVolumeMeasure I M (g t) := by
    congr 1
    funext x
    ring
  rw [hs] at hd
  simpa only [pow_two, mul_assoc, two_mul, add_comm, add_left_comm, add_assoc] using hd

variable (g₀ : SmoothRiemannianMetric I M)
  {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
  (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
  (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
  (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
  (φ : Fin (Module.finrank ℝ W) → M → ℝ)
  (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
  (hφc : ∀ i, HasCompactSupport (φ i))
  (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
  (f : Icc lo hi → W →L[ℝ] ℝ) (hf : Continuous f)

include hf in
/-- The literal forced finite evolution satisfies the physical energy balance for the
actual changing volume, with its metric trace term derived from compact support. -/
theorem scalarFiniteEnergyBalance (s : Icc lo hi) (u₀ : W)
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let raw := scalarCompactTrialFunction φ
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u₀
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x (gradFun (g r) (raw (U r)) x)
      (gradFun (g r) (raw (U r)) x) ∂riemannianVolumeMeasure I M (g r)
    Mss t = scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ (J (U t)) (J (U t)) ∧
    Ens t = scalarMetricFamilyEnergy g₀ g hb ⟨t, ht⟩ (J (U t)) (J (U t)) ∧
    0 ≤ Mss t ∧ 0 ≤ Ens t ∧
    HasDerivWithinAt Mss
      (2 * f ⟨t, ht⟩ (U t) - 2 * Ens t + (1 / 2) *
        ∫ x, traceTimeDerivMetric (I := I) g t x * (raw (U t) x)^2
          ∂riemannianVolumeMeasure I M (g t)) (Icc lo hi) t := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u₀
  let u' := -(scalarFiniteEvolution g₀ g hb J hJ ⟨t, ht⟩) (U t) +
    scalarFiniteForcing g₀ hb J hJ f ⟨t, ht⟩
  have hp := scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨t, ht⟩ (U t) (U t)
  have hc := scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨t, ht⟩ u' (U t)
  have hv := (scalarFiniteForcedEvolution_solution g₀ hg hlt hKD hb J hJ f hf s u₀).2.1
    t ht (U t)
  have hd := scalarCompactTrialMass_hasDerivWithinAt hg φ hφ hφc (hKD ht)
    (scalarFiniteForcedEvolution_hasDerivWithinAt g₀ hg hlt hKD hb J hJ f hf s u₀ t ht)
  dsimp only
  refine ⟨?_, hp.2.2.2.symm, integral_nonneg (fun x => sq_nonneg _),
    integral_nonneg (fun x => metric_inner_self_nonneg _ _ _), ?_⟩
  · simpa only [pow_two] using hp.2.2.1.symm
  · convert hd using 1
    rw [← hc.2.2.1]
    rw [← hp.2.2.2]
    linarith

include hf in
/-- Ricci flow turns the metric trace in the physical mass identity into minus the
scalar-curvature mass term, with integrability supplied by compact trial support. -/
theorem scalarFiniteEnergyBalance_ricciFlow (s : Icc lo hi) (u₀ : W)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    let raw := scalarCompactTrialFunction φ
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ f s u₀
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x (gradFun (g r) (raw (U r)) x)
      (gradFun (g r) (raw (U r)) x) ∂riemannianVolumeMeasure I M (g r)
    Integrable (fun x => metricScalarAt (g t) x * (raw (U t) x)^2)
      (riemannianVolumeMeasure I M (g t)) ∧
    HasDerivWithinAt Mss
      (2 * f ⟨t, ht⟩ (U t) - 2 * Ens t -
        ∫ x, metricScalarAt (g t) x * (raw (U t) x)^2
          ∂riemannianVolumeMeasure I M (g t)) (Icc lo hi) t := by
  let raw := scalarCompactTrialFunction φ
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb
    (scalarCompactTrialMap g₀ φ hφ hφc) hJ f s u₀
  have htrace := PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
    g (hpde t ht)
  have hi := (scalarCompactMass_hasDerivAt hg (raw (U t)) (raw (U t))
    (trial_smooth φ hφ _) (trial_smooth φ hφ _) (trial_compact φ hφc _) (hKD ht)).1
  have he : (fun x => metricScalarAt (g t) x * (raw (U t) x)^2) =
      fun x => (-1 / 2 : ℝ) *
        (traceTimeDerivMetric (I := I) g t x * raw (U t) x * raw (U t) x) := by
    funext x
    rw [htrace]
    ring
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hi.const_mul _
  · have hd := (scalarFiniteEnergyBalance g₀ hg hlt hKD hb φ hφ hφc hJ f hf s u₀ t ht).2.2.2.2
    have he' : (fun x => traceTimeDerivMetric (I := I) g t x * (raw (U t) x)^2) =
        fun x => (-2 : ℝ) * (metricScalarAt (g t) x * (raw (U t) x)^2) := by
      funext x
      rw [htrace]
      ring
    dsimp only at hd ⊢
    rw [he', integral_const_mul] at hd
    convert hd using 1
    ring

include hf in
/-- A scalar-curvature lower bound gives the correct one-sided physical energy inequality. -/
theorem scalarFiniteEnergyBalance_derivWithin_le (s : Icc lo hi) (u₀ : W)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (_hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x)
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    let raw := scalarCompactTrialFunction φ
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ f s u₀
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x (gradFun (g r) (raw (U r)) x)
      (gradFun (g r) (raw (U r)) x) ∂riemannianVolumeMeasure I M (g r)
    derivWithin Mss (Icc lo hi) t ≤ 2 * f ⟨t, ht⟩ (U t) - 2 * Ens t + κ * Mss t := by
  let raw := scalarCompactTrialFunction φ
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb
    (scalarCompactTrialMap g₀ φ hφ hφc) hJ f s u₀
  have hrf := scalarFiniteEnergyBalance_ricciFlow g₀ hg hlt hKD hb φ hφ hφc hJ f hf
    s u₀ hpde t ht
  have hi : Integrable (fun x => (raw (U t) x)^2) (riemannianVolumeMeasure I M (g t)) := by
    simpa only [pow_two] using
      (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc ⟨t, ht⟩ (U t) (U t)).1
  have hh := integral_mono (hi.const_mul (-κ)) hrf.1
    (fun x => mul_le_mul_of_nonneg_right (hR t ht x) (sq_nonneg _))
  rw [integral_const_mul] at hh
  dsimp only
  rw [hrf.2.derivWithin (uniqueDiffOn_Icc hlt t ht)]
  linarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
