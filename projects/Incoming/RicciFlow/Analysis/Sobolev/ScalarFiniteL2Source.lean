/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteSourceProjection
import DifferentialGeometry.Analysis.Integration.L2.CompactSupport

/-!
# Physical L² sources for finite scalar evolution

Native change of measure realizes each base scalar L² class for the moving
Riemannian volume. Actual integral pairings give the finite source load and mass
projection, while compact scalar density controls joint time/source evaluation.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)

include hb in
omit [I.Boundaryless] in
private lemma volume_bound (t : K) : riemannianVolumeMeasure I M (g t.val) ≤
    ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • riemannianVolumeMeasure I M g₀ :=
  volumeMeasure_le g₀ (g t.val) (lt_of_lt_of_le zero_lt_one (hb t.val t.property).1)
    (fun x v => ((hb t.val t.property).2 x (mem_univ x) v).2)

private def measureChange (t : K) : Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M (g t.val)) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound g₀ g hb t)

include hb in
omit [I.Boundaryless] in
private lemma moving_memLp (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    MemLp (f : M → ℝ) 2 (riemannianVolumeMeasure I M (g t.val)) :=
  (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top (volume_bound g₀ g hb t)

omit [I.Boundaryless] in
private lemma measureChange_ae (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    (measureChange g₀ g hb t f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M (g t.val)] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound g₀ g hb t) f

/-- Actual moving-volume scalar mass on the fixed physical scalar L² carrier. -/
def scalarL2MetricFamilyMass (t : K) : Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] ℝ :=
  (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure I M (g t.val)) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M (g t.val)) →L[ℝ] ℝ).bilinearComp
      (measureChange g₀ g hb t) (measureChange g₀ g hb t)

omit [I.Boundaryless] in
/-- The native mass form is the integrable physical product of the original representatives. -/
theorem scalarL2MetricFamilyMass_pair (t : K)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    Integrable (fun x => f x * h x) (riemannianVolumeMeasure I M (g t.val)) ∧
    scalarL2MetricFamilyMass g₀ g hb t f h =
      ∫ x, f x * h x ∂riemannianVolumeMeasure I M (g t.val) := by
  refine ⟨(moving_memLp g₀ g hb t f).integrable_mul (moving_memLp g₀ g hb t h), ?_⟩
  change ⟪measureChange g₀ g hb t f, measureChange g₀ g hb t h⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [measureChange_ae g₀ g hb t f, measureChange_ae g₀ g hb t h] with x hf hh
  simp only [Real.inner_apply, hf, hh]

omit [I.Boundaryless] in
private lemma base_square (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M g₀) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

include hb in
omit [I.Boundaryless] in
private lemma square_bound (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * ‖f‖^2 := by
  have hh := integral_mono_measure (volume_bound g₀ g hb t)
    (ae_of_all _ (fun x => sq_nonneg (f x)))
    ((Lp.memLp f).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, base_square] using hh

private lemma bilin_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ a b, |B a b| ≤ L * ‖a‖ * ‖b‖) (a b c d : V) :
    |B a b - B c d| ≤ L * ‖a - c‖ * ‖b‖ + L * ‖c‖ * ‖b - d‖ := by
  have he : B a b - B c d = B (a - c) b + B c (b - d) := by simp
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

private lemma continuous_bilin_of_dense {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    {L : ℝ} (hb : ∀ t a b, |B t a b| ≤ L * ‖a‖ * ‖b‖)
    {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Continuous (fun t => B t a b)) :
    Continuous (fun p : P × (V × V) => B p.1 p.2.1 p.2.2) := by
  have hfixed (a b : V) : Continuous (fun t => B t a b) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp ((hs.prod hs) (a, b))
    have ha := (continuous_fst.tendsto (a, b)).comp hlim
    have hd := (continuous_snd.tendsto (a, b)).comp hlim
    have herror : Tendsto (fun n => L * ‖(x n).1 - a‖ * ‖(x n).2‖ +
        L * ‖a‖ * ‖(x n).2 - b‖) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds (x := L)).mul
        (ha.sub (tendsto_const_nhds (x := a))).norm).mul hd.norm).add
        ((tendsto_const_nhds (x := L * ‖a‖)).mul
          (hd.sub (tendsto_const_nhds (x := b))).norm))
    have hu : TendstoUniformly (fun n t => B t (x n).1 (x n).2) (fun t => B t a b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm]
      exact (bilin_difference_bound (B t) (hb t) _ _ _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => hc _ (hx n).1 _ (hx n).2).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herror : Tendsto (fun q : P × (V × V) =>
      L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc' : Continuous (fun q : P × (V × V) =>
        L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖) := by fun_prop
    simpa using hc'.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × (V × V) => B q.1 q.2.1 q.2.2 - B q.1 p.2.1 p.2.2)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun q => norm_nonneg _)
      (fun q => by simpa only [Real.norm_eq_abs] using
        bilin_difference_bound (B q.1) (hb q.1) q.2.1 q.2.2 p.2.1 p.2.2) herror
  have ht := ((hfixed p.2.1 p.2.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht


private def volumeNormConstant : ℝ :=
  (Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ)

omit [I.Boundaryless] in
private lemma change_bound (t : K) : ‖measureChange g₀ g hb t‖ ≤
    volumeNormConstant (E := E) (C := C) := by
  have hh := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
    ENNReal.ofReal_ne_top (volume_bound g₀ g hb t)
  simpa [measureChange, volumeNormConstant] using hh

omit [I.Boundaryless] in
private lemma mass_bound (t : K) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    |scalarL2MetricFamilyMass g₀ g hb t f h| ≤
      (volumeNormConstant (E := E) (C := C))^2 * ‖f‖ * ‖h‖ := by
  let A := volumeNormConstant (E := E) (C := C)
  have hf : ‖measureChange g₀ g hb t f‖ ≤ A * ‖f‖ :=
    (measureChange g₀ g hb t).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (change_bound g₀ g hb t) (norm_nonneg _))
  have hh : ‖measureChange g₀ g hb t h‖ ≤ A * ‖h‖ :=
    (measureChange g₀ g hb t).le_opNorm h |>.trans
      (mul_le_mul_of_nonneg_right (change_bound g₀ g hb t) (norm_nonneg _))
  change |⟪measureChange g₀ g hb t f, measureChange g₀ g hb t h⟫_ℝ| ≤ _
  calc
    _ ≤ ‖measureChange g₀ g hb t f‖ * ‖measureChange g₀ g hb t h‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (A * ‖f‖) * (A * ‖h‖) :=
      mul_le_mul hf hh (norm_nonneg _) ((norm_nonneg _).trans hf)
    _ = A^2 * ‖f‖ * ‖h‖ := by ring

omit [I.Boundaryless] in
private lemma mass_toLp (t : K) {f h : M → ℝ}
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g₀))
    (hh : MemLp h 2 (riemannianVolumeMeasure I M g₀)) :
    scalarL2MetricFamilyMass g₀ g hb t (hf.toLp f) (hh.toLp h) =
      ∫ x, f x * h x ∂riemannianVolumeMeasure I M (g t.val) := by
  rw [(scalarL2MetricFamilyMass_pair g₀ g hb t _ _).2]
  have hac := Measure.absolutelyContinuous_of_le_smul (volume_bound g₀ g hb t)
  apply integral_congr_ae
  filter_upwards [hac.ae_eq (MemLp.coeFn_toLp hf), hac.ae_eq (MemLp.coeFn_toLp hh)] with x hfx hhx
  rw [hfx, hhx]

omit [I.Boundaryless] in
/-- Joint evaluation continuity follows from compact scalar density and uniform measure bounds. -/
theorem scalarL2MetricFamilyMass_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular) :
    Continuous (fun p : K × (Lp ℝ 2 (riemannianVolumeMeasure I M g₀) ×
      Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) =>
        scalarL2MetricFamilyMass g₀ g hb p.1 p.2.1 p.2.2) := by
  let core := fun f : compactlySupportedSmoothFunctions I M =>
    (compactlySupportedSmoothFunctions_memLp g₀ f.2 (p := 2)).toLp (f.1 : M → ℝ)
  have hd : Dense (range core) := compactlySupportedSmoothFunctions_dense_image_in_Lp
    (p := 2) g₀ (by norm_num)
  apply continuous_bilin_of_dense (scalarL2MetricFamilyMass g₀ g hb)
    (mass_bound g₀ g hb) hd
  rintro f ⟨φ, rfl⟩ h ⟨ψ, rfl⟩
  have hgram := fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
    (prod_mono (hKD.trans D.regular_subset) Subset.rfl)
  have hc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
    (fun _ x => φ.1 x * ψ.1 x)
    ((φ.1.contMDiff.continuous.mul ψ.1.contMDiff.continuous).comp continuous_snd).continuousOn
    φ.2 (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  apply (continuousOn_iff_continuous_domRestrict.mp hc).congr
  intro t
  exact (mass_toLp g₀ g hb t
    (compactlySupportedSmoothFunctions_memLp g₀ φ.2 (p := 2))
    (compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2))).symm

private def trialLp (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (i : Fin (Module.finrank ℝ W)) : Lp ℝ 2 (riemannianVolumeMeasure I M g₀) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
  exact ((hφ i).continuous.memLp_of_hasCompactSupport (p := 2) (hφc i)).toLp (φ i)

omit [I.Boundaryless] [FiniteDimensional ℝ W] in
private lemma trialLp_ae (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (i : Fin (Module.finrank ℝ W)) :
    (trialLp g₀ φ hφ hφc i : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g₀] φ i := by
  unfold trialLp
  exact MemLp.coeFn_toLp _

/-- The actual finite source load extends to the fixed physical scalar L² space. -/
def scalarFiniteL2SourceLoad (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) (t : K) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] (W →L[ℝ] ℝ) :=
  ∑ i, ((scalarL2MetricFamilyMass g₀ g hb t).flip (trialLp g₀ φ hφ hφc i)).smulRight
    (innerSL ℝ (stdOrthonormalBasis ℝ W i))

omit [I.Boundaryless] [FiniteDimensional ℝ W] in
private lemma mass_trial (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) (i : Fin (Module.finrank ℝ W)) :
    scalarL2MetricFamilyMass g₀ g hb t f (trialLp g₀ φ hφ hφc i) =
      ∫ x, f x * φ i x ∂riemannianVolumeMeasure I M (g t.val) := by
  rw [(scalarL2MetricFamilyMass_pair g₀ g hb t _ _).2]
  have hac := Measure.absolutelyContinuous_of_le_smul (volume_bound g₀ g hb t)
  apply integral_congr_ae
  filter_upwards [hac.ae_eq (trialLp_ae g₀ φ hφ hφc i)] with x hx
  rw [hx]

omit [I.Boundaryless] in
/-- The extended load is still the literal integral load of the native representative. -/
theorem scalarFiniteL2SourceLoad_eq (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f =
      scalarFiniteSourceLoad (g t.val) φ (f : M → ℝ) := by
  simp only [scalarFiniteL2SourceLoad, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, mass_trial, scalarFiniteSourceLoad]

omit [I.Boundaryless] in
/-- Actual L² source loads vary jointly with time and the native source class. -/
theorem scalarFiniteL2SourceLoad_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) :
    Continuous (fun p : K × Lp ℝ 2 (riemannianVolumeMeasure I M g₀) =>
      scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc p.1 p.2) := by
  simp only [scalarFiniteL2SourceLoad, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply]
  apply continuous_finsetSum
  intro i _
  have hc := (scalarL2MetricFamilyMass_continuous g₀ g hb hg hKD).comp
    (continuous_fst.prodMk (continuous_snd.prodMk
      (continuous_const (y := trialLp g₀ φ hφ hφc i))))
  exact hc.smul continuous_const

omit [I.Boundaryless] in
private lemma raw_memLp (q : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    MemLp (scalarCompactTrialFunction φ w) 2 (riemannianVolumeMeasure I M q) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hc : Continuous (scalarCompactTrialFunction φ w) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i).continuous
  obtain ⟨S, hS, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  exact hc.memLp_of_hasCompactSupport (hS.of_isClosed_subset isClosed_closure (hsub w))

omit [I.Boundaryless] in
/-- The extended dual load pairs with every trial by the actual integrable physical product. -/
theorem scalarFiniteL2SourceLoad_pair (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) (w : W) :
    Integrable (fun x => f x * scalarCompactTrialFunction φ w x)
      (riemannianVolumeMeasure I M (g t.val)) ∧
    scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f w =
      ∫ x, f x * scalarCompactTrialFunction φ w x
        ∂riemannianVolumeMeasure I M (g t.val) := by
  refine ⟨(moving_memLp g₀ g hb t f).integrable_mul (raw_memLp (g t.val) φ hφ hφc w), ?_⟩
  rw [scalarFiniteL2SourceLoad_eq]
  have he : (fun x => f x * scalarCompactTrialFunction φ w x) =
      fun x => ∑ i, ⟪stdOrthonormalBasis ℝ W i, w⟫_ℝ * (f x * φ i x) := by
    funext x
    simp only [scalarCompactTrialFunction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, integral_finsetSum]
  · simp only [scalarFiniteSourceLoad, sum_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, integral_const_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i _
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t.val)
    exact ((moving_memLp g₀ g hb t f).integrable_mul
      ((hφ i).continuous.memLp_of_hasCompactSupport (p := 2) (hφc i))).const_mul _

/-- Genuine finite mass inversion produces the source coefficient as a native L² linear map. -/
def scalarFiniteL2SourceCoefficient (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc)) (t : K) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] W :=
  (scalarFiniteMassEquiv g₀ g hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ t).symm
    |>.toContinuousLinearMap.comp
    ((InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t))

/-- The coefficient is exactly the existing canonical finite forcing of the actual load. -/
theorem scalarFiniteL2SourceCoefficient_forcing {lo hi : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc)) (t : Icc lo hi)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f =
      scalarFiniteForcing g₀ hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
        (fun τ => scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc τ f) t := rfl

/-- The canonical source coefficient varies jointly in time and the actual L² source. -/
theorem scalarFiniteL2SourceCoefficient_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc)) :
    Continuous (fun p : K × Lp ℝ 2 (riemannianVolumeMeasure I M g₀) =>
      scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ p.1 p.2) := by
  have hi := (scalarFiniteEvolution_continuous g₀ hg hKD hb
    (scalarCompactTrialMap g₀ φ hφ hφc) hJ).2.1
  exact (hi.comp continuous_fst).clm_apply
    ((InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.continuous.comp
      (scalarFiniteL2SourceLoad_continuous g₀ g hb hg hKD φ hφ hφc))

omit [I.Boundaryless] in
private lemma load_bound_exists (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)),
      ‖scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f‖ ≤ L * ‖f‖ := by
  let A := volumeNormConstant (E := E) (C := C)
  let L := ∑ i, A^2 * ‖trialLp g₀ φ hφ hφc i‖ * ‖innerSL ℝ (stdOrthonormalBasis ℝ W i)‖
  refine ⟨L, Finset.sum_nonneg (fun _ _ => mul_nonneg
    (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)), ?_⟩
  intro t f
  simp only [scalarFiniteL2SourceLoad, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply]
  calc
    _ ≤ ∑ i, ‖scalarL2MetricFamilyMass g₀ g hb t f (trialLp g₀ φ hφ hφc i) •
        innerSL ℝ (stdOrthonormalBasis ℝ W i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (A^2 * ‖f‖ * ‖trialLp g₀ φ hφ hφc i‖) *
        ‖innerSL ℝ (stdOrthonormalBasis ℝ W i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mass_bound g₀ g hb t f _) (norm_nonneg _)
    _ = L * ‖f‖ := by
      dsimp only [L]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

private lemma source_bounds {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hK : IsCompact K) (hKD : K ⊆ D.regular)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc)) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ t (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)),
      ‖scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f‖ ≤ N * ‖f‖ ∧
      ‖scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f‖ ≤ N * ‖f‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, hL, hl⟩ := load_bound_exists g₀ g hb φ hφ hφc
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  have hi := (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.1
  obtain ⟨R, hR, hr⟩ := (isCompact_range hi).isBounded.exists_pos_norm_le
  let N := max 1 (max L (R * L))
  refine ⟨N, le_max_left _ _, ?_⟩
  intro t f
  have hLN : L ≤ N := (le_max_left L (R * L)).trans (le_max_right _ _)
  have hRN : R * L ≤ N := (le_max_right L (R * L)).trans (le_max_right _ _)
  refine ⟨(hl t f).trans (mul_le_mul_of_nonneg_right hLN (norm_nonneg _)), ?_⟩
  change ‖(scalarFiniteMassEquiv g₀ g hb J hJ t).symm
    ((InnerProductSpace.toDual ℝ W).symm (scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f))‖ ≤ _
  calc
    _ ≤ ‖(scalarFiniteMassEquiv g₀ g hb J hJ t).symm.toContinuousLinearMap‖ *
        ‖(InnerProductSpace.toDual ℝ W).symm (scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ R * ‖scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f‖ := by
      rw [(InnerProductSpace.toDual ℝ W).symm.norm_map]
      exact mul_le_mul_of_nonneg_right (hr _ (mem_range_self t)) (norm_nonneg _)
    _ ≤ R * (L * ‖f‖) := mul_le_mul_of_nonneg_left (hl t f) hR.le
    _ ≤ N * ‖f‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRN (norm_nonneg _)

/-- Actual L² mass projection is orthogonal, Pythagorean, contractive, and best among the trials. -/
theorem scalarFiniteL2SourceProjection {lo hi : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc)) (t : Icc lo hi)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    let raw := scalarCompactTrialFunction φ
    let p := raw (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f)
    (∀ w : W,
      Integrable (fun x => (f x - p x) * raw w x)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      (∫ x, (f x - p x) * raw w x ∂riemannianVolumeMeasure I M (g t.val)) = 0) ∧
    Integrable (fun x => (f x - p x)^2) (riemannianVolumeMeasure I M (g t.val)) ∧
    (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M (g t.val)) =
      (∫ x, (f x - p x)^2 ∂riemannianVolumeMeasure I M (g t.val)) +
        ∫ x, (p x)^2 ∂riemannianVolumeMeasure I M (g t.val) ∧
    (∫ x, (p x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤
      ∫ x, (f x)^2 ∂riemannianVolumeMeasure I M (g t.val) ∧
    (∀ w : W,
      Integrable (fun x => (f x - raw w x)^2) (riemannianVolumeMeasure I M (g t.val)) ∧
      (∫ x, (f x - p x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤
        ∫ x, (f x - raw w x)^2 ∂riemannianVolumeMeasure I M (g t.val)) := by
  let raw := scalarCompactTrialFunction φ
  let b := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f
  let p := raw b
  let μ := riemannianVolumeMeasure I M (g t.val)
  have hf := moving_memLp g₀ g hb t f
  have hp : MemLp p 2 μ := raw_memLp (g t.val) φ hφ hφc b
  have hiF := hf.integrable_sq
  have hiP := hp.integrable_sq
  have hiR : Integrable (fun x => (f x - p x)^2) μ := by
    simpa only [Pi.sub_apply] using (hf.sub hp).integrable_sq
  have hproj (w : W) : (∫ x, p x * raw w x ∂μ) = ∫ x, f x * raw w x ∂μ := by
    have hh := (scalarCompactTrialMap_physical g₀ g hb φ hφ hφc t b w).2.2.1
    rw [← hh]
    dsimp only [b]
    rw [scalarFiniteL2SourceCoefficient_forcing, scalarFiniteForcing_pair]
    exact (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc t f w).2
  have horth (w : W) : Integrable (fun x => (f x - p x) * raw w x) μ ∧
      (∫ x, (f x - p x) * raw w x ∂μ) = 0 := by
    have hw : MemLp (raw w) 2 μ := raw_memLp (g t.val) φ hφ hφc w
    have he : (fun x => (f x - p x) * raw w x) =
        fun x => f x * raw w x - p x * raw w x := by funext x; ring
    refine ⟨?_, ?_⟩
    · exact (hf.sub hp).integrable_mul hw
    · have hfw : Integrable (fun x => f x * raw w x) μ := hf.integrable_mul hw
      have hpw : Integrable (fun x => p x * raw w x) μ := hp.integrable_mul hw
      rw [he, integral_sub hfw hpw, hproj, sub_self]
  have hFp : (∫ x, f x * p x ∂μ) = ∫ x, (p x)^2 ∂μ := by
    simpa only [pow_two] using (hproj b).symm
  have hpyth : (∫ x, (f x)^2 ∂μ) =
      (∫ x, (f x - p x)^2 ∂μ) + ∫ x, (p x)^2 ∂μ := by
    have he : (fun x => (f x - p x)^2) =
        fun x => (f x)^2 - 2 * (f x * p x) + (p x)^2 := by funext x; ring
    have hifp : Integrable (fun x => f x * p x) μ := hf.integrable_mul hp
    have hid : Integrable (fun x => (f x)^2 - 2 * (f x * p x)) μ :=
      hiF.sub (hifp.const_mul 2)
    rw [he, integral_add hid hiP, integral_sub hiF (hifp.const_mul 2),
      integral_const_mul, hFp]
    ring
  refine ⟨horth, hiR, hpyth, ?_, ?_⟩
  · have hn : 0 ≤ ∫ x, (f x - p x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    linarith
  · intro w
    have hw : MemLp (raw w) 2 μ := raw_memLp (g t.val) φ hφ hφc w
    refine ⟨?_, ?_⟩
    · simpa only [Pi.sub_apply] using (hf.sub hw).integrable_sq
    · have hiZ : Integrable (fun x => (p x - raw w x)^2) μ := by
        simpa only [Pi.sub_apply] using (hp.sub hw).integrable_sq
      have hiCross : Integrable (fun x => (f x - p x) * (p x - raw w x)) μ := by
        exact (hf.sub hp).integrable_mul (hp.sub hw)
      have hc : (∫ x, (f x - p x) * (p x - raw w x) ∂μ) = 0 := by
        have he : (fun x => (f x - p x) * (p x - raw w x)) =
            fun x => (f x - p x) * p x - (f x - p x) * raw w x := by funext x; ring
        rw [he, integral_sub (horth b).1 (horth w).1, (horth b).2, (horth w).2, sub_self]
      have he : (fun x => (f x - raw w x)^2) =
          fun x => (f x - p x)^2 + 2 * ((f x - p x) * (p x - raw w x)) +
            (p x - raw w x)^2 := by funext x; ring
      have hiSum : Integrable (fun x => (f x - p x)^2 +
          2 * ((f x - p x) * (p x - raw w x))) μ := hiR.add (hiCross.const_mul 2)
      rw [he, integral_add hiSum hiZ, integral_add hiR (hiCross.const_mul 2),
        integral_const_mul, hc, mul_zero, add_zero]
      exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

include hb in
omit [I.Boundaryless] [FiniteDimensional ℝ W] in
private lemma source_approx
    (load : K → Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] (W →L[ℝ] ℝ))
    (B : K → Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] W) (N : ℝ)
    (hbound : ∀ t (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)),
      ‖load t f‖ ≤ N * ‖f‖ ∧ ‖B t f‖ ≤ N * ‖f‖)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    ∃ (ψ : ℕ → M → ℝ) (_hψ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (ψ n))
      (_hψc : ∀ n, HasCompactSupport (ψ n))
      (hψLp : ∀ n, MemLp (ψ n) 2 (riemannianVolumeMeasure I M g₀)),
      Tendsto (fun n => (hψLp n).toLp (ψ n)) atTop (𝓝 f) ∧
      (∀ n (t : K), Integrable (fun x => (ψ n x - f x)^2)
        (riemannianVolumeMeasure I M (g t.val))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : K,
        (∫ x, (ψ n x - f x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤ ε ∧
        ‖load t ((hψLp n).toLp (ψ n) - f)‖ ≤ ε ∧
        ‖B t ((hψLp n).toLp (ψ n) - f)‖ ≤ ε := by
  let core := fun u : compactlySupportedSmoothFunctions I M =>
    (compactlySupportedSmoothFunctions_memLp g₀ u.2 (p := 2)).toLp (u.1 : M → ℝ)
  have hd : Dense (range core) := compactlySupportedSmoothFunctions_dense_image_in_Lp
    (p := 2) g₀ (by norm_num)
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose φ heq using hz
  let ψ : ℕ → M → ℝ := fun n => (φ n).1
  let hψLp : ∀ n, MemLp (ψ n) 2 (riemannianVolumeMeasure I M g₀) :=
    fun n => compactlySupportedSmoothFunctions_memLp g₀ (φ n).2
  have hlim' : Tendsto (fun n => (hψLp n).toLp (ψ n)) atTop (𝓝 f) := by
    have he : (fun n => (hψLp n).toLp (ψ n)) = z := funext heq
    rwa [he]
  let δ := fun n => (hψLp n).toLp (ψ n) - f
  have hae (n : ℕ) (t : K) : (δ n : M → ℝ) =ᵐ[riemannianVolumeMeasure I M (g t.val)]
      (fun x => ψ n x - f x) := by
    have hac := Measure.absolutelyContinuous_of_le_smul (volume_bound g₀ g hb t)
    apply hac.ae_eq
    filter_upwards [Lp.coeFn_sub ((hψLp n).toLp (ψ n)) f,
      MemLp.coeFn_toLp (hψLp n)] with x hsub hx
    change ((hψLp n).toLp (ψ n) - f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) x = _
    rw [hsub, Pi.sub_apply, hx]
  have haesq (n : ℕ) (t : K) : (fun x => ((δ n : M → ℝ) x)^2)
      =ᵐ[riemannianVolumeMeasure I M (g t.val)] (fun x => (ψ n x - f x)^2) := by
    filter_upwards [hae n t] with x hx
    rw [hx]
  have hi (n : ℕ) (t : K) : Integrable (fun x => (ψ n x - f x)^2)
      (riemannianVolumeMeasure I M (g t.val)) :=
    (moving_memLp g₀ g hb t (δ n)).integrable_sq.congr (haesq n t)
  have he (n : ℕ) (t : K) :
      (∫ x, (ψ n x - f x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * ‖δ n‖^2 := by
    rw [← integral_congr_ae (haesq n t)]
    exact square_bound g₀ g hb t (δ n)
  have hn : Tendsto (fun n => ‖δ n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hlim'.sub (tendsto_const_nhds (x := f))).norm
  have hphys : Tendsto (fun n => Real.sqrt (C ^ Module.finrank ℝ E) * ‖δ n‖^2)
      atTop (𝓝 0) := by simpa only [zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero] using
    (tendsto_const_nhds (x := Real.sqrt (C ^ Module.finrank ℝ E))).mul (hn.pow 2)
  have hcoeff : Tendsto (fun n => N * ‖δ n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := N)).mul hn
  refine ⟨ψ, fun n => (φ n).1.contMDiff, fun n => (φ n).2, hψLp, hlim', hi, ?_⟩
  intro ε hε
  filter_upwards [hphys.eventually (gt_mem_nhds hε),
    hcoeff.eventually (gt_mem_nhds hε)] with n hn hc t
  exact ⟨(he n t).trans hn.le, ((hbound t (δ n)).1.trans hc.le),
    ((hbound t (δ n)).2.trans hc.le)⟩

/-- Actual L² sources have canonical jointly continuous finite loads and projections,
with sharp physical energy and produced uniform compact-smooth approximation. -/
theorem scalarFiniteL2Source
(g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (_hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc)) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L₀ := Lp ℝ 2 μ₀
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let V := Real.sqrt (C ^ Module.finrank ℝ E)
  let Hsrc := fun (t : Icc lo hi) (f : L₀) =>
    ∫ x, (f x)^2 ∂riemannianVolumeMeasure I M (g t.val)
  ∃ (load : Icc lo hi → L₀ →L[ℝ] (W →L[ℝ] ℝ))
    (B : Icc lo hi → L₀ →L[ℝ] W) (N : ℝ),
    1 ≤ N ∧
    Continuous (fun p : Icc lo hi × L₀ => load p.1 p.2) ∧
    Continuous (fun p : Icc lo hi × L₀ => B p.1 p.2) ∧
    Continuous (fun p : Icc lo hi × L₀ => Hsrc p.1 p.2) ∧
    (∀ (t : Icc lo hi) (f : L₀),
      ‖load t f‖ ≤ N * ‖f‖ ∧ ‖B t f‖ ≤ N * ‖f‖ ∧
      B t f = scalarFiniteForcing g₀ hb J hJ (fun τ => load τ f) t ∧
      MemLp (f : M → ℝ) 2 (riemannianVolumeMeasure I M (g t.val)) ∧
      Integrable (fun x => (f x)^2) (riemannianVolumeMeasure I M (g t.val)) ∧
      Hsrc t f ≤ V * ‖f‖^2 ∧
      (∀ w : W,
        Integrable (fun x => f x * raw w x) (riemannianVolumeMeasure I M (g t.val)) ∧
        load t f w = ∫ x, f x * raw w x ∂riemannianVolumeMeasure I M (g t.val) ∧
        Integrable (fun x => (f x - raw (B t f) x) * raw w x)
          (riemannianVolumeMeasure I M (g t.val)) ∧
        (∫ x, (f x - raw (B t f) x) * raw w x
          ∂riemannianVolumeMeasure I M (g t.val)) = 0) ∧
      Integrable (fun x => (f x - raw (B t f) x)^2)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      Hsrc t f = (∫ x, (f x - raw (B t f) x)^2
        ∂riemannianVolumeMeasure I M (g t.val)) +
        ∫ x, (raw (B t f) x)^2 ∂riemannianVolumeMeasure I M (g t.val) ∧
      (∫ x, (raw (B t f) x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤ Hsrc t f ∧
      (∀ w : W,
        Integrable (fun x => (f x - raw w x)^2)
          (riemannianVolumeMeasure I M (g t.val)) ∧
        (∫ x, (f x - raw (B t f) x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤
          ∫ x, (f x - raw w x)^2 ∂riemannianVolumeMeasure I M (g t.val))) ∧
    (∀ f : L₀, ∃ (ψ : ℕ → M → ℝ)
      (_hψ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ n))
      (_hψc : ∀ n, HasCompactSupport (ψ n))
      (hψLp : ∀ n, MemLp (ψ n) 2 μ₀),
      Tendsto (fun n => (hψLp n).toLp (ψ n)) atTop (𝓝 f) ∧
      (∀ n (t : Icc lo hi), Integrable (fun x => (ψ n x - f x)^2)
        (riemannianVolumeMeasure I M (g t.val))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : Icc lo hi,
        (∫ x, (ψ n x - f x)^2 ∂riemannianVolumeMeasure I M (g t.val)) ≤ ε ∧
        ‖load t ((hψLp n).toLp (ψ n) - f)‖ ≤ ε ∧
        ‖B t ((hψLp n).toLp (ψ n) - f)‖ ≤ ε) := by
  let load := scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc
  let B := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
  obtain ⟨N, hN, hbound⟩ := source_bounds g₀ g hb hg isCompact_Icc hKD φ hφ hφc hJ
  refine ⟨load, B, N, hN,
    scalarFiniteL2SourceLoad_continuous g₀ g hb hg hKD φ hφ hφc,
    scalarFiniteL2SourceCoefficient_continuous g₀ g hb hg hKD φ hφ hφc hJ, ?_, ?_, ?_⟩
  · have hc := (scalarL2MetricFamilyMass_continuous g₀ g hb hg hKD).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    apply hc.congr
    intro p
    simpa only [Function.comp_apply, pow_two] using
      (scalarL2MetricFamilyMass_pair g₀ g hb p.1 p.2 p.2).2
  · intro t f
    have hp := scalarFiniteL2SourceProjection g₀ g hb φ hφ hφc hJ t f
    refine ⟨(hbound t f).1, (hbound t f).2,
      scalarFiniteL2SourceCoefficient_forcing g₀ g hb φ hφ hφc hJ t f,
      moving_memLp g₀ g hb t f, (moving_memLp g₀ g hb t f).integrable_sq,
      square_bound g₀ g hb t f, ?_, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    intro w
    have hh := scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc t f w
    exact ⟨hh.1, hh.2, (hp.1 w).1, (hp.1 w).2⟩
  · exact source_approx g₀ g hb load B N hbound

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
