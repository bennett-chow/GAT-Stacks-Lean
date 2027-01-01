/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteEnergyEstimate

/-!
# Physical source projection for finite scalar evolution

A scalar source determines the finite dual load by actual volume integrals.
Residual orthogonality gives the coefficient-one forcing bound independently of
the trial dimension or a lower mass-inverse constant.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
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

/-- The finite dual load integrates the original source against the actual scalar trials. -/
def scalarFiniteSourceLoad (g : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ) (source : M → ℝ) : W →L[ℝ] ℝ :=
  ∑ i, (∫ x, source x * φ i x ∂riemannianVolumeMeasure I M g) •
    innerSL ℝ (stdOrthonormalBasis ℝ W i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma raw_continuous (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, Continuous (φ i)) (w : W) : Continuous (scalarCompactTrialFunction φ w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i)

omit [SigmaCompactSpace M] in
private lemma raw_compact (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    HasCompactSupport (scalarCompactTrialFunction φ w) := by
  obtain ⟨K, hK, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  exact hK.of_isClosed_subset isClosed_closure (hsub w)

omit [I.Boundaryless] in
private lemma product_integrable (g : SmoothRiemannianMetric I M)
    {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) (hvc : HasCompactSupport v) :
    Integrable (fun x => u x * v x) (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (hu.mul hv).integrable_of_hasCompactSupport hvc.mul_left

omit [I.Boundaryless] in
/-- The literal finite source load has the physical integral pairing with every trial. -/
theorem scalarFiniteSourceLoad_pair (g : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ) (hφ : ∀ i, Continuous (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (source : M → ℝ) (hs : Continuous source) (w : W) :
    Integrable (fun x => source x * scalarCompactTrialFunction φ w x)
      (riemannianVolumeMeasure I M g) ∧
    scalarFiniteSourceLoad g φ source w = ∫ x, source x * scalarCompactTrialFunction φ w x
      ∂riemannianVolumeMeasure I M g := by
  refine ⟨product_integrable g hs (raw_continuous φ hφ w) (raw_compact φ hφc w), ?_⟩
  have he : (fun x => source x * scalarCompactTrialFunction φ w x) =
      fun x => ∑ i, ⟪stdOrthonormalBasis ℝ W i, w⟫_ℝ * (source x * φ i x) := by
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
    exact (product_integrable g hs (hφ i) (hφc i)).const_mul _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma source_slice {K : Set ℝ} {source : ℝ → M → ℝ}
    (hs : ContinuousOn (fun p : ℝ × M => source p.1 p.2) (K ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ K) : Continuous (source t) := by
  have hp : Continuous (fun x : M => (t, x)) := continuous_const.prodMk continuous_id
  exact continuousOn_univ.mp (hs.comp hp.continuousOn (fun _ _ => ⟨ht, mem_univ _⟩))

omit [I.Boundaryless] in
/-- The actual moving-volume source integrals produce a continuous finite dual load. -/
theorem scalarFiniteSourceLoad_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {K : Set ℝ} (hKD : K ⊆ D.regular)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ) (hφ : ∀ i, Continuous (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (source : ℝ → M → ℝ)
    (hs : ContinuousOn (fun p : ℝ × M => source p.1 p.2) (K ×ˢ (univ : Set M))) :
    Continuous (fun t : K => scalarFiniteSourceLoad (g t.val) φ (source t.val)) := by
  apply continuous_finsetSum
  intro i _
  have hgram := fun α j k => (hg.chartGramMatrix_continuousOn_carrier α j k).mono
    (prod_mono (hKD.trans D.regular_subset) Subset.rfl)
  have hc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
    (fun t x => source t x * φ i x) (hs.mul ((hφ i).comp continuous_snd).continuousOn)
    (hφc i) (fun t _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  exact (continuousOn_iff_continuous_domRestrict.mp hc).smul continuous_const


/-- Actual mass projection is orthogonal to every trial and has a coefficient-one
Pythagorean bound by the physical source mass. -/
theorem scalarFiniteSourceProjection (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {lo hi : ℝ} (hlt : lo < hi) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (source : ℝ → M → ℝ) (t : Icc lo hi)
    (hs : Continuous (source t.val)) (hsc : HasCompactSupport (source t.val)) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let raw := scalarCompactTrialFunction φ
    let load := fun τ : Icc lo hi => scalarFiniteSourceLoad (g τ.val) φ (source τ.val)
    let B := scalarFiniteForcing g₀ hb J hJ load
    let Q := scalarFiniteForcingEnergy g₀ hlt hb J hJ load
    Integrable (fun x => (source t.val x)^2) (riemannianVolumeMeasure I M (g t.val)) ∧
    (∀ w : W,
      Integrable (fun x => source t.val x * raw w x)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      load t w = ∫ x, source t.val x * raw w x
        ∂riemannianVolumeMeasure I M (g t.val) ∧
      Integrable (fun x => (source t.val x - raw (B t) x) * raw w x)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      (∫ x, (source t.val x - raw (B t) x) * raw w x
        ∂riemannianVolumeMeasure I M (g t.val)) = 0) ∧
    Integrable (fun x => (source t.val x - raw (B t) x)^2)
      (riemannianVolumeMeasure I M (g t.val)) ∧
    (∫ x, (source t.val x)^2 ∂riemannianVolumeMeasure I M (g t.val)) =
      (∫ x, (source t.val x - raw (B t) x)^2
        ∂riemannianVolumeMeasure I M (g t.val)) + Q t.val ∧
    0 ≤ Q t.val ∧ Q t.val ≤ ∫ x, (source t.val x)^2
      ∂riemannianVolumeMeasure I M (g t.val) := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let load := fun τ : Icc lo hi => scalarFiniteSourceLoad (g τ.val) φ (source τ.val)
  let B := scalarFiniteForcing g₀ hb J hJ load
  let Q := scalarFiniteForcingEnergy g₀ hlt hb J hJ load
  have hp := raw_continuous φ (fun i => (hφ i).continuous) (B t)
  have hpc := raw_compact φ hφc (B t)
  have hiF : Integrable (fun x => (source t.val x)^2)
      (riemannianVolumeMeasure I M (g t.val)) := by
    simpa only [pow_two] using product_integrable (g t.val) hs hs hsc
  have hil (w : W) :
      Integrable (fun x => source t.val x * raw w x)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      load t w = ∫ x, source t.val x * raw w x
        ∂riemannianVolumeMeasure I M (g t.val) :=
    scalarFiniteSourceLoad_pair (g t.val) φ
      (fun i => (hφ i).continuous) hφc (source t.val) hs w
  have hip (w : W) := scalarCompactTrialMap_physical g₀ g hb φ hφ hφc t (B t) w
  have hproj (w : W) :
      (∫ x, raw (B t) x * raw w x ∂riemannianVolumeMeasure I M (g t.val)) =
      ∫ x, source t.val x * raw w x ∂riemannianVolumeMeasure I M (g t.val) := by
    rw [← (hip w).2.2.1, scalarFiniteForcing_pair]
    exact (hil w).2
  have hiP : Integrable (fun x => (raw (B t) x)^2)
      (riemannianVolumeMeasure I M (g t.val)) := by
    simpa only [pow_two] using (hip (B t)).1
  have hiR : Integrable (fun x => (source t.val x - raw (B t) x)^2)
      (riemannianVolumeMeasure I M (g t.val)) := by
    simpa only [pow_two, Pi.sub_apply, raw] using
      product_integrable (g t.val) (hs.sub hp) (hs.sub hp) (hsc.sub hpc)
  have hP : (∫ x, (raw (B t) x)^2 ∂riemannianVolumeMeasure I M (g t.val)) = Q t.val := by
    dsimp only [Q, scalarFiniteForcingEnergy]
    rw [projIcc_of_mem _ t.property]
    simpa only [pow_two] using (hip (B t)).2.2.1.symm
  have hFp : (∫ x, source t.val x * raw (B t) x
      ∂riemannianVolumeMeasure I M (g t.val)) = Q t.val := by
    rw [← hproj (B t)]
    simpa only [pow_two] using hP
  have hpyth : (∫ x, (source t.val x)^2 ∂riemannianVolumeMeasure I M (g t.val)) =
      (∫ x, (source t.val x - raw (B t) x)^2
        ∂riemannianVolumeMeasure I M (g t.val)) + Q t.val := by
    have he : (fun x => (source t.val x - raw (B t) x)^2) =
        fun x => (source t.val x)^2 - 2 * (source t.val x * raw (B t) x) +
          (raw (B t) x)^2 := by funext x; ring
    have hid : Integrable (fun x => (source t.val x)^2 -
        2 * (source t.val x * raw (B t) x)) (riemannianVolumeMeasure I M (g t.val)) :=
      hiF.sub ((hil (B t)).1.const_mul 2)
    rw [he, integral_add hid hiP,
      integral_sub hiF ((hil (B t)).1.const_mul 2), integral_const_mul, hP, hFp]
    ring
  refine ⟨hiF, ?_, hiR, hpyth, scalarFiniteForcingEnergy_nonneg g₀ hlt hb J hJ load _, ?_⟩
  · intro w
    have he : (fun x => (source t.val x - raw (B t) x) * raw w x) =
        fun x => source t.val x * raw w x - raw (B t) x * raw w x := by
      funext x
      ring
    refine ⟨(hil w).1, (hil w).2, ?_, ?_⟩
    · rw [he]
      exact (hil w).1.sub (hip w).1
    · rw [he, integral_sub (hil w).1 (hip w).1, hproj, sub_self]
  · have hn : 0 ≤ ∫ x, (source t.val x - raw (B t) x)^2
        ∂riemannianVolumeMeasure I M (g t.val) := integral_nonneg fun _ => sq_nonneg _
    linarith

/-- Actual compact scalar forcing gives the physical source-projection law and finite
energy estimates whose right sides do not contain a trial-dependent inverse constant. -/
theorem scalarFiniteSourceEnergyEstimate
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))
    (source : ℝ → M → ℝ)
    (hsource : ContinuousOn (fun p : ℝ × M => source p.1 p.2)
      (Icc lo hi ×ˢ (univ : Set M)))
    (S : Set M) (hS : IsCompact S)
    (hsupport : ∀ t ∈ Icc lo hi, ∀ x ∉ S, source t x = 0)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let load : Icc lo hi → W →L[ℝ] ℝ := fun t =>
    ∑ i : Fin (Module.finrank ℝ W),
      (∫ x, source t.val x * φ i x ∂riemannianVolumeMeasure I M (g t.val)) •
        innerSL ℝ (stdOrthonormalBasis ℝ W i)
  let B := scalarFiniteForcing g₀ hb J hJ load
  let Q := scalarFiniteForcingEnergy g₀ hlt hb J hJ load
  let Hsrc := fun r => ∫ x, (source r x)^2 ∂riemannianVolumeMeasure I M (g r)
  Continuous load ∧ ContinuousOn Hsrc (Icc lo hi) ∧
  (∀ t : Icc lo hi,
    Integrable (fun x => (source t.val x)^2) (riemannianVolumeMeasure I M (g t.val)) ∧
    (∀ w : W,
      Integrable (fun x => source t.val x * raw w x)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      load t w = ∫ x, source t.val x * raw w x
        ∂riemannianVolumeMeasure I M (g t.val) ∧
      Integrable (fun x => (source t.val x - raw (B t) x) * raw w x)
        (riemannianVolumeMeasure I M (g t.val)) ∧
      (∫ x, (source t.val x - raw (B t) x) * raw w x
        ∂riemannianVolumeMeasure I M (g t.val)) = 0) ∧
    Integrable (fun x => (source t.val x - raw (B t) x)^2)
      (riemannianVolumeMeasure I M (g t.val)) ∧
    Hsrc t.val = (∫ x, (source t.val x - raw (B t) x)^2
      ∂riemannianVolumeMeasure I M (g t.val)) + Q t.val ∧
    0 ≤ Q t.val ∧ Q t.val ≤ Hsrc t.val) ∧
  ∀ (s : Icc lo hi) (u₀ : W),
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ load s u₀
    let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
    let Ens := fun r => ∫ x, (g r).inner x
      (gradFun (g r) (raw (U r)) x) (gradFun (g r) (raw (U r)) x)
      ∂riemannianVolumeMeasure I M (g r)
    let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
      ∂riemannianVolumeMeasure I M (g r)
    let Lsrc := fun r => ∫ x, source r x * raw (U r) x
      ∂riemannianVolumeMeasure I M (g r)
    (∀ a b : Icc lo hi,
      IntervalIntegrable Lsrc volume a.val b.val ∧
      Mss b.val + 2 * (∫ r in a.val..b.val, Ens r) =
        Mss a.val + 2 * (∫ r in a.val..b.val, Lsrc r) -
          ∫ r in a.val..b.val, Rss r) ∧
    ∀ (κ : ℝ), 0 ≤ κ →
      (∀ r ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g r) x) →
      ∀ a b : Icc lo hi, a.val ≤ b.val →
        let rate := κ + 1
        IntervalIntegrable (fun r => Real.exp (-rate * r) * Hsrc r) volume a.val b.val ∧
        Real.exp (-rate * b.val) * Mss b.val +
            2 * (∫ r in a.val..b.val, Real.exp (-rate * r) * Ens r) ≤
          Real.exp (-rate * a.val) * Mss a.val +
            ∫ r in a.val..b.val, Real.exp (-rate * r) * Hsrc r ∧
        Mss b.val ≤ Real.exp (rate * (b.val - a.val)) * Mss a.val +
          ∫ r in a.val..b.val, Real.exp (rate * (b.val - r)) * Hsrc r := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let load := fun t : Icc lo hi => scalarFiniteSourceLoad (g t.val) φ (source t.val)
  let Q := scalarFiniteForcingEnergy g₀ hlt hb J hJ load
  let Hsrc := fun r => ∫ x, (source r x)^2 ∂riemannianVolumeMeasure I M (g r)
  have hload := scalarFiniteSourceLoad_continuous hg hKD φ
    (fun i => (hφ i).continuous) hφc source hsource
  have hgram := fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
    (prod_mono (hKD.trans D.regular_subset) Subset.rfl)
  have hH : ContinuousOn Hsrc (Icc lo hi) :=
    continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
      (fun t x => (source t x)^2) (hsource.pow 2) hS (by
        intro t ht x hx
        rw [hsupport t ht x hx, zero_pow (by omega : (2 : ℕ) ≠ 0)])
  have hproj (t : Icc lo hi) := scalarFiniteSourceProjection g₀ hlt hb φ hφ hφc hJ
    source t (source_slice hsource t.property)
    (HasCompactSupport.intro hS (hsupport t.val t.property))
  refine ⟨hload, hH, hproj, ?_⟩
  intro s u₀
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ load s u₀
  let Mss := fun r => ∫ x, (raw (U r) x)^2 ∂riemannianVolumeMeasure I M (g r)
  let Ens := fun r => ∫ x, (g r).inner x (gradFun (g r) (raw (U r)) x)
    (gradFun (g r) (raw (U r)) x) ∂riemannianVolumeMeasure I M (g r)
  let Rss := fun r => ∫ x, metricScalarAt (g r) x * (raw (U r) x)^2
    ∂riemannianVolumeMeasure I M (g r)
  let Lsrc := fun r => ∫ x, source r x * raw (U r) x
    ∂riemannianVolumeMeasure I M (g r)
  let Ld := fun r => load (projIcc lo hi hlt.le r) (U r)
  have hc := (scalarFiniteEnergyEstimate g₀ hg hlt hKD hb φ hφ hφc hJ
    load hload hpde).2.2 s u₀
  have hL : EqOn Lsrc Ld (Icc lo hi) := by
    intro t ht
    dsimp only [Ld]
    rw [projIcc_of_mem _ ht]
    exact ((hproj ⟨t, ht⟩).2.1 (U t)).2.1.symm
  have hLc : ContinuousOn Lsrc (Icc lo hi) := hc.2.2.2.1.congr hL
  refine ⟨?_, ?_⟩
  · intro a b
    have hi := intervalIntegral.integral_congr (μ := volume) (fun t ht =>
      hL (uIcc_subset_Icc a.property b.property ht))
    have hh := (hc.2.2.2.2.1 a b).2.2.2
    change Mss b.val + 2 * (∫ r in a.val..b.val, Ens r) =
      Mss a.val + 2 * (∫ r in a.val..b.val, Ld r) - ∫ r in a.val..b.val, Rss r at hh
    rw [← hi] at hh
    exact ⟨(hLc.mono (uIcc_subset_Icc a.property b.property)).intervalIntegrable, hh⟩
  · intro κ hκ hR a b hab
    have hw := hc.2.2.2.2.2.1 κ hκ hR a b hab
    have hQ : Continuous Q := scalarFiniteForcingEnergy_continuous g₀ hlt hb J hJ load
      hg hKD hload
    have hwb : Continuous (fun r : ℝ => Real.exp (-(κ + 1) * r)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hws : Continuous (fun r : ℝ => Real.exp ((κ + 1) * (b.val - r))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hiH := ((hwb.continuousOn.mul hH).mono
      (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
    have hisQ := ((hws.mul hQ).continuousOn (s := uIcc a.val b.val)).intervalIntegrable
      (μ := volume)
    have hisH := ((hws.continuousOn.mul hH).mono
      (uIcc_subset_Icc a.property b.property)).intervalIntegrable (μ := volume)
    have hmono := intervalIntegral.integral_mono_on hab hw.2.1 hiH (by
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (hproj ⟨r, ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩⟩).2.2.2.2.2
        (Real.exp_pos _).le)
    have hmonos := intervalIntegral.integral_mono_on hab hisQ hisH (by
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (hproj ⟨r, ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩⟩).2.2.2.2.2
        (Real.exp_pos _).le)
    refine ⟨hiH, ?_, ?_⟩
    · exact hw.2.2.1.trans (add_le_add (le_refl _) hmono)
    · exact hw.2.2.2.trans (add_le_add (le_refl _) hmonos)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
