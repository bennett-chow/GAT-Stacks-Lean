/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarCompactTestDensity

/-!
# Every compact scalar test for one Galerkin weak limit

Support-controlled density extends the physical generator identities without
changing the produced weak trajectory or its subsequence.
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
/-- Native scalar integration uses the Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The native scalar measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma energy_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (a : TensorH1Compl g₀ 0 0) :
    let T := scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    Integrable (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (gradFun (g t) ψ x)) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyEnergy g₀ g hb t a b =
      ∫ x, (g t).inner x (scalarGlobalGradient (g t) (T a) x)
        (gradFun (g t) ψ x) ∂riemannianVolumeMeasure I M (g t) := by
  intro T b
  let bq := smoothToTensorH1Compl (g t) 0 0 ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have hp := scalarGlobalGradient_pairing (g t) (T a) bq
  have hc := scalarGlobalGradient_apply_core (g t) ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have he : (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (scalarGlobalGradient (g t) bq x)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x) (gradFun (g t) ψ x)) := by
    filter_upwards [hc] with x hx
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      congrArg (fun v : E => (g t).inner x (scalarGlobalGradient (g t) (T a) x) v) hx
  refine ⟨hp.1.congr he, ?_⟩
  change scalarMinimalEnergy (g t) (T a) (T b) = _
  rw [show T b = bq from scalarH1MetricEquiv_ofScalar g₀ (g t) (hb t t.property) ψ hψ hψc]
  change ⟪T a, bq⟫_ℝ - ⟪scalarH1ToL2 (g t) (T a), scalarH1ToL2 (g t) bq⟫_ℝ = _
  rw [hp.2, add_sub_cancel_left]
  exact integral_congr_ae he


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_sub (q : SmoothRiemannianMetric I M) (f h : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    gradFun q (fun y => f y - h y) x = gradFun q f x - gradFun q h x := by
  have he : (fun y => f y - h y) = f + (-1 : ℝ) • h := by
    ext y
    simp [sub_eq_add_neg]
  rw [he, gradFun_add q (hf.mdifferentiable (by simp)).mdifferentiableAt
    ((hh.mdifferentiable (by simp)).mdifferentiableAt.const_smul (-1)),
    gradFun_const_smul q (-1) (hh.mdifferentiable (by simp)).mdifferentiableAt]
  simp [sub_eq_add_neg]

private lemma subtract_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f d h : α → ℝ} (hf : Integrable f μ) (hdI : Integrable d μ)
    (hd : ∀ x, d x = f x - h x) :
    Integrable h μ ∧ (∫ x, d x ∂μ) = (∫ x, f x ∂μ) - ∫ x, h x ∂μ := by
  have hh : Integrable h μ := (hf.sub hdI).congr (ae_of_all _ fun x => by
    change f x - d x = h x
    rw [hd]
    ring)
  refine ⟨hh, ?_⟩
  rw [show d = fun x => f x - h x from funext hd]
  exact integral_sub hf hh

private lemma slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hR r hr

private abbrev compactAllTestConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (_hκ : 0 ≤ κ)
    (_hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let H₁ := TensorH1Compl g₀ 0 0
  let Z := Lp H₁ 2 ν
  let s : Icc lo hi := ⟨lo, le_rfl, hlt.le⟩
  let pTime := projIcc lo hi hlt.le
  let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pTime r))
  let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧
    ∃ (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
      (hc : ∀ i, HasCompactSupport (v i)),
      let a := fun i => smoothToTensorH1Compl g₀ 0 0
        (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0)
      let W := fun n => scalarH1CountableSpan g₀ v hv hc n
      DenseRange a ∧ DenseRange (fun i => scalarH1ToL2 g₀ (a i)) ∧
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        ∃ (L : Set M) (τ : ℕ → ℕ), IsCompact L ∧ tsupport ψ ⊆ L ∧
          (∀ k, tsupport (v (τ k)) ⊆ L) ∧
          Tendsto (fun k => a (τ k)) atTop
            (𝓝 (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩))) ∧
      ∃ (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
        (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
        (hφc : ∀ n i, HasCompactSupport (φ n i))
        (hJ : ∀ n, Injective (scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n))),
        let J := fun n => scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)
        (∀ n, J n = (W n).subtypeL) ∧
        (∀ n, LinearMap.range (J n).toLinearMap = W n) ∧
        (∀ n i, tsupport (φ n i) ⊆ ⋃ j : Fin n, tsupport (v j)) ∧
        (∀ n (w : W n), tsupport (scalarCompactTrialFunction (φ n) w) ⊆
          ⋃ j : Fin n, tsupport (v j)) ∧
        (∀ i, ∀ᶠ n in atTop, ∃ w : W n, J n w = a i) ∧
        (∀ m n (hmn : m ≤ n) (w : W m),
          scalarCompactTrialFunction (φ n)
            (Submodule.inclusion (scalarH1CountableSpan_mono g₀ v hv hc hmn) w) =
          scalarCompactTrialFunction (φ m) w) ∧
        ∀ (f₀ : Lp ℝ 2 μ₀) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
        let u₀ := fun n => scalarFiniteL2SourceCoefficient g₀ g hb
          (φ n) (hφ n) (hφc n) (hJ n) s f₀
        let U := fun n => scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb
          (φ n) (hφ n) (hφc n) (hJ n) F s (u₀ n)
        let X := fun n r => J n (U n r)
        let data := ‖f₀‖^2 + ‖F‖^2
        ∃ hX : ∀ n, MemLp (X n) 2 ν,
          let Y : ℕ → Z := fun n => (hX n).toLp (X n)
          ∃ (V : Z) (σ : ℕ → ℕ), StrictMono σ ∧
            (∀ ℓ : Z →L[ℝ] ℝ,
              Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ V))) ∧
            ‖V‖^2 ≤ Filter.liminf (fun n => ‖Y n‖^2) atTop ∧
            Filter.liminf (fun n => ‖Y n‖^2) atTop ≤ A * data ∧
            (∀ B : Z,
              Integrable (fun r => m (pTime r) (V r) (B r)) ν ∧
              Integrable (fun r => e (pTime r) (V r) (B r)) ν ∧
              (∀ n, Integrable (fun r => m (pTime r) (X n r) (B r)) ν ∧
                Integrable (fun r => e (pTime r) (X n r) (B r)) ν) ∧
              Tendsto (fun n => ∫ r, m (pTime r) (X (σ n) r) (B r) ∂ν) atTop
                (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) ∧
              Tendsto (fun n => ∫ r, e (pTime r) (X (σ n) r) (B r) ∂ν) atTop
                (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν))) ∧
            ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
              let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
              let Mlim := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
              let Elim := fun r => ∫ x, (g (pTime r)).inner x
                (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                (gradFun (g (pTime r)) ψ x) ∂μ r
              let Rlim := fun r => ∫ x, metricScalarAt (g (pTime r)) x *
                scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
              let L := fun r => ∫ x, F r x * ψ x ∂μ r
              (∀ r : ℝ,
                Integrable (fun x => scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
                Integrable (fun x => (g (pTime r)).inner x
                  (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                  (gradFun (g (pTime r)) ψ x)) (μ r) ∧
                Integrable (fun x => metricScalarAt (g (pTime r)) x *
                  scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
                Integrable (fun x => F r x * ψ x) (μ r) ∧
                m (pTime r) (V r) b = Mlim r ∧ e (pTime r) (V r) b = Elim r) ∧
              Integrable Mlim ν ∧ Integrable Elim ν ∧ Integrable Rlim ν ∧ Integrable L ν ∧
              ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η lo = 0 → η hi = 0 →
                Integrable (fun r => deriv η r * Mlim r + η r * (L r - Elim r - Rlim r)) ν ∧
                (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν) = 0

/-- One produced native Galerkin weak limit satisfies every compact smooth scalar test. -/
theorem scalarGalerkinAllCompactTests
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    compactAllTestConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  classical
  unfold compactAllTestConclusion
  intro μ₀ ν H₁ Z s pt μ T m e
  obtain ⟨A, hA, hall⟩ := scalarGalerkinCompactWeakLimit g₀ hg hlt hKD hb hpde κ hκ hR
  obtain ⟨v, hv, hc, hd, hdL, happ, φ, hφ, hφc, hJ, hJi, hJr, hφsup, hwsup, had, hcoh⟩ :=
    exists_supported_scalarGalerkinTests g₀
  refine ⟨A, hA, v, hv, hc, ?_⟩
  intro a W
  refine ⟨hd, hdL, ?_, φ, hφ, hφc, hJi, ?_⟩
  · intro ψ hψ hψc
    obtain ⟨L, hL, hψL, τ, hτ, ht⟩ := happ ψ hψ hψc
    exact ⟨L, τ, hL, hψL, hτ, ht⟩
  intro J
  refine ⟨hJ, hJr, hφsup, hwsup, had, hcoh, ?_⟩
  intro f₀ F u₀ U X data
  obtain ⟨hX, V, σ, hσ, hweak, hlo, hhi, hpairs, htests⟩ :=
    hall (fun n => ↥(W n)) φ hφ hφc hJi f₀ F
  refine ⟨hX, ?_⟩
  intro Y
  refine ⟨V, σ, hσ, hweak, hlo, hhi, hpairs, ?_⟩
  intro ψ hψ hψc b Mlim Elim Rlim Lload
  obtain ⟨K, hK, hψK, τ, hτ, ht⟩ := happ ψ hψ hψc
  let χ := fun k => v (τ k)
  have hχ (k) : ContMDiff I 𝓘(ℝ) ∞ (χ k) := hv (τ k)
  have hχc (k) : HasCompactSupport (χ k) := hc (τ k)
  let d := fun k x => χ k x - ψ x
  let md := fun k r => ∫ x, scalarH1ToL2 g₀ (V r) x * d k x ∂μ r
  let ed := fun k r => ∫ x, (g (pt r)).inner x
    (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
    (gradFun (g (pt r)) (d k) x) ∂μ r
  let rd := fun k r => ∫ x, metricScalarAt (g (pt r)) x *
    scalarH1ToL2 g₀ (V r) x * d k x ∂μ r
  let ld := fun k r => ∫ x, F r x * d k x ∂μ r
  let mg := fun k r => ∫ x, scalarH1ToL2 g₀ (V r) x * χ k x ∂μ r
  let eg := fun k r => ∫ x, (g (pt r)).inner x
    (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
    (gradFun (g (pt r)) (χ k) x) ∂μ r
  let rg := fun k r => ∫ x, metricScalarAt (g (pt r)) x *
    scalarH1ToL2 g₀ (V r) x * χ k x ∂μ r
  let lg := fun k r => ∫ x, F r x * χ k x ∂μ r
  have hgen (k) := htests (χ k) (hχ k) (hχc k) (had (τ k))
  obtain ⟨Q, _, _, hpass⟩ := physical_compactTest_passage g₀ hg hlt hKD hb hpde K hK
  obtain ⟨hdspace, hdtime, _, _, _, _, hdweight⟩ :=
    hpass ψ hψ hψc χ hχ hχc hψK hτ ht V F
  have hs (k : ℕ) (r : ℝ) :
      Integrable (fun x => scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
      Integrable (fun x => (g (pt r)).inner x
        (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
        (gradFun (g (pt r)) ψ x)) (μ r) ∧
      Integrable (fun x => metricScalarAt (g (pt r)) x *
        scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
      Integrable (fun x => F r x * ψ x) (μ r) ∧
      md k r = mg k r - Mlim r ∧ ed k r = eg k r - Elim r ∧
      rd k r = rg k r - Rlim r ∧ ld k r = lg k r - Lload r := by
    have hm := subtract_integrable ((hgen k).1 r).1 (hdspace k r).1
      (h := fun x => scalarH1ToL2 g₀ (V r) x * ψ x)
      (fun x => by dsimp [d]; ring)
    have he := subtract_integrable ((hgen k).1 r).2.1 (hdspace k r).2.1
      (h := fun x => (g (pt r)).inner x
        (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
        (gradFun (g (pt r)) ψ x)) (fun x => by
          change (g (pt r)).inner x _ (gradFun (g (pt r)) (fun y => χ k y - ψ y) x) = _
          rw [grad_sub _ _ _ (hχ k) hψ, map_sub])
    have hr := subtract_integrable ((hgen k).1 r).2.2.1 (hdspace k r).2.2.1
      (h := fun x => metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x)
      (fun x => by dsimp [d]; ring)
    have hl := subtract_integrable ((hgen k).1 r).2.2.2.1 (hdspace k r).2.2.2.1
      (h := fun x => F r x * ψ x) (fun x => by dsimp [d]; ring)
    exact ⟨hm.1, he.1, hr.1, hl.1, hm.2, he.2, hr.2, hl.2⟩
  have hmEq (k r) : md k r = mg k r - Mlim r := (hs k r).2.2.2.2.1
  have heEq (k r) : ed k r = eg k r - Elim r := (hs k r).2.2.2.2.2.1
  have hrEq (k r) : rd k r = rg k r - Rlim r := (hs k r).2.2.2.2.2.2.1
  have hlEq (k r) : ld k r = lg k r - Lload r := (hs k r).2.2.2.2.2.2.2
  have hmI : Integrable Mlim ν :=
    (subtract_integrable (hgen 0).2.1 (hdtime 0).1 (hmEq 0)).1
  have heI : Integrable Elim ν :=
    (subtract_integrable (hgen 0).2.2.1 (hdtime 0).2.1 (heEq 0)).1
  have hrI : Integrable Rlim ν :=
    (subtract_integrable (hgen 0).2.2.2.1 (hdtime 0).2.2.1 (hrEq 0)).1
  have hlI : Integrable Lload ν :=
    (subtract_integrable (hgen 0).2.2.2.2.1 (hdtime 0).2.2.2 (hlEq 0)).1
  obtain ⟨_, _, _, hmass, _⟩ := scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  refine ⟨fun r => ⟨(hs 0 r).1, (hs 0 r).2.1, (hs 0 r).2.2.1,
    (hs 0 r).2.2.2.1, (hmass (pt r) (V r)).2.1,
    (energy_physical g₀ g hb ψ hψ hψc (pt r) (V r)).2⟩,
    hmI, heI, hrI, hlI, ?_⟩
  intro η hη hηlo hηhi
  have hmη := slab_mul hmI hη.continuous_deriv_one.continuousOn
  have heη := slab_mul heI hη.continuous.continuousOn
  have hrη := slab_mul hrI hη.continuous.continuousOn
  have hlη := slab_mul hlI hη.continuous.continuousOn
  have hi : Integrable (fun r => deriv η r * Mlim r +
      η r * (Lload r - Elim r - Rlim r)) ν := by
    convert ((hmη.add hlη).sub heη).sub hrη using 1
    funext r
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  refine ⟨hi, ?_⟩
  obtain ⟨hdI, hdlim⟩ := hdweight η hη
  have hzero (k) : (∫ r, deriv η r * mg k r +
      η r * (lg k r - eg k r - rg k r) ∂ν) = 0 :=
    ((hgen k).2.2.2.2.2.2 η hη hηlo hηhi).2.2.2.2.2
  have hint (k) : (∫ r, deriv η r * md k r +
      η r * (ld k r - ed k r - rd k r) ∂ν) =
      -(∫ r, deriv η r * Mlim r + η r * (Lload r - Elim r - Rlim r) ∂ν) := by
    have hgi := ((hgen k).2.2.2.2.2.2 η hη hηlo hηhi).1
    have hx : (fun r => deriv η r * md k r + η r * (ld k r - ed k r - rd k r)) =
        fun r => (deriv η r * mg k r + η r * (lg k r - eg k r - rg k r)) -
          (deriv η r * Mlim r + η r * (Lload r - Elim r - Rlim r)) := by
      funext r
      rw [hmEq, heEq, hrEq, hlEq]
      ring
    rw [hx, integral_sub hgi hi, hzero, zero_sub]
  have hh := tendsto_nhds_unique hdlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hint k).symm))
  exact neg_eq_zero.mp hh.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
