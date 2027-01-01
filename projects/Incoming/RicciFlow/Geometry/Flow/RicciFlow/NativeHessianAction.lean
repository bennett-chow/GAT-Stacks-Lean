/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianGradient

/-! # From Hermitian to real Hessian action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- Both integrability assertions for the original moving volume, with time offset a. -/
def slabAction {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (F : ℝ → M → ℝ) : Prop :=
  let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
  (∀ᵐ r ∂timeMeasure T, Integrable (F (a + r)) (μ r)) ∧
    Integrable (fun r => ∫ x, F (a + r) x ∂μ r) (timeMeasure T)

/-- Logarithmic first-order cutoff cost for fixed N, before any large-N limit. -/
def slabLogCutoffs {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (Q : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
  ∀ N : ℝ, 1 ≤ N → ∃ χ : ℕ → C^∞⟮I, M; ℝ⟯,
    (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc 0 1) ∧
    (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
    let Z := fun j t x => (1 + Real.log (1 + Q t x / N)) ^ 2 *
      normGradSqFun (S.family.metric t) (χ j) x
    (∀ j, slabAction S a T (Z j)) ∧
      Tendsto (fun j => ∫ r, ∫ x, Z j (a + r) x ∂μ r ∂timeMeasure T) atTop (𝓝 0)

/-- Compact spatial input of #1249, evaluated at one regular time. -/
def slabLogGreen (g : SmoothRiemannianMetric I M) (Q : C^∞⟮I, M; ℝ⟯)
    (A B : M → ℝ) : Prop :=
  ∀ (χ : C^∞⟮I, M; ℝ⟯), HasCompactSupport χ → ∀ N : ℝ, 1 ≤ N →
    let μ := riemannianVolumeMeasure I M g
    let y := fun x => 1 + Q x / N
    let l := fun x => Real.log (y x)
    let F := fun x => (1 + l x) / y x
    let R := fun x => χ x ^ 2 * (F x * (ΔG g Q x - 2 * A x) + A x / y x)
    let C := fun x => 128 * χ x ^ 2 * B x + 8 * N * (1 + l x) ^ 2 * normGradSqFun g χ x
    Integrable C μ → Integrable R μ ∧ (∫ x, R x ∂μ) ≤ ∫ x, C x ∂μ

/-- A logarithmic primitive and two successive exhaustion arguments on the same flow. -/
def nativeLogSpacetimeActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Prop :=
  IsSolutionOn S →
  ∀ a T K : ℝ, 0 < T → 0 ≤ K → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    (∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    ∀ (Q : ℝ → C^∞⟮I, M; ℝ⟯) (A B : ℝ → M → ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    ContinuousOn (fun p : ℝ × M => A p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => Q s x)
      (ΔG (S.family.metric t) (Q t) x - 2 * A t x) t) →
    (∀ t x, 0 ≤ Q t x) → (∀ t x, 0 ≤ A t x) → (∀ t x, 0 ≤ B t x) →
    (∀ t ∈ D.regular, slabLogGreen (S.family.metric t) (Q t) (A t) (B t)) →
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    Integrable (fun x => Q a x) (μ 0) →
    slabAction S a T (fun t x => Q t x) → slabAction S a T B →
    slabLogCutoffs S a T Q →
    slabAction S a T A ∧
      (∫ r, ∫ x, A (a + r) x ∂μ r ∂timeMeasure T) ≤ (∫ x, Q a x ∂μ 0) +
        K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
          128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T)

open DifferentialGeometry.Analysis
open private compact_ftc exhaustion exhaust_slice time_fatou from
  RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private compact_weight from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

private def prim (N q : ℝ) : ℝ :=
  N * (Real.log (1 + q / N) + Real.log (1 + q / N) ^ 2 / 2)

private lemma prim_bound {N q : ℝ} (hn : 0 < N) (hq : 0 ≤ q) :
    0 ≤ prim N q ∧ prim N q ≤ q := by
  have hy := le_add_of_nonneg_right (a := (1 : ℝ)) (div_nonneg hq hn.le)
  have hl := Real.log_nonneg hy
  have he := Real.quadratic_le_exp_of_nonneg hl
  rw [Real.exp_log (zero_lt_one.trans_le hy)] at he
  unfold prim
  refine ⟨by positivity, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hn]
  linarith only [he]

private lemma prim_deriv {N q : ℝ} (hn : 0 < N) (hq : 0 ≤ q) :
    HasDerivAt (prim N) ((1 + Real.log (1 + q / N)) / (1 + q / N)) q := by
  have hy : 0 < 1 + q / N := by positivity
  have hh : HasDerivAt (fun z : ℝ => 1 + z / N) (1 / N) q :=
    ((hasDerivAt_id' q).div_const N).const_add 1
  have hl := hh.log hy.ne'
  convert (hl.add ((hl.pow 2).div_const 2)).const_mul N using 1
  · rfl
  norm_num
  field_simp

private lemma prim_smooth {N q : ℝ} (hn : 0 < N) (hq : 0 ≤ q) :
    ContDiffAt ℝ ∞ (prim N) q := by
  have hy : ContDiffAt ℝ ∞ (fun z : ℝ => 1 + z / N) q := by fun_prop
  have hl := hy.log (show 1 + q / N ≠ 0 by positivity)
  exact contDiffAt_const.mul (hl.add ((hl.pow 2).div_const 2))

private def testValue (N : ℝ) (Q χ : C^∞⟮I, M; ℝ⟯) (x : M) :=
  χ x ^ 2 * prim N (Q x)

private def testRate (g : SmoothRiemannianMetric I M) (N : ℝ)
    (Q χ : C^∞⟮I, M; ℝ⟯) (A : M → ℝ) (x : M) :=
  χ x ^ 2 * (((1 + Real.log (1 + Q x / N)) / (1 + Q x / N)) * (ΔG g Q x - 2 * A x) -
    metricScalarAt g x * prim N (Q x))

private lemma moving_log {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) (A : ℝ → M → ℝ) (χ : C^∞⟮I, M; ℝ⟯)
    {N : ℝ} (hn : 0 < N) (a r : ℝ) (ht : a + r ∈ D.regular)
    (x : M) (hq : 0 ≤ Q (a + r) x) (hd : HasDerivAt (fun t => Q t x)
      (ΔG (S.family.metric (a + r)) (Q (a + r)) x - 2 * A (a + r) x) (a + r)) :
    let g := fun s => S.family.metric (a + s)
    HasDerivAt (fun s => riemannianVolumeDensity q (g s) x * testValue N (Q (a + s)) χ x)
      (riemannianVolumeDensity q (g r) x *
        testRate (g r) N (Q (a + r)) χ (A (a + r)) x) r := by
  intro g
  have hv := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q ht x
  have hu := (prim_deriv hn hq).comp (a + r) hd
  have h := (hv.mul (hu.const_mul (χ x ^ 2))).scomp r ((hasDerivAt_id' r).const_add a)
  convert h using 1
  · rfl
  dsimp only [testRate, g, SolutionOn.scalar, SolutionFamily.scalar, Function.comp_apply]
  simp only [SolutionOn.family_metric, one_smul]
  ring

private lemma compact_log_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (Q : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => Q s x)
      (ΔG (S.family.metric t) (Q t) x - 2 * W t x) t)
    (hq : ∀ t x, 0 ≤ Q t x) {N : ℝ} (hn : 0 < N)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, c + r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := fun r => S.family.metric (c + r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let A := fun r => ∫ x, testRate (g r) N (Q (c + r)) χ (W (c + r)) x ∂μ r
    Integrable A (timeMeasure T) ∧
      (∫ r, A r ∂timeMeasure T) = (∫ x, testValue N (Q (c + T)) χ x ∂μ T) -
        ∫ x, testValue N (Q (c + 0)) χ x ∂μ 0 := by
  intro g μ A
  let q := S.family.metric c
  let ν := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let J := {r | c + r ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.add continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c + p.1, p.2)) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hm : Set.MapsTo (fun p : ℝ × M => (c + p.1, p.2)) (J ×ˢ (univ : Set M))
      (D.regular ×ˢ (univ : Set M)) := fun p ht => ⟨ht.1, mem_univ _⟩
  let F := fun r x => riemannianVolumeDensity q (g r) x * testValue N (Q (c + r)) χ x
  let R := fun r x => riemannianVolumeDensity q (g r) x *
    testRate (g r) N (Q (c + r)) χ (W (c + r)) x
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ (univ : Set M)) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
    have hv := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).comp hrev.contMDiffOn hm
    have hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => χ p.2) (J ×ˢ (univ : Set M)) :=
      (χ.contMDiff.comp contMDiff_snd).contMDiffOn
    have hu' := hu.comp hrev.contMDiffOn hm
    have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => prim N (Q (c + p.1) p.2)) (J ×ˢ (univ : Set M)) :=
      fun p h => by
        have hd := (prim_smooth hn (hq (c + p.1) p.2)).contMDiffAt
        have val := hd.comp_contMDiffWithinAt p (hu' p h)
        exact val
    simp only [F, testValue, sq]
    exact hv.mul ((hχ.mul hχ).mul hl)
  have ht := compact_ftc (μ := ν) hJ F R (K := tsupport χ) hs hf
    (fun r x _ hx => by simp [F, testValue, image_eq_zero_of_notMem_tsupport hx])
    (fun r x _ hx => by simp [R, testRate, image_eq_zero_of_notMem_tsupport hx])
    (fun r hr x => moving_log S hS q Q W χ hn c r hr x (hq _ _) (hd _ hr x))
    hT (fun r hr => hreg r hr)
  have he (r : ℝ) : A r = ∫ x, R r x ∂ν :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  have he' (r : ℝ) : (∫ x, testValue N (Q (c + r)) χ x ∂μ r) = ∫ x, F r x ∂ν :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  rw [funext he, he', he']
  exact ht

private def logCost (g : SmoothRiemannianMetric I M) (Q χ : C^∞⟮I, M; ℝ⟯)
    (N : ℝ) (x : M) := (1 + Real.log (1 + Q x / N)) ^ 2 * normGradSqFun g χ x

private def damp (Q : C^∞⟮I, M; ℝ⟯) (A : M → ℝ) (N : ℝ) (x : M) :=
  (1 + Q x / N)⁻¹ * A x

private lemma cost_le {v R K q N : ℝ} (hv : v ∈ Icc 0 1) (hR : -K ≤ R) (hk : 0 ≤ K)
    (hn : 0 < N) (hq : 0 ≤ q) : -(v ^ 2 * (R * prim N q)) ≤ K * q := by
  obtain ⟨hnn, hu⟩ := prim_bound hn hq
  have h : v ^ 2 * prim N q ≤ q :=
    (mul_le_of_le_one_left hnn (pow_le_one₀ hv.1 hv.2)).trans hu
  have h' := mul_le_mul_of_nonneg_right hR (mul_nonneg (sq_nonneg v) hnn)
  linarith only [h', mul_le_mul_of_nonneg_left h hk]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
omit [SigmaCompactSpace M] in
private lemma damp_cont (Q : C^∞⟮I, M; ℝ⟯) {A : M → ℝ}
    (ha : Continuous A) (hq : ∀ x, 0 ≤ Q x) {N : ℝ} (hn : 0 < N) :
    Continuous (damp Q A N) := by
  have hy : Continuous (fun x => 1 + Q x / N) :=
    continuous_const.add (Q.contMDiff.continuous.div_const N)
  exact (hy.inv₀ fun x => (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (hq x) hn.le)).ne').mul ha

private lemma spatial_log (g : SmoothRiemannianMetric I M)
    (Q χ : C^∞⟮I, M; ℝ⟯) (A B : M → ℝ) (hs : HasCompactSupport χ)
    (hu : ∀ x, χ x ∈ Icc 0 1) (hq : ∀ x, 0 ≤ Q x) (hb : ∀ x, 0 ≤ B x)
    (ha : Continuous A) (hg : slabLogGreen g Q A B)
    {N K : ℝ} (hn : 1 ≤ N) (hk : 0 ≤ K) (hR : ∀ x, -K ≤ metricScalarAt g x)
    (hsc : Continuous (metricScalarAt g)) :
    let μ := riemannianVolumeMeasure I M g
    let Z := logCost g Q χ N
    Integrable Q μ → Integrable B μ → Integrable Z μ →
    (∫ x, χ x ^ 2 * damp Q A N x ∂μ) + (∫ x, testRate g N Q χ A x ∂μ) ≤
      K * (∫ x, Q x ∂μ) + 128 * (∫ x, B x ∂μ) + 8 * N * ∫ x, Z x ∂μ := by
  intro μ Z hqi hbi hzi
  have hp := zero_lt_one.trans_le hn
  let F := fun x => (1 + Real.log (1 + Q x / N)) / (1 + Q x / N)
  let R := fun x => χ x ^ 2 * (F x * (ΔG g Q x - 2 * A x) + A x / (1 + Q x / N))
  let C := fun x => 128 * χ x ^ 2 * B x +
    8 * N * (1 + Real.log (1 + Q x / N)) ^ 2 * normGradSqFun g χ x
  let V := fun x => χ x ^ 2 * (metricScalarAt g x * prim N (Q x))
  let D := fun x => χ x ^ 2 * damp Q A N x
  have hχ : Continuous (fun x => χ x ^ 2) := χ.contMDiff.continuous.pow 2
  have hw : Integrable (fun x => χ x ^ 2 * B x) μ := by
    refine hbi.mono' (hχ.aestronglyMeasurable.mul hbi.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hb x))]
    exact mul_le_of_le_one_left (hb x) (pow_le_one₀ (hu x).1 (hu x).2)
  have hc : Integrable C μ := by
    refine ((hw.const_mul 128).add (hzi.const_mul (8 * N))).congr ?_
    filter_upwards [] with x
    simp only [C, Z, logCost, Pi.add_apply, mul_assoc]
  obtain ⟨hr, hrb⟩ : Integrable R μ ∧ (∫ x, R x ∂μ) ≤ ∫ x, C x ∂μ := hg χ hs N hn hc
  have hd : Integrable D μ := compact_weight g χ hs (damp_cont Q ha hq hp)
  have hpr : Continuous (fun x => prim N (Q x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (prim_smooth hp (hq x)).continuousAt.comp (Q.contMDiff.continuous.continuousAt)
  have hv : Integrable V μ := compact_weight g χ hs (hsc.mul hpr)
  have he : testRate g N Q χ A = fun x => R x - V x - D x := by
    funext x
    dsimp only [testRate, R, V, D, damp, F]
    ring
  have hm : (∫ x, C x ∂μ) ≤ 128 * (∫ x, B x ∂μ) + 8 * N * ∫ x, Z x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (hbi.const_mul _) (hzi.const_mul _)]
    refine integral_mono hc ((hbi.const_mul _).add (hzi.const_mul _)) ?_
    intro x
    simp only [C, logCost, Z]
    linarith only [mul_le_of_le_one_left (hb x) (pow_le_one₀ (hu x).1 (hu x).2 (n := 2))]
  have hvb : -(∫ x, V x ∂μ) ≤ K * ∫ x, Q x ∂μ := by
    rw [← integral_neg, ← integral_const_mul]
    exact integral_mono hv.neg (hqi.const_mul _) fun x => cost_le (hu x) (hR x) hk hp (hq x)
  have hrv : Integrable (fun x => R x - V x) μ := hr.sub hv
  rw [he, integral_sub hrv hd, integral_sub hr hv]
  change (∫ x, D x ∂μ) + _ ≤ _
  linarith only [hrb, hm, hvb]

open scoped ENNReal

private lemma damping_limit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure X) (F : Y → X → ℝ) (η : Y → ℕ → X → ℝ)
    (hh : ∀ y j x, η y j x ∈ Icc 0 1)
    (ht : ∀ y x, Tendsto (fun j => η y j x) atTop (𝓝 1))
    (hf : ∀ᵐ y ∂ν, Measurable (F y) ∧ (∀ x, 0 ≤ F y x))
    {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hb : ∀ j,
      let G := fun y => ∫ x, η y j x * F y x ∂μ y
      (∀ᵐ y ∂ν, Integrable (fun x => η y j x * F y x) (μ y)) ∧
        Integrable G ν ∧ (∫ y, G y ∂ν) ≤ u j) :
    let A := fun y => ∫ x, F y x ∂μ y
    (∀ᵐ y ∂ν, Integrable (F y) (μ y)) ∧ Integrable A ν ∧ (∫ y, A y ∂ν) ≤ b := by
  intro A
  let G := fun j y => ∫ x, η y j x * F y x ∂μ y
  have hn (j : ℕ) : ∀ᵐ y ∂ν, 0 ≤ G j y :=
    hf.mono fun y hy => integral_nonneg fun x => mul_nonneg (hh y j x).1 (hy.2 x)
  obtain ⟨hfin, hbd⟩ := time_fatou ν G (fun j => (hb j).2.1) hn hu (fun j => (hb j).2.2)
  have hlim : ∀ᵐ y ∂ν, Integrable (F y) (μ y) ∧
      Tendsto (fun j => G j y) atTop (𝓝 (A y)) := by
    filter_upwards [hf, hfin, ae_all_iff.mpr (fun j => (hb j).1)] with y hy h hi
    exact exhaust_slice (μ y) (F y) hy.1 hy.2 (η y) (hh y) (ht y) hi h
  have hfat : (∫⁻ y, ENNReal.ofReal (A y) ∂ν) ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hbd
    filter_upwards [hlim] with y hy
    exact (ENNReal.tendsto_ofReal hy.2).liminf_eq.symm
  have hp : ∀ᵐ y ∂ν, 0 ≤ A y := hf.mono fun y hy => integral_nonneg hy.2
  have hA : Integrable A ν :=
    ⟨aestronglyMeasurable_of_tendsto_ae (f := G) atTop
      (fun j => (hb j).2.1.aestronglyMeasurable) (hlim.mono fun _ h => h.2),
      (hasFiniteIntegral_iff_ofReal hp).mpr (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb0 : 0 ≤ b := ge_of_tendsto' hu fun j =>
    (integral_nonneg_of_ae (hn j)).trans (hb j).2.2
  rw [← ofReal_integral_eq_lintegral_ofReal hA hp] at hfat
  exact ⟨hlim.mono fun _ h => h.1, hA, (ENNReal.ofReal_le_ofReal_iff hb0).mp hfat⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
omit [SigmaCompactSpace M] in
private lemma slice_cont {J : Set ℝ} {f : ℝ × M → ℝ}
    (hf : ContinuousOn f (J ×ˢ (univ : Set M))) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x => f (t, x)) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht, mem_univ _⟩))

omit [I.Boundaryless] in
private lemma cut_damp_time {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (Q : ℝ → C^∞⟮I, M; ℝ⟯) (A : ℝ → M → ℝ)
    (hq : ∀ t x, 0 ≤ Q t x)
    (hu : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    {N a T : ℝ} (hn : 0 < N) (hreg : ∀ r ∈ Icc 0 T, a + r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    Integrable (fun r => ∫ x, χ x ^ 2 * damp (Q (a + r)) (A (a + r)) N x ∂μ r)
      (timeMeasure T) := by
  intro μ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := fun t x => χ x ^ 2 * damp (Q t) (A t) N x
  have hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
    have hχ : Continuous (fun p : ℝ × M => χ p.2) := χ.contMDiff.continuous.comp continuous_snd
    exact (hχ.pow 2).continuousOn.mul (((continuousOn_const.add (hu.div_const N)).inv₀
      fun p _ => (add_pos_of_pos_of_nonneg one_pos (div_nonneg (hq p.1 p.2) hn.le)).ne').mul ha)
  have he := continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
    (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j).continuousOn) f hf (K := tsupport χ) hs
    (fun t _ x hx => by simp [f, image_eq_zero_of_notMem_tsupport hx])
  exact (he.comp (continuous_const.add continuous_id).continuousOn hreg).integrableOn_Icc

private lemma compact_budget {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a T K : ℝ} (ht : 0 < T) (hk : 0 ≤ K)
    (hreg : ∀ r ∈ Icc 0 T, a + r ∈ D.regular)
    (hl : ∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) (A B : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => Q s x)
      (ΔG (S.family.metric t) (Q t) x - 2 * A t x) t)
    (hq : ∀ t x, 0 ≤ Q t x) (hb : ∀ t x, 0 ≤ B t x)
    (hg : ∀ t ∈ D.regular, slabLogGreen (S.family.metric t) (Q t) (A t) (B t))
    (h₀ : Integrable (Q a) (riemannianVolumeMeasure I M (S.family.metric (a + 0))))
    (hqi : slabAction S a T (fun t x => Q t x)) (hbi : slabAction S a T B)
    {N : ℝ} (hn : 1 ≤ N) (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ)
    (hv : ∀ x, χ x ∈ Icc 0 1)
    (hz : slabAction S a T (fun t => logCost (S.family.metric t) (Q t) χ N)) :
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    let Z := fun r => ∫ x, logCost (S.family.metric (a + r)) (Q (a + r)) χ N x ∂μ r
    let Y := fun r => ∫ x, χ x ^ 2 * damp (Q (a + r)) (A (a + r)) N x ∂μ r
    Integrable Y (timeMeasure T) ∧
      (∫ r, Y r ∂timeMeasure T) ≤ (∫ x, Q a x ∂μ 0) +
        K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
          128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T) +
            8 * N * ∫ r, Z r ∂timeMeasure T := by
  intro μ Z Y
  have hp := zero_lt_one.trans_le hn
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R := fun r => ∫ x, testRate (S.family.metric (a + r)) N (Q (a + r)) χ (A (a + r)) x ∂μ r
  let U := fun r => ∫ x, Q (a + r) x ∂μ r
  let V := fun r => ∫ x, B (a + r) x ∂μ r
  let I₀ := fun r => ∫ x, testValue N (Q (a + r)) χ x ∂μ r
  have hy : Integrable Y (timeMeasure T) :=
    cut_damp_time S hS Q A hq hu.continuousOn ha hp hreg χ hs
  obtain ⟨hr, he⟩ : Integrable R (timeMeasure T) ∧
      (∫ r, R r ∂timeMeasure T) = I₀ T - I₀ 0 :=
    compact_log_rate S hS Q A hu hd hq hp ht hreg χ hs
  have hi : I₀ 0 ≤ ∫ x, Q a x ∂μ 0 := by
    have hm : ∀ x, testValue N (Q (a + 0)) χ x ≤ Q a x := by
      intro x
      rw [add_zero]
      obtain ⟨hnn, hmax⟩ := prim_bound hp (hq a x)
      exact (mul_le_of_le_one_left hnn (pow_le_one₀ (hv x).1 (hv x).2)).trans hmax
    apply integral_mono_of_nonneg _ h₀ (Eventually.of_forall hm)
    exact Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg _) (prim_bound hp (hq _ _)).1
  have hf : 0 ≤ I₀ T := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (prim_bound hp (hq _ _)).1
  have hm : ∀ᵐ r ∂timeMeasure T, Y r + R r ≤ K * U r + 128 * V r + 8 * N * Z r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)),
      hqi.1, hbi.1, hz.1] with r h hq' hb' hz'
    have hh := hreg r h
    exact spatial_log _ _ χ _ _ hs hv (hq _) (hb _) (slice_cont ha hh) (hg _ hh) hn hk
      (hl r h) (slice_cont hS.smoothMetric.metricScalar_continuousOn hh) hq' hb' hz'
  have hU : Integrable (fun r => K * U r) (timeMeasure T) := hqi.2.const_mul _
  have hV : Integrable (fun r => 128 * V r) (timeMeasure T) := hbi.2.const_mul _
  have hZ : Integrable (fun r => 8 * N * Z r) (timeMeasure T) := hz.2.const_mul _
  have hx : Integrable (fun r => K * U r + 128 * V r) (timeMeasure T) :=
    (hqi.2.const_mul K).add (hbi.2.const_mul _)
  have hh := integral_mono_ae (hy.add hr) (hx.add hZ) hm
  simp only [Pi.add_apply, integral_add hy hr, integral_add hx hZ,
    integral_add hU hV, integral_const_mul] at hh
  refine ⟨hy, ?_⟩
  dsimp only [U, V, Z] at hh ⊢
  linarith only [he, hi, hf, hh]

private lemma fixed_scale {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a T K : ℝ} (ht : 0 < T) (hk : 0 ≤ K)
    (hreg : ∀ r ∈ Icc 0 T, a + r ∈ D.regular)
    (hl : ∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) (A B : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => Q s x)
      (ΔG (S.family.metric t) (Q t) x - 2 * A t x) t)
    (hq : ∀ t x, 0 ≤ Q t x) (hb : ∀ t x, 0 ≤ B t x)
    (hg : ∀ t ∈ D.regular, slabLogGreen (S.family.metric t) (Q t) (A t) (B t))
    (h₀ : Integrable (Q a) (riemannianVolumeMeasure I M (S.family.metric (a + 0))))
    (hqi : slabAction S a T (fun t x => Q t x)) (hbi : slabAction S a T B)
    (hnn : ∀ t x, 0 ≤ A t x) (hcut : slabLogCutoffs S a T Q)
    {N : ℝ} (hn : 1 ≤ N) :
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    let Y := fun t => damp (Q t) (A t) N
    slabAction S a T Y ∧
      (∫ r, ∫ x, Y (a + r) x ∂μ r ∂timeMeasure T) ≤ (∫ x, Q a x ∂μ 0) +
        K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
          128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T) := by
  intro μ Y
  obtain ⟨χ, hs, hv, hx, hz, he⟩ := hcut N hn
  let Z := fun j t => logCost (S.family.metric t) (Q t) (χ j) N
  let C := (∫ x, Q a x ∂μ 0) + K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
    128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T)
  let W := fun j => C + 8 * N * ∫ r, ∫ x, Z j (a + r) x ∂μ r ∂timeMeasure T
  have hw : Tendsto W atTop (𝓝 C) := by
    simpa only [mul_zero, add_zero] using! (he.const_mul (8 * N)).const_add C
  have hη (j : ℕ) (x : M) : χ j x ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (hv j x).1 (hv j x).2⟩
  have htη (x : M) : Tendsto (fun j => χ j x ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using (hx x).pow 2
  have hp := zero_lt_one.trans_le hn
  have hf : ∀ᵐ r ∂timeMeasure T, Measurable (Y (a + r)) ∧ (∀ x, 0 ≤ Y (a + r) x) ∧
      ∀ j, Integrable (fun x => χ j x ^ 2 * Y (a + r) x) (μ r) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r h
    have hc : Continuous (Y (a + r)) :=
      damp_cont _ (slice_cont ha (hreg r h)) (hq _) hp
    refine ⟨hc.measurable, fun x => ?_, fun j => compact_weight _ _ (hs j) hc⟩
    exact mul_nonneg (inv_nonneg.mpr (add_nonneg zero_le_one (div_nonneg (hq _ _) hp.le)))
      (hnn _ _)
  have hlim := exhaustion (timeMeasure T) μ (fun r => Y (a + r))
    (fun j x => χ j x ^ 2) hη htη hf hw
    (fun j => compact_budget S hS ht hk hreg hl Q A B hu ha hd hq hb hg h₀ hqi hbi hn
      (χ j) (hs j) (hv j) (hz j))
  exact ⟨⟨hlim.1, hlim.2.1⟩, hlim.2.2⟩

/-- The cutoff limit is for each fixed N. Only then do the weights increase to one. -/
theorem native_log_spacetime_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeLogSpacetimeActionContract S := by
  intro hS a T K ht hk hreg hl Q A B hu ha hd hq hnn hb hg μ h₀ hqi hbi hcut
  let N := fun j : ℕ => (j : ℝ) + 1
  let η := fun r j x => (1 + Q (a + r) x / N j)⁻¹
  have hn (j : ℕ) : 1 ≤ N j := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hη (r : ℝ) (j : ℕ) (x : M) : η r j x ∈ Icc (0 : ℝ) 1 := by
    have he : 1 ≤ 1 + Q (a + r) x / N j :=
      le_add_of_nonneg_right (div_nonneg (hq _ _) (zero_le_one.trans (hn j)))
    exact ⟨inv_nonneg.mpr (zero_le_one.trans he), inv_le_one_of_one_le₀ he⟩
  have htη (r : ℝ) (x : M) : Tendsto (fun j => η r j x) atTop (𝓝 1) := by
    have hN : Tendsto N atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have he := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Q (a + r) x)).div_atTop hN)
    simpa only [add_zero, inv_one] using he.inv₀ (by norm_num)
  have hf : ∀ᵐ r ∂timeMeasure T, Measurable (A (a + r)) ∧ (∀ x, 0 ≤ A (a + r) x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r h
    exact ⟨(slice_cont ha (hreg r h)).measurable, hnn _⟩
  let C := (∫ x, Q a x ∂μ 0) + K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
    128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T)
  have hlim := damping_limit (timeMeasure T) μ (fun r => A (a + r)) η hη htη hf
    (tendsto_const_nhds (x := C)) fun j => by
      have h := fixed_scale S hS ht hk hreg hl Q A B hu ha hd hq hb hg h₀ hqi hbi hnn hcut (hn j)
      exact ⟨h.1.1, h.1.2, h.2⟩
  exact ⟨⟨hlim.1, hlim.2.1⟩, hlim.2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
