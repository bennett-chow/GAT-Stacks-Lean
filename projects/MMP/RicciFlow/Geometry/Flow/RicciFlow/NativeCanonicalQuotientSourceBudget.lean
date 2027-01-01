/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalQuotientSourceBudget

/-! # Canonical joint endpoint mass and local action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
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
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The same canonical row and one local H1 field retain a joint endpoint/action budget. -/
def nativeCanonicalQuotientSourceBudgetContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
    ∀ (V : O) (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      let qV := q.restrictOpen V.val
      let ψ := fun (t : Icc (0 : ℝ) T) (x : V.val) => χ x / k (c - t) x
      ∃ A : ℝ, ∃ hA : 0 ≤ A,
        ∃ hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (ψ t),
        ∃ ha : ∀ t x, |ψ t x| ≤ A,
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ Z : Test,
          ∃! Y : timeL2 (TensorH1Compl qV 1 0) T,
            ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
              fun r => vectorL2Mul qV (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
                (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀ ∧
              ∀ (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
                (∀ x, 0 ≤ θ x) → (∀ x, θ x ≤ 1) →
                (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
                ∃ FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
                  ∃ Aφ : ℝ, ∃ hAφ : 0 ≤ Aφ,
                    ∃ haφ : ∀ r ∈ Icc (c - T) c, ∀ x, |θ x * k r x| ≤ Aφ,
                    let g := fun r => (S.family.metric r).restrictOpen V.val
                    let w := fun r (x : V.val) => θ x * k r x
                    let hw := fun r (_hr : r ∈ Icc (c - T) c) =>
                      (hθ.mul (k r).contMDiff).comp contMDiff_subtype_val
                    let B := vectorMetricFamilyWeightedEnergy qV g FV.metricBound
                      FV.connectionBound w hw Aφ hAφ (fun r hr x => haφ r hr x)
                    let value := fun t : Icc (0 : ℝ) T =>
                      vectorL2Mul qV (ψ t) (hs t) A hA (ha t) (hc.choose V Z t)
                    let physical := fun t : Icc (0 : ℝ) T =>
                      vectorL2MetricEquiv qV (g (c - t))
                        (FV.metricBound (c - t)
                          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) (value t)
                    let mass := fun t : Icc (0 : ℝ) T =>
                      ⟪vectorL2Mul (g (c - t)) (w (c - t))
                          (hw (c - t)
                            ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
                          Aφ hAφ (fun x => haφ (c - t)
                            ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x)
                          (physical t), physical t⟫_ℝ
                    Integrable (fun r => B (pr r) (Y r) (Y r)) (timeMeasure T) ∧
                      ∀ t : Icc (0 : ℝ) T,
                        0 ≤ mass t ∧
                        0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ∧
                        mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ≤
                          ∫ x, k c x * q.inner x (Z.val x) (Z.val x)
                            ∂riemannianVolumeMeasure I M q

private def compactSourceBudgetStatement
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (χ : M → ℝ)
    (value : Icc (0 : ℝ) T → TensorL2 1 0 ((S.family.metric c).restrictOpen V))
    (L : ℝ) (Y : timeL2 (TensorH1Compl ((S.family.metric c).restrictOpen V) 1 0) T) :
    Prop :=
  let qV := (S.family.metric c).restrictOpen V
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
    (∀ x, 0 ≤ θ x) → (∀ x, θ x ≤ 1) →
    (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
    ∃ FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT,
      ∃ Aφ : ℝ, ∃ hAφ : 0 ≤ Aφ,
        ∃ haφ : ∀ r ∈ Icc (c - T) c, ∀ x, |θ x * k r x| ≤ Aφ,
        let g := fun r => (S.family.metric r).restrictOpen V
        let w := fun r (x : V) => θ x * k r x
        let hw := fun r (_hr : r ∈ Icc (c - T) c) =>
          (hθ.mul (k r).contMDiff).comp contMDiff_subtype_val
        let B := vectorMetricFamilyWeightedEnergy qV g FV.metricBound
          FV.connectionBound w hw Aφ hAφ (fun r hr x => haφ r hr x)
        let physical := fun t : Icc (0 : ℝ) T =>
          vectorL2MetricEquiv qV (g (c - t))
            (FV.metricBound (c - t)
              ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) (value t)
        let mass := fun t : Icc (0 : ℝ) T =>
          ⟪vectorL2Mul (g (c - t)) (w (c - t))
              (hw (c - t)
                ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
              Aφ hAφ (fun x => haφ (c - t)
                ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x)
              (physical t), physical t⟫_ℝ
        Integrable (fun r => B (pr r) (Y r) (Y r)) (timeMeasure T) ∧
          ∀ t : Icc (0 : ℝ) T,
            0 ≤ mass t ∧
            0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ∧
            mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ≤
              L

private lemma h1_weak_preimage (g : SmoothRiemannianMetric I M) (T M₀ : ℝ)
    (hM₀ : 0 ≤ M₀) (s : ℕ → timeL2 (TensorH1Compl g 1 0) T)
    (u : timeL2 (TensorL2 1 0 g) T) (w : ℝ → TensorL2 1 0 g)
    (hu : u =ᵐ[timeMeasure T] w) (hs : ∀ n, ‖s n‖ ^ 2 ≤ M₀)
    (hlim : Tendsto (fun n => (TensorH1ComplToTensorL2 g 1 0).compLpL
      2 (timeMeasure T) (s n)) atTop (𝓝 u)) :
    ∀ (P : timeL2 (TensorH1Compl g 1 0) T → Prop),
      (∀ (a : timeL2 (TensorH1Compl g 1 0) T) (ι : ℕ → ℕ), StrictMono ι →
        (∀ ℓ : timeL2 (TensorH1Compl g 1 0) T →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (s (ι n))) atTop (𝓝 (ℓ a))) → P a) →
      ∃! a : timeL2 (TensorH1Compl g 1 0) T,
        ((fun r => TensorH1ComplToTensorL2 g 1 0 (a r)) =ᵐ[timeMeasure T] w) ∧
        ‖a‖ ^ 2 ≤ M₀ ∧ P a := by
  intro P hP
  let j := TensorH1ComplToTensorL2 g 1 0
  let J := j.compLpL 2 (timeMeasure T)
  let R₀ : NNReal := ⟨Real.sqrt M₀, Real.sqrt_nonneg M₀⟩
  have hsR (n : ℕ) : ‖s n‖ ≤ (R₀ : ℝ) := Real.le_sqrt_of_sq_le (hs n)
  obtain ⟨a, ι, hι, haJ, huniq, hweak, haR, _hl, _hg⟩ :=
    native_vector_time_H1_weak_compactness g T s u R₀ hsR hlim
  have haid : (fun r => j (a r)) =ᵐ[timeMeasure T] w := by
    have he : J a =ᵐ[timeMeasure T] u :=
      Eventually.of_forall fun r => congrArg (fun f : timeL2 (TensorL2 1 0 g) T => f r) haJ
    exact (j.coeFn_compLpL a).symm.trans (he.trans hu)
  refine ⟨a, ⟨haid, (Real.le_sqrt (norm_nonneg a) hM₀).mp haR, hP a ι hι hweak⟩, ?_⟩
  intro a' ha'
  apply huniq
  have he : J a' = J a := Lp.ext
    ((j.coeFn_compLpL a').trans (ha'.1.trans (haid.symm.trans (j.coeFn_compLpL a).symm)))
  exact he.trans haJ

open private integral_pair_integrable integrated_bilin_test from
  RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux in
private lemma joint_bilin_weak_limit
    {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure α} (F : α → V →L[ℝ] V →L[ℝ] ℝ)
    (hm : ∀ f h : α → V, AEStronglyMeasurable f μ → AEStronglyMeasurable h μ →
      AEStronglyMeasurable (fun x => F x (f x) (h x)) μ)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ x v w, |F x v w| ≤ N * ‖v‖ * ‖w‖)
    (hs : ∀ x v w, F x v w = F x w v) (hn : ∀ x v, 0 ≤ F x v v)
    (X : ℕ → Lp V 2 μ) (W : Lp V 2 μ)
    (hw : ∀ ℓ : Lp V 2 μ →L[ℝ] ℝ, Tendsto (fun n => ℓ (X n)) atTop (𝓝 (ℓ W)))
    (m : ℕ → ℝ) (m₀ L : ℝ) (hml : Tendsto m atTop (𝓝 m₀))
    (hL : ∀ n, m n + 2 * (∫ r, F r (X n r) (X n r) ∂μ) ≤ L) :
    m₀ + 2 * (∫ r, F r (W r) (W r) ∂μ) ≤ L := by
  have hi := integral_pair_integrable F hm hb
  have ht := hw (integrated_bilin_test F hm hb hN W)
  change Tendsto (fun n => ∫ r, F r (X n r) (W r) ∂μ) atTop
    (𝓝 (∫ r, F r (W r) (W r) ∂μ)) at ht
  have he (n : ℕ) : m n + 2 * (2 * (∫ r, F r (X n r) (W r) ∂μ) -
      (∫ r, F r (W r) (W r) ∂μ)) ≤ L := by
    have hpw (r : α) : 2 * F r (X n r) (W r) - F r (W r) (W r) ≤
        F r (X n r) (X n r) := by
      have hz := hn r (X n r - W r)
      simp only [map_sub, sub_apply] at hz
      rw [hs r (W r) (X n r)] at hz
      linarith only [hz]
    have hh := integral_mono (((hi (X n) W).const_mul 2).sub (hi W W)) (hi (X n) (X n)) hpw
    simp only [Pi.sub_apply] at hh
    rw [integral_sub ((hi (X n) W).const_mul 2) (hi W W), integral_const_mul] at hh
    linarith only [hh, hL n]
  have hl := hml.add (((ht.const_mul 2).sub_const
    (∫ r, F r (W r) (W r) ∂μ)).const_mul 2)
  have heq : m₀ + 2 * (2 * (∫ r, F r (W r) (W r) ∂μ) -
      (∫ r, F r (W r) (W r) ∂μ)) = m₀ + 2 * (∫ r, F r (W r) (W r) ∂μ) := by ring
  rw [heq] at hl
  exact le_of_tendsto hl (Eventually.of_forall he)

private lemma window_integral {T : ℝ} (t : Icc (0 : ℝ) T) (f : ℝ → ℝ) :
    (∫ r, if r ∈ Ioc (0 : ℝ) (t : ℝ) then f r else 0 ∂timeMeasure T) =
      ∫ r in (0 : ℝ)..(t : ℝ), f r := by
  classical
  have he : (fun r => if r ∈ Ioc (0 : ℝ) (t : ℝ) then f r else 0) =
      (Ioc (0 : ℝ) (t : ℝ)).indicator f := by
    ext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (t : ℝ) <;> simp [hr]
  rw [he]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le t.property.1]
  change (∫ r, f r ∂(volume.restrict (Icc (0 : ℝ) T)).restrict (Ioc 0 (t : ℝ))) = _
  rw [Measure.restrict_restrict_of_subset
    (show Ioc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) T from
      fun _ hr => ⟨hr.1.le, hr.2.trans t.property.2⟩)]

open private measurable_test_energy from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalQuotientSourceBudget in
omit [I.Boundaryless] in
private lemma global_test_energy (q : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 ≤ k x)
    (hk : Integrable k (riemannianVolumeMeasure I M q))
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :
    Integrable (fun x => k x * q.inner x (Z x) (Z x)) (riemannianVolumeMeasure I M q) := by
  apply hk.mono' ((k.contMDiff.continuous.measurable.mul
    (measurable_test_energy q Z hZ)).aestronglyMeasurable)
  filter_upwards [hunit] with x hx
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos x) (metric_inner_self_nonneg q x (Z x)))]
  exact (mul_le_mul_of_nonneg_left hx (hpos x)).trans_eq (mul_one _)

set_option maxHeartbeats 1200000 in
-- Instantiate the finite-domain budget and its joint weak limit on every time window.
open private weighted_bound weighted_continuous weighted_symm weighted_nonneg from
  RicciFlow.Analysis.Sobolev.VectorWeightedEnergyLimit in
open private pair_aestronglyMeasurable from
  RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux in
open private row_restrict from
  RicciFlow.Geometry.Flow.RicciFlow.NativeOpenUnitQuotientAction in
private theorem local_budget_weak_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (hV : IsCompact (closure (V : Set M)))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hcomp : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M))
    (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => χ x / k (c - t) x))
    (ha : ∀ (t : Icc (0 : ℝ) T) x, |χ x / k (c - t) x| ≤ A)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hVU : ∀ n, V ≤ U n) (hU : ∀ n, IsCompact (closure (U n : Set M)))
    (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1)
    (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] fun x : U n => k c (x : M))
    (s : ℕ → timeL2 (TensorH1Compl ((S.family.metric c).restrictOpen V) 1 0) T)
    (a : timeL2 (TensorH1Compl ((S.family.metric c).restrictOpen V) 1 0) T)
    (e : Icc (0 : ℝ) T → TensorL2 1 0 ((S.family.metric c).restrictOpen V))
    (ι : ℕ → ℕ) (hι : StrictMono ι) :
    let q := S.family.metric c
    let qV := q.restrictOpen V
    let pt := projIcc 0 T hT.le
    let R := (exists_unique_native_vector_open_L2_restriction q V).choose
    let EU := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
    let Mult := fun n =>
      (exists_unique_native_source_open_extension q (U n) Z hZ hunit).choose_spec.1.2.choose
    (∀ n, (fun r => TensorH1ComplToTensorL2 qV 1 0 (s n r)) =ᵐ[timeMeasure T]
      fun r => R (vectorL2Mul q (fun x => χ x / k (c - pt r) x)
        (hs (pt r)) A hA (ha (pt r)) (EU n ((F n).vectorL2 (Mult n (b n)) (pt r))))) →
    (∀ t : Icc (0 : ℝ) T,
      Tendsto (fun n => R (vectorL2Mul q (fun x => χ x / k (c - t) x)
        (hs t) A hA (ha t) (EU n ((F n).vectorL2 (Mult n (b n)) t))))
        atTop (𝓝 (e t))) →
    (∀ ℓ : timeL2 (TensorH1Compl qV 1 0) T →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (s (ι n))) atTop (𝓝 (ℓ a))) →
    compactSourceBudgetStatement S k hT V χ e
      (∫ x, k c x * q.inner x (Z x) (Z x) ∂riemannianVolumeMeasure I M q) a := by
  classical
  intro q qV pt R EU Mult hseq hval hweak
  unfold compactSourceBudgetStatement
  intro _qV _pt pr θ hθ hθnonneg hθle hnear
  obtain ⟨FV, Aφ, hAφ, haφ, hBudget⟩ := native_local_quotient_source_budget S hS k hk
    hpos hheat hT hKD V hV χ hχ hcomp hsupp θ hθ hθnonneg hθle hnear
  refine ⟨FV, Aφ, hAφ, haφ, ?_⟩
  intro g w hw EnergyForm physical mass
  have hweight : ContinuousOn (fun z : ℝ × V => w z.1 z.2)
      (Icc (c - T) c ×ˢ (univ : Set V)) := by
    have hkV : ContinuousOn (fun z : ℝ × V => k z.1 (z.2 : M))
        (Icc (c - T) c ×ˢ (univ : Set V)) :=
      hk.continuousOn.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hKD hp.1, mem_univ _⟩)
    exact (hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.mul hkV
  have hposw : ∀ r ∈ Icc (c - T) c, ∀ x : V, 0 ≤ w r x :=
    fun r hr x => mul_nonneg (hθnonneg x) (hpos r (hKD hr) x).le
  have hg := (isSolutionOn_restrictOpen S hS V).smoothMetric
  have hlim := vector_weighted_energy_weak_limit qV g FV.metricBound FV.connectionBound
    w hw Aφ hAφ (fun r hr x => haφ r hr x) hg hKD hweight hposw
  have hpr : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  have hi := (hlim pr hpr (timeMeasure T)).1 a
  have hn (r : ℝ) (v : TensorH1Compl qV 1 0) : 0 ≤ EnergyForm (pr r) v v :=
    weighted_nonneg qV g FV.metricBound FV.connectionBound w hw Aφ hAφ
      (fun r hr x => haφ r hr x) hposw (pr r) v
  have hFc := weighted_continuous qV g FV.metricBound FV.connectionBound
    w hw Aφ hAφ (fun r hr x => haφ r hr x) hg hKD hweight
  obtain ⟨N, hN, hNb⟩ := weighted_bound qV g FV.metricBound FV.connectionBound
    w hw Aφ hAφ (fun r hr x => haφ r hr x)
  have hm := pair_aestronglyMeasurable EnergyForm hFc pr hpr (timeMeasure T)
  have hkc (x : M) : 0 ≤ k c x := (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
  have hiZ := global_test_energy q (k c) hkc hki Z hZ hunit
  have hrow (n : ℕ) := (row_restrict q (fun x => k c x * q.inner x (Z x) (Z x))
    (fun x => mul_nonneg (hkc x) (metric_inner_self_nonneg q x (Z x))) hiZ (U n)).2
  refine ⟨hi.1, fun t => ?_⟩
  have hmass0 : 0 ≤ mass t :=
    vectorL2Mul_pairing_nonneg (g (c - t)) (w (c - t))
      (hw (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
      Aφ hAφ (fun x => haφ (c - t)
        ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x)
      (hposw (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) (physical t)
  refine ⟨hmass0, intervalIntegral.integral_nonneg_of_forall t.property.1
    (fun r => hn r (a r)), ?_⟩
  let ν := timeMeasure T
  let Win : ℝ → TensorH1Compl qV 1 0 →L[ℝ] TensorH1Compl qV 1 0 →L[ℝ] ℝ :=
    fun r => if r ∈ Ioc (0 : ℝ) (t : ℝ) then EnergyForm (pr r) else 0
  have hmWin : ∀ f h : ℝ → TensorH1Compl qV 1 0,
      AEStronglyMeasurable f ν → AEStronglyMeasurable h ν →
      AEStronglyMeasurable (fun r => Win r (f r) (h r)) ν := by
    intro f h hf hh
    have hm' := (hm f h hf hh).indicator (s := Ioc (0 : ℝ) (t : ℝ)) measurableSet_Ioc
    convert hm' using 1
    ext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (t : ℝ)
    · simp only [Win, ite_eq_left hr, indicator_of_mem hr]
    · simp only [Win, ite_eq_right hr, indicator_of_notMem hr, zero_apply]
  have hbWin (r : ℝ) (v z : TensorH1Compl qV 1 0) :
      |Win r v z| ≤ N * ‖v‖ * ‖z‖ := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (t : ℝ)
    · simpa only [Win, ite_eq_left hr] using hNb (pr r) v z
    · simp only [Win, ite_eq_right hr, zero_apply, abs_zero]
      positivity
  have hsWin (r : ℝ) (v z : TensorH1Compl qV 1 0) : Win r v z = Win r z v := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (t : ℝ)
    · simpa only [Win, ite_eq_left hr] using
        weighted_symm qV g FV.metricBound FV.connectionBound w hw Aφ hAφ
        (fun r hr x => haφ r hr x) (pr r) v z
    · simp only [Win, ite_eq_right hr, zero_apply]
  have hnWin (r : ℝ) (v : TensorH1Compl qV 1 0) : 0 ≤ Win r v v := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (t : ℝ)
    · simpa only [Win, ite_eq_left hr] using hn r v
    · simp only [Win, ite_eq_right hr, zero_apply, le_refl]
  have hWin (Y : timeL2 (TensorH1Compl qV 1 0) T) :
      (∫ r, Win r (Y r) (Y r) ∂ν) = ∫ r in (0 : ℝ)..(t : ℝ),
        EnergyForm (pr r) (Y r) (Y r) := by
    convert window_integral t (fun r => EnergyForm (pr r) (Y r) (Y r)) using 1
    apply integral_congr_ae
    filter_upwards [] with r
    by_cases hr : r ∈ Ioc (0 : ℝ) (t : ℝ)
    · simp only [Win, ite_eq_left hr]
    · simp only [Win, ite_eq_right hr, zero_apply]
  let Ht := vectorL2MetricEquiv qV (g (c - t))
    (FV.metricBound (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
  let Kt := vectorL2Mul (g (c - t)) (w (c - t))
    (hw (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
    Aφ hAφ (fun x => haφ (c - t)
      ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x)
  let v := fun n => R (vectorL2Mul q (fun x => χ x / k (c - t) x) (hs t) A hA (ha t)
    (EU (ι n) ((F (ι n)).vectorL2 (Mult (ι n) (b (ι n))) t)))
  let m := fun n => ⟪Kt (Ht (v n)), Ht (v n)⟫_ℝ
  have hvl : Tendsto v atTop (𝓝 (e t)) := (hval t).comp hι.tendsto_atTop
  have hhl := (Ht.continuous.tendsto (e t)).comp hvl
  have hml : Tendsto m atTop (𝓝 (mass t)) :=
    ((Kt.continuous.tendsto (Ht (e t))).comp hhl).inner hhl
  have hj := joint_bilin_weak_limit Win hmWin hN hbWin hsWin hnWin
    (fun n => s (ι n)) a hweak m (mass t)
    (∫ x, k c x * q.inner x (Z x) (Z x) ∂riemannianVolumeMeasure I M q) hml
  rw [hWin] at hj
  apply hj
  intro n
  rw [hWin]
  exact ((hBudget A hA hs ha (U (ι n)) (hVU (ι n)) (hU (ι n)) (F (ι n))
    Z hZ hunit (b (ι n)) (hb (ι n)) (s (ι n)) (hseq (ι n))).2 t).2.2.trans (hrow (ι n))

set_option maxHeartbeats 9600000 in
-- Instantiate the fixed canonical exhaustion and the joint mass/action limit.
open private weighted_time_image from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientH1 in
/-- The fixed canonical quotient retains joint endpoint and exact source-energy budgets. -/
theorem native_canonical_quotient_source_budget
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) :
    nativeCanonicalQuotientSourceBudgetContract S k hT ht := by
  classical
  unfold nativeCanonicalQuotientSourceBudgetContract
  intro q O _σO Test pt _pr hc V χ hχ hcomp hsupp qV ψ
  let J₀ := {t : ℝ | c - t ∈ D.regular}
  have hJ₀ : IsOpen J₀ := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  let φ := fun p : ℝ × M => χ p.2 / k (c - p.1) p.2
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hkJ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => k (c - p.1) p.2) (J₀ ×ˢ (univ : Set M)) :=
    hk.comp hm.contMDiffOn (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J₀ ×ˢ (univ : Set M)) :=
    (hχ.comp contMDiff_snd).contMDiffOn.div₀ hkJ
      (fun p hp => (hpos (c - p.1) hp.1 p.2).ne')
  have hsφ (t : ℝ) (_ht : t ∈ J₀) : tsupport (fun x => φ (t, x)) ⊆ tsupport χ := by
    dsimp only [φ]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : t ∈ J₀ :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨A, hA, hs, ha, _hP, _hPU, hres, B, hB, _hBu⟩ :=
    exists_native_vector_local_L2_weight_time q V.val hJ₀ φ hφ hcomp hsφ hT hreg
  obtain ⟨A₀, _B₀, hA₀, _hB₀, hs₀, ha₀, _hb₀, M₀, hM₀, hY⟩ :=
    native_uniform_local_quotient_time S hS k hk hpos hheat hT hKD
      V.val V.property χ hχ hcomp hsupp hki hkm
  refine ⟨A, hA, (fun t => (hs t).comp contMDiff_subtype_val),
    (fun t x => ha t x), M₀, hM₀, ?_⟩
  intro Z
  obtain ⟨W, hW, hseq⟩ := ht.choose_spec V Z
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M :=
    fun n => V.val ⊔ ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) := by
    change IsCompact (closure ((V.val : Set M) ∪ interior (K n)))
    rw [closure_union]
    exact V.property.union ((K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed))
  have hmU : Monotone U := fun _ _ h => sup_le_sup_left (interior_mono (K.subset h)) V.val
  have hcU : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, Or.inr (K.subset_interior_succ n hn)⟩
  have hVU (n : ℕ) : V.val ≤ U n := le_sup_left
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  obtain ⟨F₀, b₀, hb₀, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let F := fun n => F₀ ⟨U n, hU n⟩
  let b := fun n => b₀ ⟨U n, hU n⟩
  have hb (n) : b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb₀ ⟨U n, hU n⟩).1
  let R := (exists_unique_native_vector_open_L2_restriction q V.val).choose
  let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
    Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
  obtain ⟨v, hv, hvlim⟩ := hseq U hU hmU hcU F b hb
  have hy (n : ℕ) := hY (U n) (hVU n) (hU n) (F n) Z.val Z.property.1 Z.property.2 (b n) (hb n)
  let s : ℕ → timeL2 (TensorH1Compl qV 1 0) T := fun n => (hy n).choose
  have hsSpec (n : ℕ) := (hy n).choose_spec.1
  let j := TensorH1ComplToTensorL2 qV 1 0
  let J := j.compLpL 2 (timeMeasure T)
  have hsbound (n : ℕ) : ‖s n‖ ^ 2 ≤ M₀ := (hsSpec n).2
  let P₀ := fun r => vectorL2Mul q (fun x => χ x / k (c - pt r) x)
    (hs₀ (pt r)) A₀ hA₀ (ha₀ (pt r))
  let P := fun r => vectorL2Mul q (fun x => φ (pt r, x)) (hs (pt r)) A hA (ha (pt r))
  let PU := fun r => vectorL2Mul qV (ψ (pt r))
    ((hs (pt r)).comp contMDiff_subtype_val) A hA (fun x => ha (pt r) x)
  have hPweight (r : ℝ) : P₀ r = P r :=
    vectorL2Mul_bounds_independent q _ _ A₀ A hA₀ hA (ha₀ (pt r)) (ha (pt r))
  have hJs (n : ℕ) : J (s n) = B (v n) :=
    weighted_time_image T j R P₀ P PU B (s n) (v n)
      (fun r => L n ((F n).vectorL2 (Mult n (b n)) (pt r))) hPweight
      (fun r x => hres (pt r) x) (hsSpec n).1 (hv n) (hB.1 (v n))
  have hslim : Tendsto (fun n => J (s n)) atTop (𝓝 (B W)) := by
    exact (hB.2.2 v W hvlim).congr' (Eventually.of_forall fun n => (hJs n).symm)
  have hu : B W =ᵐ[timeMeasure T] fun r => PU r (hc.choose V Z (pt r)) := by
    exact (hB.1 W).trans (hW.mono fun r hr =>
      congrArg (fun z : TensorL2 1 0 qV => PU r z) hr)
  let e := fun t : Icc (0 : ℝ) T => vectorL2Mul qV (ψ t)
    ((hs t).comp contMDiff_subtype_val) A hA (fun x => ha t x) (hc.choose V Z t)
  have hval (t : Icc (0 : ℝ) T) :
      Tendsto (fun n => R (vectorL2Mul q (fun x => χ x / k (c - t) x)
        (hs₀ t) A₀ hA₀ (ha₀ t) (L n ((F n).vectorL2 (Mult n (b n)) t)))) atTop (𝓝 (e t)) := by
    have hl := hc.choose_spec.1 V Z U hU hmU hcU F b hb t
    have hh := ((vectorL2Mul qV (ψ t) ((hs t).comp contMDiff_subtype_val)
      A hA (fun x => ha t x)).continuous.tendsto (hc.choose V Z t)).comp hl
    apply hh.congr'
    filter_upwards [] with n
    have he := vectorL2Mul_bounds_independent q (fun x => χ x / k (c - t) x)
      (hs₀ t) A₀ A hA₀ hA (ha₀ t) (ha t)
    exact (hres t (L n ((F n).vectorL2 (Mult n (b n)) t))).symm.trans
      (congrArg (fun Q => R (Q (L n ((F n).vectorL2 (Mult n (b n)) t)))) he.symm)
  exact h1_weak_preimage qV T M₀ hM₀ s (B W)
    (fun r => PU r (hc.choose V Z (pt r))) hu hsbound hslim
    (compactSourceBudgetStatement S k hT V.val χ e
      (∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂riemannianVolumeMeasure I M q))
    fun a ι hι hweak =>
      local_budget_weak_limit S hS k hk hpos hheat hT hKD hki
        V.val V.property χ hχ hcomp hsupp A₀ hA₀ hs₀ ha₀ U hVU hU F
        Z.val Z.property.1 Z.property.2 b hb s a e ι hι
        (fun n => (hsSpec n).1) hval hweak

end DifferentialGeometry.PDE.RicciFlow
end
