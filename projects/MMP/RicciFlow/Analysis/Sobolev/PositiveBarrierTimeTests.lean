/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1PositiveBarrier
import RicciFlow.Analysis.Sobolev.ScalarH1NormalContraction
import RicciFlow.Analysis.Sobolev.WeightSpatialRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenQuotientAction
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import DifferentialGeometry.Topology.SigmaCompactOpen
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier

/-! # Time admission of native positive-barrier excess tests -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma slice_smooth {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, x)) := by
  intro x
  exact ((hf (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
private lemma metricPairing_continuousOn {P : Type*} [TopologicalSpace P]
    (g : SmoothRiemannianMetric I M) {b : P → M} (hb : Continuous b) {s : Set P}
    {v w : ∀ z, TangentSpace I (b z)}
    (hv : ContinuousOn (fun z => (⟨b z, v z⟩ : TangentBundle I M)) s)
    (hw : ContinuousOn (fun z => (⟨b z, w z⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun z => g.inner (b z) (v z) (w z)) s := by
  have hm := (g.contMDiff.continuous.comp hb).continuousOn (s := s)
  have ht := ContinuousOn.clm_bundle_apply₂
    (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := b) hm hv hw
  exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn ht

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gradNorm_continuousOn (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M))) :
    ContinuousOn (fun p : ℝ × M => Real.sqrt
      (g.inner p.2 (gradFun g (fun x => f (p.1, x)) p.2)
        (gradFun g (fun x => f (p.1, x)) p.2))) (J ×ˢ (univ : Set M)) := by
  have hg := (contMDiffOn_spatialGradient g hJ hf).continuousOn
  exact (metricPairing_continuousOn g continuous_snd hg hg).sqrt

private lemma mul_ae (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    scalarH1ToL2 g (scalarH1Mul g φ hφ A B hA hB ha hb a) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => φ x * scalarH1ToL2 g a x) := by
  obtain ⟨h, he⟩ := scalarH1Mul_scalar g φ hφ A B hA hB ha hb a
  rw [he]
  exact h.coeFn_toLp

private lemma scaled_excess (p t : ℝ) (hp : 0 < p) :
    p * max (t - 1) 0 = max (p * t - p) 0 := by
  by_cases ht : 1 ≤ t
  · rw [max_eq_left (sub_nonneg.mpr ht), max_eq_left (by nlinarith : 0 ≤ p * t - p)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),
      max_eq_right (by nlinarith : p * t - p ≤ 0), mul_zero]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma restricted_gradient (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : U) :
    gradFun (g.restrictOpen U) (fun y : U => f y) x = gradFun g f (x : M) := by
  have hh := gradFun_restrictOpen g U f x (hf.mdifferentiable (by simp)).mdifferentiableAt
  rw [mfderiv_subtype_val_apply] at hh
  exact hh


private lemma excess_norm_bound (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < φ x)
    (A B Ai Bi : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hai : ∀ x, |(φ x)⁻¹| ≤ Ai)
    (hbi : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => (φ y)⁻¹) x)
      (gradFun g (fun y => (φ y)⁻¹) x)) ≤ Bi)
    (v w : TensorH1Compl g 0 0)
    (hw : scalarH1ToL2 g w =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g v x - φ x) 0)) :
    ‖w‖ ^ 2 ≤ (2 * (A ^ 2 + B ^ 2)) * (2 * (Ai ^ 2 + Bi ^ 2)) * ‖v‖ ^ 2 := by
  let hi := φ.contMDiff.inv₀ (fun x => (hpos x).ne')
  let Li := scalarH1Mul g (fun x => (φ x)⁻¹) hi Ai Bi hAi hBi hai hbi
  let L := scalarH1Mul g φ φ.contMDiff A B hA hB ha hb
  let F : ℝ → ℝ := fun t => max (t - 1) 0
  have hshift : LipschitzWith 1 (fun t : ℝ => t - 1) := LipschitzWith.of_dist_le_mul
    (fun x y => by simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl])
  have hF : LipschitzWith 1 F := hshift.max_const 0
  have hF0 : F 0 = 0 := by norm_num [F]
  let e := scalarH1NormalContraction g F hF hF0 (Li v)
  obtain ⟨hp, he, _, _, _, _, _, hn, _⟩ :=
    scalarH1NormalContraction_spec g F hF hF0 (Li v)
  have he' : scalarH1ToL2 g e =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => F (scalarH1ToL2 g (Li v) x)) := by
    rw [he]; exact hp.coeFn_toLp
  have heq : w = L e := by
    apply scalarH1ToL2_injective g
    apply Lp.ext
    filter_upwards [hw, mul_ae g φ φ.contMDiff A B hA hB ha hb e,
      he', mul_ae g (fun x => (φ x)⁻¹) hi Ai Bi hAi hBi hai hbi v]
      with x hx hl he hi'
    rw [hl, he, hi']
    change _ = φ x * max ((φ x)⁻¹ * scalarH1ToL2 g v x - 1) 0
    rw [scaled_excess _ _ (hpos x), ← mul_assoc, mul_inv_cancel₀ (hpos x).ne', one_mul]
    exact hx
  rw [heq]
  have hn2 : ‖e‖ ^ 2 ≤ ‖Li v‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  calc
    ‖L e‖ ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * ‖e‖ ^ 2 :=
      scalarH1Mul_norm_sq_le g φ φ.contMDiff A B hA hB ha hb e
    _ ≤ (2 * (A ^ 2 + B ^ 2)) * (2 * (Ai ^ 2 + Bi ^ 2)) * ‖v‖ ^ 2 := by
      have hh := scalarH1Mul_norm_sq_le g (fun x => (φ x)⁻¹) hi Ai Bi hAi hBi hai hbi v
      exact (mul_le_mul_of_nonneg_left (hn2.trans hh) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
private lemma compact_time_value_bound {J : Set ℝ} {f : ℝ × M → ℝ}
    (hf : ContinuousOn f (J ×ˢ (univ : Set M))) {K : Set M} (hK : IsCompact K)
    {a b : ℝ} (hab : Icc a b ⊆ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : Icc a b) x, x ∈ K → |f (t, x)| ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hf.mono (prod_mono hab (subset_univ K)))
  refine ⟨max A 0, le_max_right _ _, fun t x hx => ?_⟩
  exact (show |f (t, x)| ≤ A from by
    simpa only [Real.norm_eq_abs] using hA (t, x) ⟨t.property, hx⟩).trans (le_max_left _ _)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma compact_time_gradient_bound (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {a b : ℝ} (hab : Icc a b ⊆ J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Icc a b) (x : U),
      Real.sqrt ((g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) (fun y : U => f (t, (y : M))) x)
        (gradFun (g.restrictOpen U) (fun y : U => f (t, (y : M))) x)) ≤ B := by
  obtain ⟨B, hB, hb⟩ := compact_time_value_bound (gradNorm_continuousOn g hJ hf) hK hab
  refine ⟨B, hB, fun t x => ?_⟩
  change Real.sqrt (g.inner (x : M) _ _) ≤ B
  rw [restricted_gradient g U _ (slice_smooth hJ hf (hab t.property)) x]
  exact (le_abs_self _).trans (hb t x (hUK x.property))

private lemma finite_open_volume (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] :
    IsFiniteMeasure (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M g).restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hm := map_riemannianVolumeMeasure_restrictOpen g U
  let : IsFiniteMeasure (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := hm.symm ▸ inferInstance
  exact Measure.isFiniteMeasure_of_map continuous_subtype_val.measurable.aemeasurable

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
private lemma barrier_bounded_continuous {J : Set ℝ} (hJ : IsOpen J)
    {f : ℝ × M → ℝ} (hf : ContinuousOn f (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {a b : ℝ} (hab : Icc a b ⊆ J)
    (A : ℝ) (ha : ∀ (t : Icc a b) x, x ∈ K → |f (t, x)| ≤ A) :
    ∃ B : Icc a b → BoundedContinuousFunction U ℝ,
      Continuous B ∧ ∀ t x, B t x = f (t, (x : M)) := by
  have hs (t : Icc a b) : Continuous (fun x : U => f (t, (x : M))) := by
    exact hf.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun x => ⟨hab t.property, mem_univ _⟩)
  let B : Icc a b → BoundedContinuousFunction U ℝ := fun t =>
    BoundedContinuousFunction.mkOfBound ⟨_, hs t⟩ (2 * A) (fun x y => by
      change |f (t, (x : M)) - f (t, (y : M))| ≤ 2 * A
      exact (abs_sub _ _).trans (by linarith [ha t x (hUK x.property), ha t y (hUK y.property)]))
  refine ⟨B, ?_, fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ r in 𝓝 (t : ℝ), ∀ x ∈ K, |f (r, x) - f (t, x)| < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hn := (hJ.prod isOpen_univ).mem_nhds (show ((t : ℝ), x) ∈ J ×ˢ univ from
      ⟨hab t.property, trivial⟩)
    have hd : ContinuousAt (fun p : ℝ × M => |f p - f (t, p.2)|) ((t : ℝ), x) := by
      have hslice : Continuous (fun y : M => f (t, y)) :=
        hf.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y => ⟨hab t.property, mem_univ y⟩)
      exact (((hf _ ⟨hab t.property, trivial⟩).continuousAt hn).sub
        (hslice.comp continuous_snd).continuousAt).abs
    exact hd.eventually (gt_mem_nhds (by simpa using half_pos hε))
  have het := continuous_subtype_val.continuousAt.tendsto.eventually he
  filter_upwards [het] with r hr
  exact ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).mpr
    (fun x => by change |f (r, (x : M)) - f (t, (x : M))| ≤ ε / 2
                 exact (hr x (hUK x.property)).le)).trans_lt
      (half_lt_self hε)

theorem exists_precompact_positive_barrier_time_tests
    (g : SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ J, ∀ x, 0 < φ (t, x))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {a b : ℝ} (hab : Icc a b ⊆ J) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := g.restrictOpen U
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : Icc a b × TensorH1Compl q 0 0 → TensorH1Compl q 0 0,
      @Measurable _ _ (borel _) (borel _) F ∧
      Continuous (fun p => scalarH1ToL2 q (F p)) ∧
      (∀ (t : Icc a b) (v : TensorH1Compl q 0 0),
        (scalarH1ToL2 q (F (t, v)) =ᵐ[riemannianVolumeMeasure I U q]
          (fun x => max (scalarH1ToL2 q v x - φ (t, (x : M))) 0)) ∧
        ((fun x => (scalarGlobalGradient q (F (t, v)) x : E))
          =ᵐ[riemannianVolumeMeasure I U q]
          (fun x => if φ (t, (x : M)) < scalarH1ToL2 q v x
            then (scalarGlobalGradient q v x -
              gradFun q (fun y : U => φ (t, (y : M))) x : E) else 0)) ∧
        ‖F (t, v)‖ ^ 2 ≤ C * ‖v‖ ^ 2 ∧
        ∀ w : TensorH1Compl q 0 0,
          (scalarH1ToL2 q w =ᵐ[riemannianVolumeMeasure I U q]
            (fun x => max (scalarH1ToL2 q v x - φ (t, (x : M))) 0)) → w = F (t, v)) ∧
      ∀ (μ : Measure ℝ) (τ : ℝ → Icc a b), Measurable τ →
        ∀ v : ℝ → TensorH1Compl q 0 0, MemLp v 2 μ →
          MemLp (fun r => F (τ r, v r)) 2 μ := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q
  let : IsFiniteMeasure (riemannianVolumeMeasure I U q) := finite_open_volume g hK U hUK
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  have hi := hφ.inv₀ (fun p hp => (hpos p.1 hp.1 p.2).ne')
  have hs (t : Icc a b) := slice_smooth hJ hφ (hab t.property)
  let ψ : Icc a b → C^∞⟮I, U; ℝ⟯ := fun t =>
    ⟨fun x : U => φ (t, (x : M)), (hs t).comp contMDiff_subtype_val⟩
  obtain ⟨A, hA, ha⟩ := compact_time_value_bound hφ.continuousOn hK hab
  obtain ⟨Ai, hAi, hai⟩ := compact_time_value_bound hi.continuousOn hK hab
  obtain ⟨B, hB, hb⟩ := compact_time_gradient_bound g hJ hφ hK U hUK hab
  obtain ⟨Bi, hBi, hbi⟩ := compact_time_gradient_bound g hJ hi hK U hUK hab
  have hex (t : Icc a b) (v : TensorH1Compl q 0 0) :=
    (exists_unique_scalarH1_positive_barrier_excess q (ψ t)
      (fun x => hpos t (hab t.property) x) A B Ai Bi hA hB hAi hBi
      (fun x => ha t x (hUK x.property)) (hb t)
      (fun x => hai t x (hUK x.property)) (hbi t) v).exists
  choose F hF using hex
  let D : Icc a b × TensorH1Compl q 0 0 → TensorH1Compl q 0 0 := fun p => F p.1 p.2
  let C := (2 * (A ^ 2 + B ^ 2)) * (2 * (Ai ^ 2 + Bi ^ 2))
  have hnorm (t : Icc a b) (v : TensorH1Compl q 0 0) : ‖D (t, v)‖ ^ 2 ≤ C * ‖v‖ ^ 2 :=
    excess_norm_bound q (ψ t) (fun x => hpos t (hab t.property) x)
      A B Ai Bi hA hB hAi hBi (fun x => ha t x (hUK x.property)) (hb t)
      (fun x => hai t x (hUK x.property)) (hbi t) v (F t v) (hF t v).1
  obtain ⟨β, hβ, hβval⟩ := barrier_bounded_continuous hJ hφ.continuousOn hK U hUK hab A ha
  let μq := riemannianVolumeMeasure I U q
  let β₂ : Icc a b → Lp ℝ 2 μq := fun t => BoundedContinuousFunction.toLp 2 μq ℝ (β t)
  have hβ₂ : Continuous β₂ := (BoundedContinuousFunction.toLp 2 μq ℝ).continuous.comp hβ
  have he (p : Icc a b × TensorH1Compl q 0 0) :
      scalarH1ToL2 q (D p) = Lp.posPart (scalarH1ToL2 q p.2 - β₂ p.1) := by
    apply Lp.ext
    filter_upwards [(hF p.1 p.2).1, Lp.coeFn_posPart (scalarH1ToL2 q p.2 - β₂ p.1),
      Lp.coeFn_sub (scalarH1ToL2 q p.2) (β₂ p.1),
      BoundedContinuousFunction.coeFn_toLp 2 μq ℝ (β p.1)] with x hf hp hd hβx
    rw [hp, hd]
    change _ = max (scalarH1ToL2 q p.2 x - β₂ p.1 x) 0
    change β₂ p.1 x = _ at hβx
    rw [hβx, hβval]
    exact hf
  have hcont : Continuous (fun p => scalarH1ToL2 q (D p)) := by
    simp_rw [he]
    exact Lp.continuous_posPart.comp
      (((scalarH1ToL2 q).continuous.comp continuous_snd).sub (hβ₂.comp continuous_fst))
  have hmeas : @Measurable _ _ (borel _) (borel _) D := by
    apply ((scalarH1ToL2 q).continuous.measurableEmbedding
      (scalarH1ToL2_injective q)).measurable_comp_iff.mp
    exact hcont.measurable.mono prod_le_borel_prod le_rfl
  refine ⟨C, by positivity, D, hmeas, hcont, ?_, ?_⟩
  · intro t v
    refine ⟨(hF t v).1, (hF t v).2, hnorm t v, ?_⟩
    intro w hw
    exact scalarH1ToL2_injective q (Lp.ext (hw.trans (hF t v).1.symm))
  · intro μ τ hτ v hv
    have hm : Measurable D := hmeas.mono OpensMeasurableSpace.borel_le le_rfl
    have hinput := hτ.aemeasurable.prodMk hv.aestronglyMeasurable.aemeasurable
    have hd : AEStronglyMeasurable (fun r => D (τ r, v r)) μ :=
      (hm.comp_aemeasurable hinput).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hd).mpr
    apply ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul C |>.mono'
      (hd.norm.pow 2)
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hnorm (τ r) (v r)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
