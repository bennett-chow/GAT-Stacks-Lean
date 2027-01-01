/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCollar
import DifferentialGeometry.Geometry.Measure.ParametricLower

/-! # Uniform density on the regular part of an immersed projective piece -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- An immersed positive-dimensional piece of finite volume with
the same boundary equation. No lower volume bound is required. -/
def nativeDiscFinitePiece {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X]
    [T2Space X]
    (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (n : ℕ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℂ, N) ∞ S, letI : IsManifold 𝓘(ℂ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  letI : MeasurableSpace S := borel S
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j ∧
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) j x)) ∧
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, N) S, CanonicalKahlerPotential.IsKahler g →
      (∀ (γ : N → S) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p →
        let A := EuclideanSpace ℂ (Fin k)
        let G := j ∘ γ
        ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (G p) →
          (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
          ∀ u : N, let U := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p u
            g.inner (γ p) U U = ‖fderiv ℂ Z p u‖ ^ 2) →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, N) S g
      IsFiniteMeasure μ

/-- There is a common positive lower density on the smooth piece.
The radius threshold is allowed to depend on its center. -/
def nativeDiscMarkingFloorContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (S : Set X) (j : X → Y) (n : ℕ),
      (∀ x y, dist (j x) (j y) = dist x y) →
      nativeDiscFinitePiece (F := F) S j V n →
      let test := fun σ : Measure X => ∃ c : ℝ, 0 < c ∧
        ∀ y ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (2 * (n + 1)) ≤ σ.real (Metric.ball y r)
      nativeDiscFubiniPiece (F := F) test S j V n

open NormalCoordinates Metric
open private fubini_chart from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFubini
open private tangent_normalize from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent

section Charts

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
local notation "I₀" => 𝓘(ℝ, N)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace N S] [IsManifold 𝓘(ℝ, N) ∞ S]
private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private lemma floor_chart (g : SmoothRiemannianMetric I₀ S) (x : S) :
    ∃ (Ψ : PartialDiffeomorph I₀ I₀ N S ∞) (b : N), b ∈ Ψ.source ∧ Ψ b = x ∧
      ∀ v, pullbackMetricCoefficients g Ψ b v v = ‖v‖ ^ 2 := by
  let q := chartAt N x
  have hx : x ∈ q.source := mem_chart_source N x
  have hq := IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) x
  let p := q x
  have hp : p ∈ q.target := q.map_source hx
  have hf : ContMDiffOn I₀ I₀ ∞ q.symm q.target := contMDiffOn_symm_of_mem_maximalAtlas hq
  have hb : ContMDiffOn I₀ I₀ ∞ q q.source := contMDiffOn_of_mem_maximalAtlas hq
  have hd : q.MDifferentiable I₀ I₀ :=
    ⟨hb.mdifferentiableOn (by simp), hf.mdifferentiableOn (by simp)⟩
  let D := hd.symm.mfderiv hp
  let L : N ≃L[ℝ] N := (normalFrame g (q.symm p)).trans D.symm
  let Φ : PartialDiffeomorph I₀ I₀ N S ∞ :=
    { __ := q.symm
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hb }
  let Ψ := L.toDiffeomorph.toPartialDiffeomorph.trans Φ
  let b := L.symm p
  have he : L b = p := L.apply_symm_apply p
  have hm : b ∈ Ψ.source := ⟨mem_univ _, show L b ∈ q.target by rwa [he]⟩
  have hx' : Ψ b = x := (congrArg q.symm he).trans (q.left_inv hx)
  refine ⟨Ψ, b, hm, hx', ?_⟩
  intro v
  have hd' := (hf.contMDiffAt (q.open_target.mem_nhds (show L b ∈ q.target by rwa [he])))
    |>.mdifferentiableAt (by simp)
  have hdL : MDifferentiableAt I₀ I₀ L b := L.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp b hd' hdL
  rw [mfderiv_eq_fderiv, L.fderiv] at hcomp
  change g.inner (q.symm (L b)) (mfderiv I₀ I₀ (q.symm ∘ L) b v)
    (mfderiv I₀ I₀ (q.symm ∘ L) b v) = _
  rw [hcomp]
  change g.inner (q.symm (L b)) (mfderiv I₀ I₀ q.symm (L b) (L v))
    (mfderiv I₀ I₀ q.symm (L b) (L v)) = _
  rw [he]
  change g.inner _ (D (D.symm (normalFrame g (q.symm p) v)))
    (D (D.symm (normalFrame g (q.symm p) v))) = _
  rw [D.apply_symm_apply, normalFrame_normSq]

omit [FiniteDimensional ℝ N] in
private lemma floor_near (g : SmoothRiemannianMetric I₀ S)
    (Ψ : PartialDiffeomorph I₀ I₀ N S ∞) (b : N) (hb : b ∈ Ψ.source)
    (he : ∀ v, pullbackMetricCoefficients g Ψ b v v = ‖v‖ ^ 2) :
    ∀ᶠ z in 𝓝 b, z ∈ Ψ.source ∧ ∀ v,
      pullbackMetricCoefficients g Ψ z v v ∈ Icc (1 / 2 * ‖v‖ ^ 2) (2 * ‖v‖ ^ 2) := by
  let H := pullbackMetricCoefficients g Ψ
  have hc : ContinuousAt H b :=
    (contDiffOn_pullback_metric_coefficients g Ψ.open_source Ψ.contMDiffOn_toFun).continuousOn
      |>.continuousAt (Ψ.open_source.mem_nhds hb)
  have ht : ∀ᶠ z in 𝓝 b, ‖H z - H b‖ < 1 / 2 :=
    ((hc.sub continuousAt_const).norm.eventually
      (Iio_mem_nhds (by simp : ‖H b - H b‖ < (1 : ℝ) / 2)))
  filter_upwards [Ψ.open_source.mem_nhds hb, ht] with z hz ht'
  refine ⟨hz, ?_⟩
  intro v
  have hle : |H z v v - H b v v| ≤ 1 / 2 * ‖v‖ ^ 2 := by
    change |(H z - H b) v v| ≤ _
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (((H z - H b) v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (((H z - H b).le_opNorm v).trans (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)))
      (norm_nonneg _))
  change H z v v ∈ _
  rw [show H b v v = _ from he v] at hle
  constructor <;> linarith [(abs_le.mp hle).1, (abs_le.mp hle).2, sq_nonneg ‖v‖]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
variable [T2Space Y] [PreconnectedSpace Y]
local notation "I₁" => 𝓘(ℝ, F)

omit [FiniteDimensional ℝ N] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace in
private lemma floor_speed (h : SmoothRiemannianMetric I₁ Y)
    (f : N → Y) {U : Set N} (ho : IsOpen U) (hc : Convex ℝ U) (hf : ContMDiffOn I₀ I₁ 1 f U)
    {D : ℝ} (hD : 0 < D)
    (hb : ∀ z ∈ U, ∀ v, pullbackMetricCoefficients h f z v v ≤ D * ‖v‖ ^ 2) :
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional I₁
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ Real.sqrt D * dist x y := by
  intro _ _ x hx y hy
  let : RiemannianBundle (TangentSpace I₁ : Y → Type _) := ⟨h.toRiemannianMetric⟩
  have hs : ∀ z ∈ U, ∀ v : N, ‖mfderivWithin I₀ I₁ f U z v‖ₑ ≤
      ENNReal.ofReal (Real.sqrt D * ‖v‖) := by
    intro z hz v
    rw [mfderivWithin_of_isOpen ho hz, ← ofReal_norm, norm_eq_sqrt_real_inner]
    have hm := Real.sqrt_le_sqrt (hb z hz v)
    rw [Real.sqrt_mul hD.le, Real.sqrt_sq (norm_nonneg _)] at hm
    exact ENNReal.ofReal_le_ofReal hm
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Real.sqrt D * dist x y)).mp
  rw [← edist_dist]
  exact DifferentialGeometry.riemannianEDist_le_of_mfderivWithin_le hf
    (Subset.refl U) hs (hc.segment_subset hx hy)

variable [T2Space S] [SigmaCompactSpace S]

private theorem floor_volume (g : SmoothRiemannianMetric I₀ S)
    (h : SmoothRiemannianMetric I₁ Y) (J : S → Y) (hj : ContMDiff I₀ I₁ ∞ J)
    {C : ℝ} (hC : 0 < C)
    (hcomp : ∀ x : S, ∀ v : TangentSpace I₀ x,
      h.inner (J x) (mfderiv I₀ I₁ J x v) (mfderiv I₀ I₁ J x v) ≤ C * g.inner x v v)
    (hfin : IsFiniteMeasure (riemannianVolumeMeasure I₀ S g)) :
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional I₁
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    let μ := riemannianVolumeMeasure I₀ S g
    ∃ c : ℝ, 0 < c ∧ ∀ x, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c * r ^ Module.finrank ℝ N ≤ μ.real (J ⁻¹' ball (J x) r) := by
  intro _ _ μ
  let m := Module.finrank ℝ N
  let a := Real.sqrt ((1 / 2 : ℝ) ^ m)
  let B := Real.sqrt (C * 2)
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  let d := 1 / B
  have hd : 0 < d := one_div_pos.mpr hB
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  refine ⟨a * (volume (ball (0 : N) d)).toReal, mul_pos ha (ENNReal.toReal_pos
    (measure_ball_pos volume _ hd).ne' measure_ball_lt_top.ne), ?_⟩
  intro x
  obtain ⟨Ψ, b, hb, hx, he⟩ := floor_chart g x
  obtain ⟨ε, hε, hw⟩ := eventually_nhds_iff_ball.mp (floor_near g Ψ b hb he)
  let U := ball b ε
  have hsub : U ⊆ Ψ.source := fun z hz => (hw z hz).1
  have hf : ContMDiffOn I₀ I₁ 1 (J ∘ Ψ) U :=
    ((hj.comp_contMDiffOn Ψ.contMDiffOn_toFun).mono hsub).of_le (by simp)
  have hspeed : ∀ z ∈ U, ∀ v, pullbackMetricCoefficients h (J ∘ Ψ) z v v ≤ C * 2 * ‖v‖ ^ 2 := by
    intro z hz v
    have hΨ := (Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds (hsub hz)))
    have hchain := mfderiv_comp z ((hj _).mdifferentiableAt (by simp))
      (hΨ.mdifferentiableAt (by simp))
    rw [pullbackMetricCoefficients_apply, hchain, mul_assoc]
    exact (hcomp _ _).trans (mul_le_mul_of_nonneg_left ((hw z hz).2 v).2 hC.le)
  have hdist := floor_speed h (J ∘ Ψ) isOpen_ball (convex_ball b ε)
    hf (by positivity : 0 < C * 2) hspeed
  let Φ : PartialDiffeomorph I₀ I₀ N S 1 :=
    { __ := Ψ.toOpenPartialHomeomorph
      contMDiffOn_toFun := Ψ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := Ψ.contMDiffOn_invFun.of_le (by simp) }
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hε hd))] with r hr hr'
  have hr₀ : 0 < r := hr
  let V := ball b (r * d)
  have hVU : V ⊆ U := ball_subset_ball ((lt_div_iff₀ hd).mp hr').le
  have hl : ENNReal.ofReal a * volume V ≤ μ (J ⁻¹' ball (J x) r) := by
    have hvol :=
      DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_ge_of_inner_half
        g Φ (B := V) measurableSet_ball (hVU.trans hsub) (fun z hz v => ((hw z (hVU hz)).2 v).1)
    refine hvol.trans (measure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    have hl' : dist (J (Ψ z)) (J (Ψ b)) ≤ B * dist z b :=
      hdist z (hVU hz) b (mem_ball_self hε)
    rw [hx] at hl'
    refine mem_ball.mpr (hl'.trans_lt ?_)
    exact (mul_lt_mul_of_pos_left (mem_ball.mp hz) hB).trans_eq (by unfold d; field_simp)
  have ht := ENNReal.toReal_mono (measure_ne_top μ _) hl
  unfold V at ht
  rw [Measure.addHaar_ball_mul_of_pos volume _ hr₀, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (pow_nonneg hr₀.le _)] at ht
  refine le_trans ?_ ht
  exact le_of_eq (by ring)

end Charts

/-- Normalize the chart at the center, then shrink its domain before
mapping the measured ball into the fixed ambient resolution. -/
theorem native_disc_marking_floor : nativeDiscMarkingFloorContract := by
  intro F _ _ _ Y _ _ _ _ _ _ h k V hv hw _ _ X _ _ _ S j n hiso hp test
  obtain ⟨A, H, K, hj, d, P, hP, hd, hb, hi, hf⟩ := hp
  refine ⟨A, H, K, hj, d, P, hP, hd, hb, hi, ?_⟩
  intro g hg hval μ
  have hfin : IsFiniteMeasure μ := hf g hg hval
  refine ⟨hfin, ?_⟩
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let J : S → Y := j ∘ Subtype.val
  have hj' := SchwarzPotential.contMDiff_real_of_complex hj
  obtain ⟨hZ, C, hC, hcmp, _⟩ := native_disc_marking_comparison.{_, _, 0} h V hv hw
  have hbound : ∀ x : S, ∀ v : TangentSpace 𝓘(ℝ, N) x,
      h.inner (J x) (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) J x v) (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) J x v) ≤
      C * g.inner x v v := by
    intro x
    obtain ⟨γ, p, hγ, rfl, hbij⟩ := fubini_chart (E := N) x
    let G := J ∘ γ
    have hG : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p :=
      ((hj _).comp p hγ).of_le (by simp)
    obtain ⟨Z, hz, hloc⟩ := hZ (G p)
    have hcomp : ContDiffAt ℂ 2 (Z ∘ G) p :=
      contMDiffAt_iff_contDiffAt.mp ((hz.of_le (by simp)).comp p hG)
    obtain ⟨Q, hQ, hQp, hl, _⟩ := tangent_normalize (V ∘ G) (Z ∘ G) p
      (hv _) hcomp (hG.continuousAt.eventually hloc)
    have ht := hcmp G p Q hG hQ ((congrArg norm hQp).trans (hv _))
      (hl.mono fun _ h' => h'.1)
    have hr := mdifferentiableAt_real_of_complex (hγ.mdifferentiableAt (by simp))
    have hchain := mfderiv_comp p ((hj' _).mdifferentiableAt (by simp)) hr
    intro v
    obtain ⟨u, rfl⟩ := hbij.2 v
    let w : N := u
    have hle := ht w
    have heq : mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p w =
        mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) J (γ p) (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p u) :=
      DFunLike.congr_fun hchain u
    rw [pullbackMetricCoefficients_apply, heq] at hle
    exact hle.trans_eq (congrArg (C * ·) (hval γ p hγ Q hQ hQp hl u).symm)
  let : MeasurableSpace S := borel S
  obtain ⟨c, hc, hall⟩ := floor_volume g h J hj' hC hbound hfin
  refine ⟨c, hc, ?_⟩
  intro y hy
  let x : S := ⟨y, hy⟩
  filter_upwards [hall x] with r hr
  have hset : J ⁻¹' ball (J x) r = Subtype.val ⁻¹' ball y r := by
    ext z
    change dist (j z.val) (j y) < r ↔ dist z.val y < r
    rw [hiso]
  let : BorelSpace S := ⟨rfl⟩
  rw [Measure.real, Measure.map_apply continuous_subtype_val.measurable measurableSet_ball, ← hset]
  simpa only [N, finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin,
    Measure.real] using hr

end DifferentialGeometry.PDE.RicciFlow
end
