/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRadial

/-! # Uniform smooth projective cutoffs on the original resolution -/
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

/-- On every sufficiently small metric ball choose an affine lift
controlling distances, projective separation and the differential of
every admitted holomorphic probe with a prescribed metric bound. -/
def nativeDiscAffineCollar {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [PreconnectedSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)) : Prop :=
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let A := EuclideanSpace ℂ (Fin k)
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ o : Y, ∃ W : Y → A, ∀ x ∈ Metric.ball o t,
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ W x ∧
      dist x o ≤ K * dist (W x) (W o) ∧
      dist (W x) (W o) ^ 2 ≤ K * (1 - ‖inner ℂ (V o) (V x)‖ ^ 2) ∧
      ∀ d : ℕ, let N := EuclideanSpace ℂ (Fin d)
      ∀ (G : N → Y) (p v : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
        G p = x → pullbackMetricCoefficients h G p v v ≤ C → ‖fderiv ℂ (W ∘ G) p v‖ ≤ K

/-- Construct the radial cutoffs using only immersed projective
coordinates and the smooth reference metric. -/
def nativeDiscMarkingCollarContract : Prop :=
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
    nativeDiscAffineCollar h V ∧ nativeDiscRadialCutoff h V

open private ray_deficit ray_apply rayOperator from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRays
open private affine_relation from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingComparison
open Metric

section Charts

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

private lemma collar_projection (L : A →L[ℂ] ℂ) (u s v w : A)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hu : L u = 1) (hs : L s = 1)
    (hv' : ∃ r : ℂ, v = r • u) (hw' : ∃ r : ℂ, w = r • s)
    {B : ℝ} (huB : ‖u‖ ≤ B) (hsB : ‖s‖ ≤ B) :
    dist u s ^ 2 ≤ (B * (1 + ‖L‖ * B)) ^ 2 * (1 - ‖inner ℂ w v‖ ^ 2) := by
  have h₁ := affine_relation L v u v hv hu hv' ⟨1, (one_smul ℂ _).symm⟩
  have h₂ := affine_relation L w s w hw hs hw' ⟨1, (one_smul ℂ _).symm⟩
  have hr : ‖L w‖ * ‖s‖ = 1 :=
    (norm_smul _ _).symm.trans ((congrArg norm h₂.symm).trans hw)
  let d := w - inner ℂ v w • v
  have he : L w • (s - u) = d - L d • u := by
    have hsub : v - L v • u = 0 := sub_eq_zero.mpr h₁
    unfold d
    rw [map_sub, map_smul, smul_eq_mul, smul_sub, sub_smul, ← smul_smul, ← h₂, ← h₁]
    abel
  have hbound := norm_sub_le d (L d • u)
  rw [← he, norm_smul, norm_smul] at hbound
  have hd : ‖L w‖ * ‖s - u‖ ≤ (1 + ‖L‖ * B) * ‖d‖ := by
    have hle := mul_le_mul (L.le_opNorm d) huB (norm_nonneg _) (by positivity)
    linarith only [hle, hbound]
  have hpos := (norm_nonneg u).trans huB
  have hle : ‖s - u‖ ≤ B * (1 + ‖L‖ * B) * ‖d‖ := by
    calc
      _ = ‖s‖ * (‖L w‖ * ‖s - u‖) := by rw [← mul_assoc, mul_comm ‖s‖, hr, one_mul]
      _ ≤ B * ((1 + ‖L‖ * B) * ‖d‖) := mul_le_mul hsB hd (by positivity) hpos
      _ = _ := (mul_assoc _ _ _).symm
  have hw₀ : rayOperator w w = w := by simp [ray_apply, inner_self_eq_norm_sq_to_K, hw]
  rw [dist_comm, dist_eq_norm, ray_deficit v w hv hw, _root_.sub_apply, hw₀, ray_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma collar_hessian (f : A → ℝ) (hf : ContDiff ℝ ∞ f) [FiniteDimensional ℂ A] :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖x‖ ≤ 1 → ∀ v, |nativeDiscLevi f x v| ≤ B * ‖v‖ ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ f)
  have hc : Continuous H :=
    ((hf.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0) (by decide)).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : A) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro x hx v
  have hn : ‖H x‖ ≤ |C| + 1 :=
    (hC x (by simpa using hx)).trans ((le_abs_self _).trans (lt_add_one _).le)
  have hb (u : A) : |H x u u| ≤ (|C| + 1) * ‖u‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact ((H x u).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (((H x).le_opNorm u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _))
  have h₁ := hb (Complex.I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h₁
  change |(H x v v + H x (Complex.I • v) (Complex.I • v)) / 2| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [abs_add_le (H x v v) (H x (Complex.I • v) (Complex.I • v)), hb v, h₁]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
variable [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private theorem collar_extend (W : Y → A) (p : Y)
    (hw : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ W x) :
    ∃ U : Y → A, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ U ∧ W =ᶠ[𝓝 p] U := by
  obtain ⟨s, hs, ho, hp⟩ := mem_nhds_iff.mp hw
  obtain ⟨a, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, F) ho.isClosed_compl (isClosed_singleton (x := p))
    (disjoint_left.mpr fun _ hx hy => hx (singleton_subset_iff.mpr hp hy)) (n := ⊤)
  refine ⟨fun x => a x • W x, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · have hsm : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ W x := hs hx
      apply (a.contMDiff x).smul
      rw [contMDiffAt_iff] at hsm ⊢
      refine ⟨hsm.1, ?_⟩
      simpa only [mfld_simps] using hsm.2.restrict_scalars ℝ
    apply (contMDiffAt_const (c := (0 : A))).congr_of_eventuallyEq
    filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ sᶜ from hx))] with z hz
    rw [hz, zero_smul]
  filter_upwards [h₁.filter_mono (nhds_le_nhdsSet (mem_singleton p))] with x hx
  rw [hx, one_smul]

private theorem collar_probe (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (W : Y → A) (hw : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ W) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℕ, let N := EuclideanSpace ℂ (Fin d)
      ∀ (G : N → Y) (p v : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ W (G p) →
        pullbackMetricCoefficients h G p v v ≤ C → ‖fderiv ℂ (W ∘ G) p v‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_metric_mfderiv_bound h (hw.of_le (by simp))
  refine ⟨(B : ℝ) * Real.sqrt C, by positivity, ?_⟩
  intro d N G p v hG hw' hC
  have hd := mdifferentiableAt_real_of_complex (hG.mdifferentiableAt (by decide))
  have he := mfderiv_comp p ((hw _).mdifferentiableAt (by simp)) hd
  have hc := contMDiffAt_iff_contDiffAt.mp ((hw'.of_le (by simp)).comp p hG)
  rw [mfderiv_eq_fderiv, (hc.differentiableAt (by decide)).fderiv_restrictScalars ℝ] at he
  have hh : fderiv ℂ (W ∘ G) p v =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, A) W (G p) (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p v) : A) :=
    DFunLike.congr_fun he v
  rw [hh]
  exact (hB _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC) B.coe_nonneg)

end Charts

private theorem collar_uniform :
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
    nativeDiscAffineCollar h V := by
  intro F _ _ _ Y _ _ _ _ _ _ h k V hv hw
  unfold nativeDiscAffineCollar
  intro _ _ A C hC
  let R := fun (K t : ℝ) (o : Y) => ∃ W : Y → A, ∀ x ∈ ball o t,
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ W x ∧
    dist x o ≤ K * dist (W x) (W o) ∧
    dist (W x) (W o) ^ 2 ≤ K * (1 - ‖inner ℂ (V o) (V x)‖ ^ 2) ∧
    ∀ d : ℕ, let N := EuclideanSpace ℂ (Fin d)
    ∀ (G : N → Y) (p v : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
      G p = x → pullbackMetricCoefficients h G p v v ≤ C → ‖fderiv ℂ (W ∘ G) p v‖ ≤ K
  have hmono {K K' t : ℝ} {o : Y} (hle : K ≤ K') (hr : R K t o) : R K' t o := by
    obtain ⟨W, hW⟩ := hr
    refine ⟨W, ?_⟩
    intro x hx
    obtain ⟨ha, hb, hd, he⟩ := hW x hx
    have hn : 0 ≤ 1 - ‖inner ℂ (V o) (V x)‖ ^ 2 := by
      rw [ray_deficit _ _ (hv x) (hv o)]
      exact sq_nonneg _
    exact ⟨ha, hb.trans (mul_le_mul_of_nonneg_right hle dist_nonneg),
      hd.trans (mul_le_mul_of_nonneg_right hle hn),
      fun d G p v hG hp hh => (he d G p v hG hp hh).trans hle⟩
  let P := fun s : Set Y => ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ o ∈ s, R K t o
  suffices hall : P univ by
    obtain ⟨K, hK, hr⟩ := hall
    exact ⟨K, hK, hr.mono fun _ ht o => ht o (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := P) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s u hsu ⟨K, hK, hr⟩
    exact ⟨K, hK, hr.mono fun _ ht o ho => ht o (hsu ho)⟩
  · rintro s u ⟨J, hJ, hs⟩ ⟨K, hK, hu⟩
    refine ⟨max J K, hJ.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hs, hu] with t ht ht'
    rintro o (ho | ho)
    · exact hmono (le_max_left _ _) (ht o ho)
    exact hmono (le_max_right _ _) (ht' o ho)
  intro y _
  let q := chartAt F y
  have hq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) y
  have hy : y ∈ q.source := mem_chart_source F y
  obtain ⟨W, L, ha, hi, he⟩ := hw y
  obtain ⟨s, hs, D, hD, hinv⟩ := native_disc_marking_inverse h q y W hq hy ha.contDiffAt hi
  have hsm : ∀ᶠ x in 𝓝 y, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ (W ∘ q) x := by
    filter_upwards [q.open_source.mem_nhds hy,
      (q.continuousAt hy).eventually ha.eventually_analyticAt] with x hx hx'
    exact hx'.contDiffAt.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hq hx)
  obtain ⟨U, hU, hu⟩ := collar_extend (W ∘ q) y hsm
  obtain ⟨J, hJ, hprobe⟩ := collar_probe h U hU C
  let B := ‖W (q y)‖ + 1
  have hb : ∀ᶠ x in 𝓝 y, ‖W (q x)‖ < B :=
    (ha.continuousAt.comp (q.continuousAt hy)).norm.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hsub⟩ := eventually_nhds_iff_ball.mp
    (Filter.Eventually.and hs (he.and (hb.and (hsm.and hu.eventually_nhds))))
  let E₀ := (B * (1 + ‖L‖ * B)) ^ 2
  let K := 1 + D + E₀ + J
  have hE : 0 ≤ E₀ := sq_nonneg _
  refine ⟨ball y (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
    K, by unfold K; positivity, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))] with t ht
  intro o ho
  have ho' := hsub o (mem_ball.mpr ((mem_ball.mp ho).trans (half_lt_self hr)))
  refine ⟨U, ?_⟩
  intro x hx
  have hx' : x ∈ ball y r := mem_ball.mpr (by
    have ht' : t < r / 2 := ht
    linarith only [ht', mem_ball.mp hx, mem_ball.mp ho, dist_triangle x o y])
  obtain ⟨hxs, hxe, hxb, hxm, hxu⟩ := hsub x hx'
  obtain ⟨hos, hoe, hob, _, hou⟩ := ho'
  have hsm' : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ U x :=
    hxm.congr_of_eventuallyEq (Filter.EventuallyEq.symm hxu)
  refine ⟨hsm', ?_, ?_, ?_⟩
  · rw [← hxu.self_of_nhds, ← hou.self_of_nhds]
    exact (hinv _ hxs _ hos).trans
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) dist_nonneg)
  · rw [← hxu.self_of_nhds, ← hou.self_of_nhds]
    refine (collar_projection L _ _ _ _ (hv x) (hv o) hxe.1 hoe.1 hxe.2 hoe.2
      hxb.le hob.le).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · change E₀ ≤ K
      unfold K
      linarith
    rw [ray_deficit _ _ (hv x) (hv o)]
    exact sq_nonneg _
  intro d _ G p v hG hp hmet
  exact (hprobe d G p v hG (hp.symm ▸ hsm') hmet).trans (by unfold K; linarith)

private lemma collar_active {D t K d ρ : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hK : 0 < K) (hd : 1 / 2 ≤ D / t * d) (he : d ^ 2 ≤ K * ρ) :
    1 / ((2 * D) ^ 2 * K) * t ^ 2 ≤ ρ := by
  have h₁ : t ≤ 2 * D * d := by
    rw [div_mul_eq_mul_div] at hd
    linarith only [(le_div_iff₀ ht).mp hd]
  have h₂ := pow_le_pow_left₀ ht.le h₁ 2
  rw [mul_pow] at h₂
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

/-- Cut off in a normalized affine lift. The supports have a fixed
collar before the lift loses holomorphicity. The pullback identity
removes the acceleration of the probe at every active point. -/
theorem native_disc_marking_collar : nativeDiscMarkingCollarContract := by
  intro F _ _ _ Y _ _ _ _ _ _ h k V hv hw
  have hcharts := collar_uniform h V hv hw
  refine ⟨hcharts, ?_⟩
  unfold nativeDiscRadialCutoff
  intro _ _ C hC
  obtain ⟨K, hK, hall⟩ := hcharts C hC
  obtain ⟨hZ, _⟩ := native_disc_marking_comparison.{_, _, 0} h V hv hw
  obtain ⟨hZ', _⟩ := native_disc_marking_tangent.{_, _, 0} h V hv hZ
  obtain ⟨J, hJ, hclose⟩ := native_disc_marking_rays.{_, _, 0} h V hv hZ'
  let A := EuclideanSpace ℂ (Fin k)
  let χ : ContDiffBump (0 : A) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨B, hB, hlev⟩ := collar_hessian χ hχ
  let D := 4 * K
  have hD : 0 < D := by unfold D; positivity
  let M := J + B * (D * K) ^ 2
  have hM : 0 < M := by unfold M; positivity
  refine ⟨1 / ((2 * D) ^ 2 * K), M, by positivity, hM, ?_⟩
  filter_upwards [hall, self_mem_nhdsWithin] with t hball ht'
  have ht : 0 < t := ht'
  intro o
  obtain ⟨W, hW⟩ := hball o
  let s := D / t
  have hs : 0 < s := div_pos hD ht
  let u : Y → A := fun x => (s : ℂ) • (W x - W o)
  have hu (x) : ‖u x‖ = s * dist (W x) (W o) := by
    rw [dist_eq_norm]
    simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hsm (x) (hx : x ∈ ball o t) : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ u x :=
    (show ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun _ : Y => (s : ℂ)) x from contMDiffAt_const).smul
      ((hW x hx).1.sub (contMDiffAt_const (c := W o)))
  let f := fun x => if dist x o < t then χ (u x) else (0 : ℝ)
  have he (x) (hx : x ∈ ball o t) : f =ᶠ[𝓝 x] (χ ∘ u) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact ite_eq_left (mem_ball.mp hz)
  have hzero (x) (hx : t / 2 ≤ dist x o) : ∀ᶠ z in 𝓝 x, f z = 0 := by
    have hx' : t / 4 < dist x o := by linarith
    filter_upwards [(continuousAt_id.dist (continuousAt_const (y := o))).eventually
      (Ioi_mem_nhds hx')] with z hz
    unfold f
    split_ifs with hl
    · apply χ.zero_of_le_dist
      rw [dist_zero_right, hu, show χ.rOut = 1 from rfl]
      change t / 4 < dist z o at hz
      rw [show s = D / t from rfl, div_mul_eq_mul_div, le_div_iff₀ ht]
      unfold D
      linarith only [hz, (hW z (mem_ball.mpr hl)).2.1]
    rfl
  have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ ball o t
    · have hreal : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ u x := by
        have hcx := hsm x hx
        rw [contMDiffAt_iff] at hcx ⊢
        refine ⟨hcx.1, ?_⟩
        simpa only [mfld_simps] using hcx.2.restrict_scalars ℝ
      exact (hχ.contDiffAt.contMDiffAt.comp x hreal).congr_of_eventuallyEq (he x hx)
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hzero x ((half_lt_self ht).le.trans (le_of_not_gt (mt mem_ball.mpr hx))))
  refine ⟨f, hf, ?_, ?_, hzero, ?_⟩
  · intro z
    unfold f
    split
    · exact ⟨χ.nonneg, χ.le_one⟩
    exact ⟨le_rfl, zero_le_one⟩
  · have ho := mem_ball_self (x := o) ht
    have hz : u o = 0 := by simp [u]
    have ht₀ : Tendsto u (𝓝 o) (𝓝 0) := hz ▸ (hsm o ho).continuousAt.tendsto
    filter_upwards [he o ho, ht₀.eventually χ.eventuallyEq_one] with z he' hz'
    exact he'.trans hz'
  intro x
  by_cases hx : t / 2 ≤ dist x o
  · exact Or.inl ((hzero x hx).mono fun _ h => h.trans (hzero x hx).self_of_nhds.symm)
  have hx' : x ∈ ball o t := mem_ball.mpr ((lt_of_not_ge hx).trans (half_lt_self ht))
  have hc := (hsm x hx').continuousAt
  have he' := he x hx'
  by_cases hsmall : ‖u x‖ < 1 / 2
  · left
    have hχ' := χ.eventuallyEq_one_of_mem_ball
      (show u x ∈ ball 0 χ.rIn from mem_ball.mpr (by rwa [dist_zero_right]))
    have hone : ∀ᶠ z in 𝓝 x, f z = 1 :=
      he'.trans (hχ'.comp_tendsto hc.tendsto)
    exact hone.mono fun _ hz => hz.trans hone.self_of_nhds.symm
  by_cases hlarge : 1 < ‖u x‖
  · left
    have hnone : ∀ᶠ z in 𝓝 x, f z = 0 := by
      filter_upwards [he', hc.norm.eventually (Ioi_mem_nhds hlarge)] with z hz hzg
      exact hz.trans (χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hzg))
    exact hnone.mono fun _ hz => hz.trans hnone.self_of_nhds.symm
  obtain ⟨hw₁, _, hd, hprobe⟩ := hW x hx'
  right
  refine ⟨⟨collar_active hD ht hK ((le_of_not_gt hsmall).trans_eq (hu x)) hd, ?_⟩, ?_⟩
  · refine ((hclose o).2.2.1 x).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hx').le 2) (sq_nonneg _) hM.le
  intro d N G p v hG hp hb
  subst x
  have hcG : ContDiffAt ℂ 2 (W ∘ G) p :=
    contMDiffAt_iff_contDiffAt.mp ((hw₁.of_le (by simp)).comp p hG)
  have huG : ContDiffAt ℂ 2 (u ∘ G) p :=
    contMDiffAt_iff_contDiffAt.mp (((hsm _ hx').of_le (by simp)).comp p hG)
  have huv : ‖fderiv ℂ (u ∘ G) p v‖ ≤ s * K := by
    change ‖fderiv ℂ ((s : ℂ) • (fun y => (W ∘ G) y - W o)) p v‖ ≤ _
    rw [fderiv_const_smul ((hcG.differentiableAt (by decide)).sub_const _), fderiv_sub_const,
      _root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hprobe d G p v hG rfl hb) hs.le
  have heG : f ∘ G =ᶠ[𝓝 p] χ ∘ (u ∘ G) := he'.comp_tendsto hG.continuousAt.tendsto
  have heL : nativeDiscLevi (f ∘ G) p v = nativeDiscLevi (χ ∘ (u ∘ G)) p v := by
    unfold nativeDiscLevi
    rw [(heG.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [heL, (native_disc_pullback _ _ _ huG (hχ.contDiffAt.of_le (by decide))).2 v]
  refine (hlev _ (le_of_not_gt hlarge) _).trans ?_
  calc
    _ ≤ B * (s * K) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) huv 2) hB.le
    _ = B * (D * K) ^ 2 / t ^ 2 := by unfold s; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left hJ) (sq_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
