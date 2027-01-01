/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSquares

/-! # Convex logarithmic cutoffs for pure metric tests -/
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

/-- An ambient squared height is positive on the piece almost
everywhere. Green is tested only away from its zero locus. -/
def nativeDiscCompactTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (Q : Y → ℝ) (A : ℝ), 0 < A ∧ Continuous Q ∧ (∀ y, Q y ∈ Icc 0 1) ∧
    (∀ y, 0 < Q y → ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ Q y) ∧
    (∀ᵐ x ∂σ, 0 < Q (j x) ∧
      let N := EuclideanSpace ℂ (Fin (n + 1))
      ∀ (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p → G p = j x →
        ∀ v, -(A * pullbackMetricCoefficients h G p v v) ≤
          nativeDiscLevi (Real.log ∘ Q ∘ G) p v) ∧
    ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
      (∀ i, Integrable (R i) σ ∧
        (∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
          Integrable (fun x => f (j x) * T i g x) σ) ∧
        ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
          (∃ b : ℝ, 0 < b ∧ ∀ y, Q y ≤ b → g y = 0) →
          (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
      ∀ᵐ x ∂σ,
        let N := EuclideanSpace ℂ (Fin (n + 1))
        let A := EuclideanSpace ℂ (Fin k)
        ∃ (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
          let H := fun v => pullbackMetricCoefficients h G p v v
          let L := fun (f : Y → ℝ) v => nativeDiscLevi (f ∘ G) p v
          Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p) ∧
          ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
            (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
            let D := fderiv ℂ Z p
            ∀ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) →
              (∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) →
              let b := (δ x - c * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ x ^ 2
              ∀ i : Fin (n + 1),
                let z := (1 + i.val * a x) ^ n / (n + 1 : ℝ)
                let w := (1 + i.val * b) / (1 + i.val * a x) * z
                R i x = z * H (v 0) + w * (∑ l : Fin n, H (v l.succ)) ∧
                ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
                  T i f x = z * L f (v 0) + w * (∑ l : Fin n, L f (v l.succ))

/-- Construct smooth global cutoffs by the convex logarithmic
profile. The transition parameter is chosen from the ambient error. -/
def nativeDiscMarkingCutoffsContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ),
    nativeDiscCompactTrace h σ j V o n t → nativeDiscLeviCutTrace h σ j V o n t

open DifferentialGeometry.Analysis.ConvexLogCutoff

private lemma profile_index {A : ℝ} (ha : 0 < A) :
    ∃ m : ℝ → ℕ, Tendsto m (𝓝[>] (0 : ℝ)) atTop ∧
      ∀ ε : ℝ, 0 < ε → 1 / ((m ε : ℝ) + 1) * A ≤ ε := by
  let m := fun ε : ℝ => ⌈A / ε⌉₊
  have hl : Tendsto (fun ε : ℝ => A / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  refine ⟨m, tendsto_nat_ceil_atTop.comp hl, ?_⟩
  intro ε he
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact (div_le_iff₀ he).mp ((Nat.le_ceil (A / ε)).trans (le_add_of_nonneg_right zero_le_one))

section Height

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

private def profile (Q : Y → ℝ) (m : ℕ) (y : Y) :=
  if 0 < Q y then cutoff m (Real.log (Q y)) else 0

omit [TopologicalSpace Y] in
private lemma profile_zero (Q : Y → ℝ) (m : ℕ) (y : Y)
    (hy : Q y ≤ Real.exp (-((m : ℝ) + 1))) : profile Q m y = 0 := by
  unfold profile
  split
  · rename_i h
    exact (cutoff_spec m).2.1 _ ((Real.log_le_iff_le_exp h).mpr hy)
  rfl

private lemma profile_smooth (Q : Y → ℝ) (hc : Continuous Q)
    (hs : ∀ y, 0 < Q y → ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ Q y) (m : ℕ) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (profile Q m) := by
  intro y
  by_cases hy : 0 < Q y
  · have hl : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (Real.log ∘ Q) y :=
      (Real.contDiffAt_log.mpr hy.ne').contMDiffAt.comp y (hs y hy)
    apply ((cutoff_spec m).1.contDiffAt.contMDiffAt.comp y hl).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt (Ioi_mem_nhds hy)] with x hx
    exact ite_eq_left (show 0 < Q x from hx)
  have hh := lt_of_le_of_lt (not_lt.mp hy) (Real.exp_pos (-((m : ℝ) + 1)))
  apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (Iio_mem_nhds hh)] with x hx
  exact profile_zero Q m x (le_of_lt hx)

end Height

section Dir

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]

private lemma profile_direction (F : ℝ → ℝ) (q : N → ℝ) (z v : N)
    (hf : ContDiff ℝ ∞ F) (hq : ContDiffAt ℝ 2 q z) :
    fderiv ℝ (fderiv ℝ (F ∘ q)) z v v =
      deriv (deriv F) (q z) * (fderiv ℝ q z v) ^ 2 +
        deriv F (q z) * fderiv ℝ (fderiv ℝ q) z v v := by
  have hs := (hf.of_le (m := 2) (by simp)).contDiffAt.comp z hq
  have he : (fun b => fderiv ℝ (F ∘ q) b v) =ᶠ[𝓝 z]
      fun b => deriv F (q b) * fderiv ℝ q b v := by
    filter_upwards [(hq.of_le (m := 1) (by decide)).eventually (by simp)] with b hb
    rw [(((hf.differentiable (by simp)) (q b)).hasDerivAt.comp_hasFDerivAt b
      hb.differentiableAt_one.hasFDerivAt).fderiv]
    rfl
  have hv := hasFDerivAt_const (𝕜 := ℝ) v z
  have h₁ := (hs.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have h₂ : ContDiffAt ℝ 1 (deriv F) (q z) := hf.contDiffAt.derivWithin (by simp)
  have ha := h₂.differentiableAt_one.hasDerivAt.comp_hasFDerivAt z
    (hq.differentiableAt (by decide)).hasFDerivAt
  have hb := (hq.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt.clm_apply hv
  have hx := congrArg (fun l => l v)
    ((h₁.hasFDerivAt.clm_apply hv).fderiv.symm.trans (he.fderiv_eq.trans (ha.mul hb).fderiv))
  simp [Function.comp_def] at hx
  refine hx.trans ?_
  ring

end Dir

section Error

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma profile_pull (G : N → Y) (p : N) (hG : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p)
    (f : Y → ℝ) (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ f (G p)) : ContDiffAt ℝ 2 (f ∘ G) p := by
  let c := chartAt F (G p)
  have hx : G p ∈ c.source := mem_chart_source F _
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) (G p)
  have hg : ContDiffAt ℂ 2 (c ∘ G) p :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffAt_of_mem_maximalAtlas hc hx).of_le (by simp)).comp p hG)
  have ht := contMDiffAt_symm_of_mem_maximalAtlas
    (ComplexManifold.maximalAtlas_real hc) (c.map_source hx)
  have hl : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ f (c.symm (c (G p))) := by
    rwa [c.left_inv hx]
  have hf' : ContDiffAt ℝ 2 (f ∘ c.symm) (c (G p)) :=
    contMDiffAt_iff_contDiffAt.mp ((hl.comp _ ht).of_le (by simp))
  apply (hf'.comp p (hg.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [hG.continuousAt (c.open_source.mem_nhds hx)] with z hz
  exact congrArg f (c.left_inv hz).symm

private lemma profile_levi (m : ℕ) (Q : Y → ℝ) (hc : Continuous Q)
    (G : N → Y) (p v : N) (hg : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p)
    (hq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ Q (G p)) (hp : 0 < Q (G p))
    {A H ε : ℝ} (ha : 0 < A) (hh : 0 ≤ H) (he : 1 / ((m : ℝ) + 1) * A ≤ ε)
    (hl : -(A * H) ≤ nativeDiscLevi (Real.log ∘ Q ∘ G) p v) :
    -(ε * H) ≤ nativeDiscLevi (profile Q m ∘ G) p v := by
  let q := Real.log ∘ Q ∘ G
  have hq' : ContDiffAt ℝ 2 q p := (profile_pull G p hg Q hq).log hp.ne'
  have hloc : profile Q m ∘ G =ᶠ[𝓝 p] cutoff m ∘ q := by
    filter_upwards [(hc.continuousAt.comp hg.continuousAt) (Ioi_mem_nhds hp)] with x hx
    exact ite_eq_left (show 0 < Q (G x) from hx)
  obtain ⟨hf, _, _, _, hd, hdd⟩ := cutoff_spec m
  have hd' := hd (q p)
  have hder : deriv (cutoff m) (q p) * A ≤ ε :=
    (mul_le_mul_of_nonneg_right hd'.2 ha.le).trans he
  have hform : nativeDiscLevi (profile Q m ∘ G) p v =
      deriv (cutoff m) (q p) * nativeDiscLevi q p v +
        deriv (deriv (cutoff m)) (q p) *
        ((fderiv ℝ q p v) ^ 2 + (fderiv ℝ q p (Complex.I • v)) ^ 2) / 2 := by
    unfold nativeDiscLevi
    dsimp only
    rw [(hloc.fderiv (𝕜 := ℝ)).fderiv_eq, profile_direction _ _ _ v hf hq',
      profile_direction _ _ _ (Complex.I • v) hf hq']
    ring
  rw [hform]
  refine le_add_of_le_of_nonneg ?_ (div_nonneg
    (mul_nonneg (hdd _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hd'.1)
  rw [mul_neg, ← mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hder hh)

end Error

/-- The compact test can be multiplied by any ambient smooth function.
Its support stays above a positive threshold for the same height. -/
theorem native_disc_marking_cutoffs : nativeDiscMarkingCutoffsContract := by
  intro F _ _ Y _ _ _ h X _ σ j k V o n t ht
  obtain ⟨Q, A, ha, hc, hq, hs, hlog, T, R, hgreen, hpiece⟩ := ht
  obtain ⟨m, hm, herr⟩ := profile_index ha
  refine ⟨T, R, ?_, hpiece⟩
  intro i
  obtain ⟨hR, hi, he⟩ := hgreen i
  refine ⟨hR, hi, fun ε => profile Q (m ε), ?_, ?_⟩
  · filter_upwards [hlog] with x hx
    simpa only [profile, ite_eq_left hx.1, Function.comp_def] using
      (tendsto_cutoff (Real.log (Q (j x)))).comp hm
  intro ε hε
  have hsm := profile_smooth Q hc hs (m ε)
  refine ⟨hsm, ?_, ?_⟩
  · filter_upwards [hlog] with x hx
    refine ⟨?_, ?_⟩
    · rw [profile, ite_eq_left hx.1]
      exact (cutoff_spec _).2.2.1 _ (Real.log_nonpos hx.1.le (hq _).2)
    intro N G p hg hp v
    have hpos : 0 < Q (G p) := hp.symm ▸ hx.1
    exact profile_levi _ Q hc G p v hg (hs _ hpos) hpos ha
      (metric_inner_self_nonneg h _ _) (herr _ hε) (hx.2 G p hg hp v)
  intro f g hf hg
  refine he f (fun y => profile Q (m ε) y * g y) hf (hsm.mul hg)
    ⟨Real.exp (-((m ε : ℝ) + 1)), Real.exp_pos _, ?_⟩
  intro y hy
  rw [profile_zero Q _ _ hy, zero_mul]

end DifferentialGeometry.PDE.RicciFlow
end
