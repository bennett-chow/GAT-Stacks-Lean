/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent

/-! # Uniform tangent comparison from affine immersions -/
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

/-- The cofactor expressions on an immersed piece without a metric
comparison constant. The parameter immersion is in the original metric. -/
def nativeDiscProjectiveTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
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
              let z := a x ^ i.val / (n + 1 : ℝ)
              let w := ((n : ℝ) - i.val + i.val * (b / a x)) * z / n
              R i x = z * H (v 0) + w * (∑ l : Fin n, H (v l.succ)) ∧
              ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
                T i f x = z * L f (v 0) + w * (∑ l : Fin n, L f (v l.succ))

/-- One constant from affine immersion charts controls all tangent
probes and hence every fiber cofactor test. -/
def nativeDiscMarkingComparisonContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    (∀ y, ∃ Z : Y → EuclideanSpace ℂ (Fin k),
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, EuclideanSpace ℂ (Fin k)) ∞ Z y ∧
      (∀ᶠ x in 𝓝 y, ∃ r : ℂ, V x = r • Z x)) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] (G : N → Y) (p : N)
        (Z : N → EuclideanSpace ℂ (Fin k)), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
        ContDiffAt ℂ 2 Z p → ‖Z p‖ = 1 → (∀ᶠ y in 𝓝 p, ∃ r : ℂ, V (G y) = r • Z y) →
        ∀ v, pullbackMetricCoefficients h G p v v ≤ C * ‖fderiv ℂ Z p v‖ ^ 2) ∧
      ∀ {X : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y)
        (o : Y) (n : ℕ) (t : ℝ), nativeDiscProjectiveTrace h σ j V o n t →
        nativeDiscImmersionTrace h σ j V o n C t

section Affine

variable {A F N : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup N] [NormedSpace ℂ N]

private lemma affine_inverse [FiniteDimensional ℂ F] [CompleteSpace A]
    (W : F → A) (p : F) (hw : AnalyticAt ℂ W p) (hi : Function.Injective (fderiv ℂ W p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ W x ∧
      ∀ u, ‖u‖ ≤ K * ‖fderiv ℂ W x u‖ := by
  let D := fderiv ℂ W p
  obtain ⟨B, hB, hb⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi)
  change AntilipschitzWith B ⇑D at hb
  have hb' : 0 < (B : ℝ) := hB
  have hc : ContinuousAt (fun x => (B : ℝ) * ‖D - fderiv ℂ W x‖) p :=
    continuousAt_const.mul (continuousAt_const.sub hw.fderiv.continuousAt).norm
  have he : (B : ℝ) * ‖D - fderiv ℂ W p‖ < 1 / 2 := by simp [D]
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hw.eventually_analyticAt, hc.eventually (Iio_mem_nhds he)] with x hx hx'
  refine ⟨hx.differentiableAt, fun u => ?_⟩
  change (B : ℝ) * ‖D - fderiv ℂ W x‖ < 1 / 2 at hx'
  have h₁ := (D - fderiv ℂ W x).le_opNorm u
  rw [_root_.sub_apply] at h₁
  have h₂ := (norm_le_norm_sub_add (D u) (fderiv ℂ W x u)).trans
    (add_le_add_left h₁ _)
  have h₃ := (hb.le_mul_norm (map_zero D) u).trans
    (mul_le_mul_of_nonneg_left h₂ hb'.le)
  linarith only [h₃, mul_le_mul_of_nonneg_right hx'.le (norm_nonneg u)]

private lemma affine_relation (L : A →L[ℂ] ℂ) (z u v : A)
    (hv : ‖v‖ = 1) (hu : L u = 1)
    (hv₁ : ∃ r : ℂ, v = r • u) (hv₂ : ∃ s : ℂ, v = s • z) : z = L z • u := by
  obtain ⟨r, hr⟩ := hv₁
  obtain ⟨s, hs⟩ := hv₂
  have hne : s ≠ 0 := by
    intro h
    simp [hs, h] at hv
  have he : z = (s⁻¹ * r) • u := by
    rw [← smul_smul, ← hr, hs, inv_smul_smul₀ hne]
  rw [he, map_smul, hu, smul_eq_mul, mul_one]

private lemma affine_velocity (L : A →L[ℂ] ℂ) (Z U : N → A) (p v : N)
    (hZ : DifferentiableAt ℂ Z p) (hU : DifferentiableAt ℂ U p) (hn : ‖Z p‖ = 1)
    (he : ∀ᶠ y in 𝓝 p, Z y = L (Z y) • U y) :
    ‖fderiv ℂ U p v‖ ≤ ‖U p‖ * (1 + ‖L‖ * ‖U p‖) * ‖fderiv ℂ Z p v‖ := by
  have hs : ‖L (Z p)‖ * ‖U p‖ = 1 :=
    (norm_smul _ _).symm.trans ((congrArg norm he.self_of_nhds.symm).trans hn)
  have hfun : Z =ᶠ[𝓝 p] fun y => (L ∘ Z) y • U y := he
  have hd := hfun.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_smul (L.differentiableAt.comp p hZ) hU,
    fderiv_comp p L.differentiableAt hZ, L.fderiv] at hd
  let u := fderiv ℂ U p v
  let z := fderiv ℂ Z p v
  have hr : z = L (Z p) • u + L z • U p := DFunLike.congr_fun hd v
  have h₁ := norm_sub_le z (L z • U p)
  rw [sub_eq_of_eq_add hr, norm_smul, norm_smul] at h₁
  have h₂ : ‖L (Z p)‖ * ‖u‖ ≤ (1 + ‖L‖ * ‖U p‖) * ‖z‖ := by
    linarith only [h₁, mul_le_mul_of_nonneg_right (L.le_opNorm z) (norm_nonneg (U p))]
  calc
    ‖u‖ = ‖U p‖ * (‖L (Z p)‖ * ‖u‖) := by rw [← mul_assoc, mul_comm ‖U p‖, hs, one_mul]
    _ ≤ ‖U p‖ * ((1 + ‖L‖ * ‖U p‖) * ‖z‖) := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end Affine

omit [T2Space M] [SigmaCompactSpace M] in
private lemma affine_compact [CompactSpace M] {k : ℕ}
    (h : SmoothRiemannianMetric II M) (V : M → EuclideanSpace ℂ (Fin k))
    (hv : ∀ y, ‖V y‖ = 1)
    (hW : ∀ y, let q := chartAt E y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : E → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
      (G : N → M) (p : N) (Z : N → EuclideanSpace ℂ (Fin k)), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G p →
      ContDiffAt ℂ 2 Z p → ‖Z p‖ = 1 → (∀ᶠ y in 𝓝 p, ∃ r : ℂ, V (G y) = r • Z y) →
      ∀ v, pullbackMetricCoefficients h G p v v ≤ C * ‖fderiv ℂ Z p v‖ ^ 2 := by
  let P := fun U : Set M => ∃ C : ℝ, 0 < C ∧ ∀ {N : Type} [NormedAddCommGroup N]
    [NormedSpace ℂ N] (G : N → M) (p : N) (Z : N → EuclideanSpace ℂ (Fin k)),
    ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G p → ContDiffAt ℂ 2 Z p → ‖Z p‖ = 1 →
    (∀ᶠ y in 𝓝 p, ∃ r : ℂ, V (G y) = r • Z y) → G p ∈ U →
    ∀ v, pullbackMetricCoefficients h G p v v ≤ C * ‖fderiv ℂ Z p v‖ ^ 2
  suffices hall : P univ by
    obtain ⟨C, hc, h₀⟩ := hall
    exact ⟨C, hc, fun G p Z hg hz hn he => h₀ G p Z hg hz hn he (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := P) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s u hsu ⟨B, hb, hB⟩
    exact ⟨B, hb, fun G p Z hg hz hn he hx => hB G p Z hg hz hn he (hsu hx)⟩
  · rintro s u ⟨A, ha, hA⟩ ⟨B, hb, hB⟩
    refine ⟨max A B, ha.trans_le (le_max_left _ _), ?_⟩
    intro N _ _ G p Z hg hz hn he hx v
    rcases hx with hx | hx
    · exact (hA G p Z hg hz hn he hx v).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))
    exact (hB G p Z hg hz hn he hx v).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _))
  intro y _
  let q := chartAt E y
  have hy : y ∈ q.source := mem_chart_source E y
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) y
  have ht (z) (hz : z ∈ q.target) : ContMDiffAt II II ∞ q.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hz
  obtain ⟨W, L, hw, hi, he⟩ := hW y
  obtain ⟨K, hk, hinv⟩ := affine_inverse W (q y) hw hi
  obtain ⟨S, hS, hoi, hsub⟩ := exists_compact_subset q.open_target (q.map_source hy)
  obtain ⟨R, hr, hR⟩ := native_disc_local_orders h y S 1 1 hS hsub one_pos one_pos
  have hb := hR h (by intros; simp)
  let f := fun z => ‖W z‖ * (1 + ‖L‖ * ‖W z‖)
  have hf : ContinuousAt f (q y) := hw.continuousAt.norm.mul
    (continuousAt_const.add (continuousAt_const.mul hw.continuousAt.norm))
  let B := f (q y) + 1
  have hB : 0 < B := by unfold B f; positivity
  have hnear : ∀ᶠ z in 𝓝 (q y), f z < B := hf.eventually
    (Iio_mem_nhds (lt_add_one (f (q y))))
  have hl : ∀ᶠ z in 𝓝 y, z ∈ q.source ∧ q z ∈ S ∧
      (∀ᶠ b in 𝓝 z, L (W (q b)) = 1 ∧ ∃ r : ℂ, V b = r • W (q b)) ∧
      DifferentiableAt ℂ W (q z) ∧ (∀ u, ‖u‖ ≤ K * ‖fderiv ℂ W (q z) u‖) ∧ f (q z) < B := by
    have hq := q.continuousAt hy
    filter_upwards [q.open_source.mem_nhds hy, hq (mem_interior_iff_mem_nhds.mp hoi),
      he.eventually_nhds, hq.eventually hinv, hq.eventually hnear] with z hz hz' h₁ h₂ h₃
    exact ⟨hz, hz', h₁, h₂.1, h₂.2, h₃⟩
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hl, R * (K * B) ^ 2,
    mul_pos (one_pos.trans_le hr) (by positivity), ?_⟩
  rintro N _ _ G x Z hg hz hn hz' ⟨hx, hx', hloc, hw', hK, hB'⟩ v
  let p := q ∘ G
  have hp : ContDiffAt ℂ 2 p x := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffAt_of_mem_maximalAtlas hc hx).of_le (by simp)).comp x hg)
  have he : q.symm ∘ p =ᶠ[𝓝 x] G := by
    filter_upwards [hg.continuousAt (q.open_source.mem_nhds hx)] with z hz using q.left_inv hz
  let u := fderiv ℂ p x v
  have hmetric : pullbackMetricCoefficients h q.symm (p x) u u =
      pullbackMetricCoefficients h G x v v := by
    have hl := mfderiv_comp x ((ht (p x) (q.map_source hx)).mdifferentiableAt (by simp))
      ((hp.restrict_scalars ℝ).differentiableAt (by decide)).mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hp.differentiableAt (by decide)).fderiv_restrictScalars ℝ] at hl
    have hd : (mfderiv II II q.symm (p x) u : E) = mfderiv 𝓘(ℝ, N) II G x v :=
      DFunLike.congr_fun (hl.symm.trans he.mfderiv_eq) v
    let J := fun z => (h.inner z : E →L[ℝ] E →L[ℝ] ℝ)
    change J (q.symm (p x)) (mfderiv II II q.symm (p x) u) (mfderiv II II q.symm (p x) u) = _
    rw [hd, show q.symm (p x) = G x from he.eq_of_nhds]
    rfl
  have hpg := hp.differentiableAt (by decide)
  have hrel : ∀ᶠ z in 𝓝 x, Z z = L (Z z) • (W ∘ p) z := by
    filter_upwards [hg.continuousAt.eventually hloc, hz'] with z h₁ h₂
    exact affine_relation L (Z z) (W (q (G z))) (V (G z)) (hv _) h₁.1 h₁.2 h₂
  have hvel := affine_velocity L Z (W ∘ p) x v (hz.differentiableAt (by decide))
    (hw'.comp x hpg) hn hrel
  rw [fderiv_comp x hw' hpg, ContinuousLinearMap.comp_apply] at hvel
  have hu : ‖u‖ ≤ K * B * ‖fderiv ℂ Z x v‖ := by
    rw [mul_assoc]
    exact (hK u).trans (mul_le_mul_of_nonneg_left
      (hvel.trans (mul_le_mul_of_nonneg_right hB'.le (norm_nonneg _))) hk.le)
  rw [← hmetric, mul_assoc, ← mul_pow]
  exact (hb (p x) hx' u).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (zero_le_one.trans hr))

/-- Pass the uniform ambient estimate to every regular piece, using
the original pullback metric for positivity of the parameter immersion. -/
theorem native_disc_marking_comparison : nativeDiscMarkingComparisonContract := by
  intro F _ _ _ Y _ _ _ _ _ h k V hv hW
  constructor
  · intro y
    obtain ⟨W, L, hw, _, he⟩ := hW y
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) y
    refine ⟨W ∘ chartAt F y, ?_, he.mono fun _ hx => hx.2⟩
    exact hw.contDiffAt.contMDiffAt.comp y
      (contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source F y))
  obtain ⟨C, hc, hcmp⟩ := affine_compact h V hv hW
  refine ⟨C, hc, hcmp, ?_⟩
  intro X _ σ j o n t ht
  obtain ⟨T, R, htr, hpiece⟩ := ht
  refine ⟨T, R, htr, ?_⟩
  filter_upwards [hpiece] with x hx
  obtain ⟨G, p, hg, he, hi, h₀⟩ := hx
  refine ⟨G, p, hg, he, ?_, ?_⟩
  · intro v hne
    dsimp only [pullbackMetricCoefficients_apply]
    apply h.pos
    intro hz
    exact hne (hi (hz.trans (_root_.map_zero _).symm))
  intro Z hz hp he'
  have hn : ‖Z p‖ = 1 := by rw [hp, hv]
  exact ⟨hcmp G p Z hg hz hn (he'.mono fun _ hy => hy.1), h₀ Z hz hp he'⟩

end DifferentialGeometry.PDE.RicciFlow
end
