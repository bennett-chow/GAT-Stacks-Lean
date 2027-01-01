/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCutoffs

/-! # Homogeneous sections for compact tests on a resolution -/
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

/-- Use a homogeneous holomorphic section nonvanishing almost everywhere
on the piece. The unit lift need not itself be continuous. -/
def nativeDiscSectionTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧ (∀ᵐ x ∂σ, P (V (j x)) ≠ 0) ∧
    let Q := fun y => ‖P (V y)‖ ^ 2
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

/-- A smooth projective embedding supplies the normalized height and
a uniform lower Levi bound for its logarithm away from its zeros. -/
def nativeDiscMarkingSectionContract : Prop :=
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
    ∀ {X : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y)
      (o : Y) (n : ℕ) (t : ℝ),
      nativeDiscSectionTrace h σ j V o n t → nativeDiscCompactTrace h σ j V o n t

open private ray_factor from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRays
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private weightCost weightCost_compact
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCost

section SectionHeight

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma section_factor (P : A → ℂ) (d : ℕ)
    (hp : ∀ (r : ℂ) z, P (r • z) = r ^ d * P z) {u z : A}
    (hu : ‖u‖ = 1) (hz : ∃ r : ℂ, u = r • z) :
    0 < ‖z‖ ^ 2 ∧ ‖P u‖ ^ 2 = ‖P z‖ ^ 2 / (‖z‖ ^ 2) ^ d := by
  obtain ⟨r, hr⟩ := hz
  obtain ⟨hn, he⟩ := ray_factor hu hr
  refine ⟨lt_of_le_of_ne (sq_nonneg _) hn.symm, ?_⟩
  rw [hr, hp, norm_mul, norm_pow, mul_pow, pow_right_comm ‖r‖ d 2, he,
    inv_pow, div_eq_mul_inv, mul_comm]

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℂ F] in
private lemma section_lifts [CompleteSpace A] (V : Y → A)
    (hl : ∀ y, let q := chartAt F y
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) (y : Y) :
    ∃ Z : Y → A, ∀ᶠ x in 𝓝 y, (∃ r : ℂ, V x = r • Z x) ∧
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ Z x ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ Z x := by
  let q := chartAt F y
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) y
  have hy : y ∈ q.source := mem_chart_source F y
  obtain ⟨W, L, ha, _, he⟩ := hl y
  refine ⟨W ∘ q, ?_⟩
  filter_upwards [he, q.open_source.mem_nhds hy,
    (q.continuousAt hy).eventually ha.eventually_analyticAt] with x hx hq hw
  refine ⟨hx.2, hw.contDiffAt.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hc hq), ?_⟩
  exact (hw.contDiffAt.restrict_scalars ℝ).contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hq)

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ Y] in
private lemma section_smooth (V : Y → A) (hv : ∀ x, ‖V x‖ = 1) (P : A → ℂ) (d : ℕ)
    (hP : ContDiff ℂ ∞ P) (hp : ∀ (r : ℂ) z, P (r • z) = r ^ d * P z)
    (y : Y) (Z : Y → A) (hr : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ Z y)
    (he : ∀ᶠ x in 𝓝 y, ∃ r : ℂ, V x = r • Z x) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x => ‖P (V x)‖ ^ 2) y := by
  have hn := (section_factor P d hp (hv y) he.self_of_nhds).1
  have hs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x => ‖P (Z x)‖ ^ 2) y :=
    ((hP.restrict_scalars ℝ).norm_sq ℂ).contDiffAt.contMDiffAt.comp y hr
  have ht : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x => ‖Z x‖ ^ 2) y :=
    (contDiff_norm_sq ℂ).contDiffAt.contMDiffAt.comp y hr
  refine (hs.mul ((ht.pow d).inv₀ (pow_pos hn d).ne')).congr_of_eventuallyEq ?_
  filter_upwards [he] with x hx
  exact (section_factor P d hp (hv x) hx).2.trans (div_eq_mul_inv _ _)

private lemma section_probe {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (Z : N → A) (p : N) (V : N → A) (P : A → ℂ) (d : ℕ)
    (C : ℝ) (hc : 0 < C) (hP : ContDiff ℂ ∞ P)
    (hp : ∀ (r : ℂ) z, P (r • z) = r ^ d * P z)
    (hv : ∀ x, ‖V x‖ = 1) (hz : ContDiffAt ℂ 2 Z p)
    (he : ∀ᶠ x in 𝓝 p, ∃ r : ℂ, V x = r • Z x) (hne : P (V p) ≠ 0)
    (a : N → ℝ) (ha : a =ᶠ[𝓝 p] fun x => Real.log (‖Z x‖ ^ 2)) (v : N) :
    -(d * nativeDiscLevi a p v) ≤
      nativeDiscLevi (Real.log ∘ (fun x => ‖P (V x)‖ ^ 2 / C)) p v := by
  let s := fun x => ‖P (Z x)‖ ^ 2
  let t := fun x => ‖Z x‖ ^ 2
  let q := fun x => ‖P (V x)‖ ^ 2 / C
  have h₀ := section_factor P d hp (hv p) he.self_of_nhds
  have hn : (P ∘ Z) p ≠ 0 := by
    intro e
    apply hne
    have h := h₀.2
    change P (Z p) = 0 at e
    simpa [e] using h
  have hs : ContDiffAt ℂ 2 (P ∘ Z) p :=
    (hP.contDiffAt.of_le (by simp)).comp p hz
  have hlog : ContDiffAt ℝ 2 (Real.log ∘ s) p ∧
      ∀ w, 0 ≤ nativeDiscLevi (Real.log ∘ s) p w := by
    simpa only [Fintype.sum_unique, Function.comp_def, s] using
      native_disc_log_sum (fun _ : Unit => P ∘ Z) p (fun _ => hs) ⟨(), hn⟩
  have ht : ContDiffAt ℝ 2 (Real.log ∘ t) p :=
    ((hz.restrict_scalars ℝ).norm_sq ℂ).log h₀.1.ne'
  have hq : ∀ᶠ x in 𝓝 p, 0 < s x ∧ 0 < t x ∧ q x = s x / (C * t x ^ d) := by
    filter_upwards [he, hs.continuousAt.eventually_ne hn] with x hx hx'
    obtain ⟨h, h'⟩ := section_factor P d hp (hv x) hx
    refine ⟨pow_pos (norm_pos_iff.mpr hx') _, h, ?_⟩
    unfold s t q
    rw [h', div_div, mul_comm ((‖Z x‖ ^ 2) ^ d)]
  have hlev := (native_disc_log_ratio s t q p C 1 d hc hlog.1 ht hq).2 v
  simp only [one_mul] at hlev
  have heq : nativeDiscLevi a p v = nativeDiscLevi (Real.log ∘ t) p v := by
    unfold nativeDiscLevi
    rw [(ha.fderiv (𝕜 := ℝ)).fderiv_eq]
    rfl
  change -(d * nativeDiscLevi a p v) ≤ nativeDiscLevi (fun x => Real.log (q x)) p v
  rw [heq, hlev]
  linarith only [hlog.2 v]

private lemma section_local (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (V : Y → A) (hv : ∀ x, ‖V x‖ = 1) (P : A → ℂ) (d : ℕ)
    (C : ℝ) (hc : 0 < C) (hP : ContDiff ℂ ∞ P)
    (hp : ∀ (r : ℂ) z, P (r • z) = r ^ d * P z)
    (y : Y) (Z : Y → A) (hl : ∀ᶠ x in 𝓝 y, (∃ r : ℂ, V x = r • Z x) ∧
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ Z x ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ Z x) :
    ∃ U ∈ 𝓝 y, ∃ B : ℝ, 0 < B ∧ ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
      (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p → G p ∈ U →
      P (V (G p)) ≠ 0 → ∀ v, -(B * pullbackMetricCoefficients h G p v v) ≤
        nativeDiscLevi (Real.log ∘ (fun x => ‖P (V x)‖ ^ 2 / C) ∘ G) p v := by
  let u := fun x => Real.log (‖Z x‖ ^ 2)
  obtain ⟨O, ho, hO, hy⟩ := mem_nhds_iff.mp hl
  have hs (x) (hx : x ∈ O) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ u x := by
    have hn := (section_factor P d hp (hv x) (ho hx).1).1
    have ht : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun z => ‖Z z‖ ^ 2) x :=
      (contDiff_norm_sq ℂ).contDiffAt.contMDiffAt.comp x (ho hx).2.2
    exact (Real.contDiffAt_log.mpr hn.ne').contMDiffAt.comp x ht
  obtain ⟨f, he⟩ := smooth_extension isCompact_singleton hO (singleton_subset_iff.mpr hy) u hs
  have he' := he y (mem_singleton y)
  obtain ⟨B, hb, hB⟩ := weightCost_compact h f f.contMDiff univ isCompact_univ
  refine ⟨O ∩ {z | ⇑f =ᶠ[𝓝 z] u}, inter_mem (hO.mem_nhds hy) he'.eventuallyEq_nhds,
    d * B + 1, by positivity, ?_⟩
  intro N _ _ G p hg hx hn v
  have hz : ContDiffAt ℂ 2 (Z ∘ G) p :=
    contMDiffAt_iff_contDiffAt.mp (((ho hx.1).2.1.of_le (by simp)).comp p hg)
  have ht : ∀ᶠ x in 𝓝 p, ∃ r : ℂ, V (G x) = r • Z (G x) :=
    (hg.continuousAt.eventually (hO.mem_nhds hx.1)).mono fun _ h' => (ho h').1
  have ha : ⇑f ∘ G =ᶠ[𝓝 p] u ∘ G := hg.continuousAt.eventually hx.2
  refine le_trans ?_ (section_probe (Z ∘ G) p (V ∘ G) P d C hc hP hp (fun x => hv (G x))
    hz ht hn (⇑f ∘ G) ha v)
  have hh : nativeDiscLevi (⇑f ∘ G) p v ≤ B * pullbackMetricCoefficients h G p v v := by
    refine (le_abs_self _).trans (le_trans ?_ (hB G p hg (mem_univ _) v))
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply neg_le_neg
  rw [add_mul, mul_assoc, one_mul]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)).trans
    (le_add_of_nonneg_right (metric_inner_self_nonneg h _ _))

private lemma section_compact (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (V : Y → A) (hv : ∀ x, ‖V x‖ = 1) (P : A → ℂ) (d : ℕ)
    (C : ℝ) (hc : 0 < C) (hP : ContDiff ℂ ∞ P)
    (hp : ∀ (r : ℂ) z, P (r • z) = r ^ d * P z)
    (hl : ∀ y, ∃ Z : Y → A, ∀ᶠ x in 𝓝 y, (∃ r : ℂ, V x = r • Z x) ∧
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, A) ∞ Z x ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ Z x) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
      (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
      P (V (G p)) ≠ 0 → ∀ v, -(B * pullbackMetricCoefficients h G p v v) ≤
        nativeDiscLevi (Real.log ∘ (fun x => ‖P (V x)‖ ^ 2 / C) ∘ G) p v := by
  let R := fun U : Set Y => ∃ B : ℝ, 0 < B ∧ ∀ {N : Type} [NormedAddCommGroup N]
    [NormedSpace ℂ N] (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p → G p ∈ U →
    P (V (G p)) ≠ 0 → ∀ v, -(B * pullbackMetricCoefficients h G p v v) ≤
      nativeDiscLevi (Real.log ∘ (fun x => ‖P (V x)‖ ^ 2 / C) ∘ G) p v
  suffices H : R univ by
    obtain ⟨B, hb, hB⟩ := H
    exact ⟨B, hb, fun G p hg => hB G p hg (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := R) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s u hsu ⟨B, hb, hB⟩
    exact ⟨B, hb, fun G p hg hx => hB G p hg (hsu hx)⟩
  · rintro s u ⟨B, hb, hB⟩ ⟨D, _, hD⟩
    refine ⟨max B D, hb.trans_le (le_max_left _ _), ?_⟩
    intro N _ _ G p hg hx hn v
    have hh : 0 ≤ pullbackMetricCoefficients h G p v v := metric_inner_self_nonneg h _ _
    rcases hx with hx | hx
    · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hh))
        (hB G p hg hx hn v)
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hh))
      (hD G p hg hx hn v)
  intro y _
  obtain ⟨Z, hz⟩ := hl y
  rw [nhdsWithin_univ]
  exact section_local h V hv P d C hc hP hp y Z hz

end SectionHeight

/-- Normalize once on the compact resolution. A constant rescaling of
the height changes the support threshold but contributes no curvature. -/
theorem native_disc_marking_section : nativeDiscMarkingSectionContract := by
  intro F _ _ _ Y _ _ _ _ _ h k V hv hl X _ σ j o n t ht
  obtain ⟨d, P, hP, hp, hne, T, R, hint, hframe⟩ := ht
  have lift := section_lifts V hl
  let H := fun y => ‖P (V y)‖ ^ 2
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ H := by
    intro y
    obtain ⟨Z, hz⟩ := lift y
    exact section_smooth V hv P d hP hp y Z hz.self_of_nhds.2.2 (hz.mono fun _ h' => h'.1)
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuous.continuousOn
  let C := max L 1
  have hc : 0 < C := one_pos.trans_le (le_max_right _ _)
  let Q := fun y => H y / C
  have hQ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ Q := by
    simp only [Q, div_eq_mul_inv]
    exact hs.mul contMDiff_const
  obtain ⟨B, hb, hB⟩ := section_compact h V hv P d C hc hP hp lift
  refine ⟨Q, B, hb, hQ.continuous, ?_, fun y _ => hQ y, ?_, T, R, ?_, hframe⟩
  · intro y
    refine ⟨div_nonneg (sq_nonneg _) hc.le, (div_le_one hc).mpr ?_⟩
    exact (le_abs_self _).trans ((hL y (mem_univ y)).trans (le_max_left _ _))
  · filter_upwards [hne] with x hx
    refine ⟨div_pos (pow_pos (norm_pos_iff.mpr hx) _) hc, ?_⟩
    intro N G p hg he
    exact hB G p hg (by rwa [he])
  intro i
  obtain ⟨hi, hfg, hgreen⟩ := hint i
  refine ⟨hi, hfg, ?_⟩
  rintro f g hf hg ⟨b, hpos, hzero⟩
  apply hgreen f g hf hg
  refine ⟨b * C, mul_pos hpos hc, fun y hy => hzero y ?_⟩
  exact (div_le_iff₀ hc).mpr hy

end DifferentialGeometry.PDE.RicciFlow
end
