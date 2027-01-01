/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSection

/-! # Compact support and integrability on measured pieces -/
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

/-- The cofactor densities live on the smooth piece. Its logarithmic
section cuts out the omitted boundary inside the closure. -/
def nativeDiscPieceTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (σ : Measure X) (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  ∃ μ : Measure S, IsFiniteMeasure μ ∧ σ = μ.map Subtype.val ∧
  let j : S → Y := ι ∘ Subtype.val
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    ∃ (T : Fin (n + 1) → (Y → ℝ) → S → ℝ) (R : Fin (n + 1) → S → ℝ),
      (∀ i, Measurable (R i) ∧
        (∀ g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g → Measurable (T i g)) ∧
        ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
          HasCompactSupport (g ∘ j) →
          (∫ x, f (j x) * T i g x ∂μ) = ∫ x, g (j x) * T i f x ∂μ) ∧
      ∀ᵐ x ∂μ,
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

/-- At each fixed positive scale, bound the pure cofactor integrands
and pass compact tests on the piece to its image measure. -/
def nativeDiscMarkingPieceContract : Prop :=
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
    ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [MeasurableSpace X] [BorelSpace X] (σ : Measure X) (S : Set X) (j : X → Y),
      Continuous j → ∀ (o : Y) (n : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      nativeDiscPieceTrace h σ S j V o n t → nativeDiscSectionTrace h σ j V o n t

open private section_lifts section_smooth
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSection
open private weightCost weightCost_compact
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCost
open private tangent_normalize tangent_preimages
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent
open private square_weights from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSquares

private lemma piece_support {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : Set X) (Q : X → ℝ) (hc : Continuous Q)
    (he : ∀ x ∈ closure S, x ∈ S ↔ 0 < Q x) :
    MeasurableSet S ∧ ∀ g : X → ℝ, (∃ b : ℝ, 0 < b ∧ ∀ x, Q x ≤ b → g x = 0) →
      HasCompactSupport (g ∘ (Subtype.val : S → X)) := by
  have hs : S = closure S ∩ {x | 0 < Q x} := by
    ext x
    exact ⟨fun hx => ⟨subset_closure hx, (he x (subset_closure hx)).mp hx⟩,
      fun hx => (he x hx.1).mpr hx.2⟩
  constructor
  · rw [hs]
    exact isClosed_closure.measurableSet.inter (isOpen_lt continuous_const hc).measurableSet
  rintro g ⟨b, hb, hg⟩
  let K : Set S := {x | b ≤ Q x.val}
  have hk : IsCompact K := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have him : Subtype.val '' K = closure S ∩ {x | b ≤ Q x} := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨subset_closure u.property, hu⟩
      intro hx
      exact ⟨⟨x, (he x hx.1).mpr (hb.trans_le hx.2)⟩, hx.2, rfl⟩
    rw [him]
    exact (isClosed_closure.inter (isClosed_le continuous_const hc)).isCompact
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  exact le_of_not_ge (fun h => hx (hg x.val h))

private lemma piece_sum {m : ℕ} {B C : ℝ} (hc : 0 ≤ C)
    (q a : Fin m → ℝ) (hq : ∀ l, q l ∈ Icc 0 B) (ha : ∀ l, |a l| ≤ C) :
    ‖∑ l, q l * a l‖ ≤ (m : ℝ) * (B * C) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm (l : Fin m) : ‖q l * a l‖ ≤ B * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq l).1]
    exact (mul_le_mul_of_nonneg_left (ha l) (hq l).1).trans
      (mul_le_mul_of_nonneg_right (hq l).2 hc)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ => hterm l)

/-- The bound is at fixed positive radius. All functions on the measured
piece are transported through the same measurable inclusion. -/
theorem native_disc_marking_piece : nativeDiscMarkingPieceContract := by
  intro F _ _ _ Y _ _ _ _ _ h k V hV hW X _ _ _ _ _ σ S j hj o n t ht ht' htest
  obtain ⟨μ, hμ, rfl, d, P, hP, hp, hboundary, T, R, hloc, hpiece⟩ := htest
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x => ‖P (V x)‖ ^ 2) := by
    intro y
    obtain ⟨Z, hz⟩ := section_lifts V hW y
    exact section_smooth V hV P d hP hp y Z hz.self_of_nhds.2.2 (hz.mono fun _ h' => h'.1)
  have hpos (x) (hx : x ∈ closure S) : x ∈ S ↔ 0 < ‖P (V (j x))‖ ^ 2 := by
    rw [hboundary x hx]
    exact ⟨fun hn => pow_pos (norm_pos_iff.mpr hn) _, fun hq he => by simp [he] at hq⟩
  obtain ⟨hS, hsupport⟩ := piece_support S _ (hs.continuous.comp hj) hpos
  have hi := MeasurableEmbedding.subtype_coe hS
  let E₀ := fun f : S → ℝ => Function.extend Subtype.val f (fun _ => (0 : ℝ))
  have hext (f : S → ℝ) (x : S) : E₀ f x.val = f x :=
    Subtype.val_injective.extend_apply _ _ _
  refine ⟨d, P, hP, hp, hi.ae_map_iff.mpr ?_, fun i g => E₀ (T i g),
    fun i => E₀ (R i), ?_, hi.ae_map_iff.mpr ?_⟩
  · exact ae_of_all _ fun x => (hboundary x.val (subset_closure x.property)).mp x.property
  case refine_3 =>
    filter_upwards [hpiece] with x hx
    simp only [hext]
    exact hx
  obtain ⟨hZ, C, hC, hcmp, _⟩ := native_disc_marking_comparison.{_, _, 0} h V hV hW
  intro i
  obtain ⟨hR, hT, hgreen⟩ := hloc i
  let B := (1 + i.val * (1 / t ^ 2)) ^ n / (n + 1 : ℝ)
  let w := V o
  let N := EuclideanSpace ℂ (Fin (n + 1))
  have hframe : ∀ᵐ x ∂μ,
      ∃ (G : N → Y) (p : N) (v : Fin (n + 1) → N) (q : Fin (n + 1) → ℝ),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x.val ∧
        (∀ l, q l ∈ Icc 0 B) ∧ (∀ l, pullbackMetricCoefficients h G p (v l) (v l) ≤ C) ∧
        R i x = (∑ l, q l * pullbackMetricCoefficients h G p (v l) (v l)) ∧
        ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
          T i f x = ∑ l, q l * nativeDiscLevi (f ∘ G) p (v l) := by
    filter_upwards [hpiece] with x hx
    obtain ⟨G, p, hG, he, hinj, hcof⟩ := hx
    have hpos (u : N) (hu : u ≠ 0) : 0 < pullbackMetricCoefficients h G p u u := by
      dsimp only [pullbackMetricCoefficients_apply]
      apply h.pos
      intro hz
      exact hu (hinj (hz.trans (_root_.map_zero _).symm))
    obtain ⟨Z, hz, hloc⟩ := hZ (G p)
    have hcomp : ContDiffAt ℂ 2 (Z ∘ G) p :=
      contMDiffAt_iff_contDiffAt.mp ((hz.of_le (by simp)).comp p hG)
    obtain ⟨L, hL, hLp, hg, hd⟩ :=
      tangent_normalize (V ∘ G) (Z ∘ G) p (hV _) hcomp (hG.continuousAt.eventually hloc)
    have hLp' : L p = V (j x.val) := hLp.trans (congrArg V he)
    have hn := (congrArg norm hLp').trans (hV _)
    have hh := hcmp G p L hG hL hn (hg.mono fun _ hy => hy.1)
    have htr := hcof L hL hLp' hg
    let D := fderiv ℂ L p
    have hi : Function.Injective D := by
      intro u v huv
      by_contra hne
      have h₀ := (hpos _ (sub_ne_zero.mpr hne)).trans_le (hh (u - v))
      have hz₀ : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
      change 0 < C * ‖D (u - v)‖ ^ 2 at h₀
      simp [hz₀] at h₀
    obtain ⟨v, hv, horth⟩ := tangent_preimages (n := n) (by simp) D hi w
    let δ := 1 - (1 - t ^ 2) * ‖inner ℂ w (V (j x.val))‖ ^ 2
    let a := 1 / δ
    let b := (δ - (1 - t ^ 2) * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ ^ 2
    let z := (1 + i.val * a) ^ n / (n + 1 : ℝ)
    let y := (1 + i.val * b) / (1 + i.val * a) * z
    let q : Fin (n + 1) → ℝ := Fin.cons z (fun _ => y)
    have hperp : inner ℂ (V (j x.val)) (D (v 0)) = 0 := by rw [← hLp']; exact hd _
    have hzy : z ∈ Icc 0 B ∧ y ∈ Icc 0 B := square_weights (V (j x.val)) (D (v 0)) w
      (hV _) (hv.1 0) (hV _) hperp ht ht' i.val (Nat.cast_nonneg _) n
    refine ⟨G, p, v, q, hG, he, ?_, ?_, ?_, ?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact hzy.1
      | succ l => simpa only [q, Fin.cons_succ] using hzy.2
    · intro l
      have hu : ‖D (v l)‖ = 1 := hv.1 l
      exact (hh (v l)).trans_eq (by change C * ‖D (v l)‖ ^ 2 = C; rw [hu, one_pow, mul_one])
    · rw [Fin.sum_univ_succ]
      simp only [q, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      exact (htr v hv horth i).1
    intro f hf
    rw [Fin.sum_univ_succ]
    simp only [q, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
    exact (htr v hv horth i).2 f hf
  refine ⟨hi.integrable_map_iff.mpr ?_, ?_, ?_⟩
  · simp only [Function.comp_def, hext]
    apply Integrable.of_bound hR.aestronglyMeasurable ((↑(n + 1) : ℝ) * (B * C))
    filter_upwards [hframe] with x hx
    obtain ⟨G, p, v, q, _, _, hq, hh, hr, _⟩ := hx
    rw [hr]
    apply piece_sum hC.le _ _ hq
    intro l
    have hl : 0 ≤ pullbackMetricCoefficients h G p (v l) (v l) := metric_inner_self_nonneg h _ _
    rw [abs_of_nonneg hl]
    exact hh l
  · intro f g hf hg
    obtain ⟨D, hd, hD⟩ := weightCost_compact h g hg univ isCompact_univ
    have hgi : Integrable (T i g) μ := by
      apply Integrable.of_bound (hT g hg).aestronglyMeasurable
        ((↑(n + 1) : ℝ) * (B * (D * C)))
      filter_upwards [hframe] with x hx
      obtain ⟨G, p, v, q, hG, _, hq, hh, _, htr⟩ := hx
      rw [htr g hg]
      apply piece_sum (mul_nonneg hd hC.le) _ _ hq
      intro l
      refine le_trans ?_ ((hD G p hG (mem_univ _) (v l)).trans
        (mul_le_mul_of_nonneg_left (hh l) hd))
      exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    apply hi.integrable_map_iff.mpr
    simp only [Function.comp_def, hext]
    obtain ⟨D', hD'⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact hgi.bdd_mul ((hf.continuous.comp (hj.comp continuous_subtype_val)).aestronglyMeasurable)
      (ae_of_all _ fun x => hD' _ (mem_univ _))
  rintro f g hf hg ⟨b, hb, hzero⟩
  rw [hi.integral_map, hi.integral_map]
  simp only [hext]
  exact hgreen f g hf hg (hsupport (g ∘ j) ⟨b, hb, fun x => hzero (j x)⟩)

end DifferentialGeometry.PDE.RicciFlow
end
