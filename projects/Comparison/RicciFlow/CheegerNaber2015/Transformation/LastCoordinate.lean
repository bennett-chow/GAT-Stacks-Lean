/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingGradient
import RicciFlow.CheegerNaber2015.Transformation.PrefixMixed
import RicciFlow.CheegerNaber2015.Transformation.WedgeOscillation
import RicciFlow.CheegerNaber2015.Transformation.MixedReference
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.CorrectedComponentSplitting

/-!
# The last coordinate of an expanding splitting

In Section 3.2 of Cheeger–Naber, the mixed unit-ball means and full wedge mean
give a single lower triangular correction per original manifold. Improving
normalizations of the prefix and an upper bound of one for Definition 1.30
imply that these explicit corrections split on every fixed ball.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory Matrix

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- From improving prefix splittings, the geometric singular-scale bound supplies an
explicit positive triangular correction that splits the full map with arbitrarily small
error on each fixed positive-radius ball. The matrix uses the mixed means on the unit
ball and the full wedge mean on the radius-two reference ball. -/
theorem exists_pos_last_coordinate_correction_of_improving_prefix
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
      {v : ∀ i, Fin (k + 1) → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
      (h : IsExpandingSplittingFamily g o scale v B η),
      HasImprovingReferenceSplittings g o (fun i (a : Fin k) => v i a.castSucc) →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) →
      (∀ i, h.singularScale i (δ i) ≤ 1) →
      let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      let μ := fun i R => (riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]
      let c := fun i (a : Fin k) => ∫ y, (g i).inner y (gradFun (g i) (v i a.castSucc) y)
        (gradFun (g i) (v i (Fin.last k)) y) ∂μ i 1
      let m := fun i => ∫ y, differentialWedgeNorm (g i) (v i) y ∂μ i 2
      let A := fun i => Matrix.lastRowCorrection (c i) (m i)⁻¹
      ∀ R : ℝ, 0 < R → ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
        (A i).IsLowerTriangular ∧ (∀ j, 0 < A i j j) ∧
        IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A i a b * v i b y) (o i) R e := by
  obtain ⟨ηw, hηw, hwε, _, hwedge⟩ :=
    exists_pos_wedge_oscillation_of_singularScale (I := I) hn (Nat.succ_pos k) hε
  obtain ⟨ηm, hηm, hmw, _, hmixed⟩ := exists_pos_mixed_oscillation_of_improving_prefix
    (I := I) hn k hηw
  obtain ⟨η, hη, hηm', hη1, hgrowth⟩ := exists_pos_expanding_splitting_gradient_growth
    (I := I) hn (Nat.succ_pos k) (θ := 1) zero_lt_one hηm
  refine ⟨η, hη, hηm'.trans (hmw.trans hwε), hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g o scale v B h hp δ hδ hδzero hs
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let ball := fun i => riemannianBallOf (g i) (o i)
  let μ := fun i R => (riemannianVolumeMeasure I (M i) (g i))[|ball i R]
  let u := fun i (a : Fin k) => v i a.castSucc
  let f := fun i => v i (Fin.last k)
  let c := fun i (a : Fin k) => ∫ y, (g i).inner y (gradFun (g i) (u i a) y)
    (gradFun (g i) (f i) y) ∂μ i 1
  let F := fun i => differentialWedgeNorm (g i) (v i)
  let m := fun i => ∫ y, F i y ∂μ i 2
  let A := fun i => Matrix.lastRowCorrection (c i) (m i)⁻¹
  let κ := fun i => ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2
  have hκ : ∀ i, 0 ≤ κ i := fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hκzero : Tendsto κ atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := ((Module.finrank ℝ E - 1 : ℕ) : ℝ))).mul (h.scale_zero.pow 2)
  have hG (R : ℝ) := hgrowth h R
  have hgeom (R : ℝ) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (ball i R) (-κ i) ∧
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a) (ball i R)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (ball i R) ∧
      (∀ a y, y ∈ ball i R → laplacian (LeviCivita (g i)) (g i) (u i a) y = 0) ∧
      ∀ y ∈ ball i R, laplacian (LeviCivita (g i)) (g i) (f i) y = 0 := by
    filter_upwards [h.tendsto_harmonicity_radius.eventually (eventually_ge_atTop R)] with i hi
    have hsub := riemannianBallOf_mono (g i) (o i) hi
    refine ⟨?_, fun a => (h.smooth i a.castSucc).mono hsub, (h.smooth i (Fin.last k)).mono hsub,
      fun a y hy => h.harmonic i a.castSucc y (hsub hy),
      fun y hy => h.harmonic i (Fin.last k) y (hsub hy)⟩
    simpa only [κ, neg_mul] using ricciBoundedBelowOn_mono hsub (h.ricci i)
  have hbound (R : ℝ) : ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ x ∈ ball i R,
      (∀ a, Real.sqrt (normGradSqFun (g i) (u i a) x) ≤ C) ∧
      Real.sqrt (normGradSqFun (g i) (f i) x) ≤ D := by
    have hpos : 0 ≤ 2 * (max 2 R) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      linarith [le_max_left (2 : ℝ) R]
    refine ⟨_, _, hpos, hpos, ?_⟩
    filter_upwards [hG R] with i hi x hx
    exact ⟨fun a => hi x hx a.castSucc, hi x hx (Fin.last k)⟩
  have hmoment : ∀ᶠ i in atTop, ∀ a, MemLp (fun x => (g i).inner x
      (gradFun (g i) (u i a) x) (gradFun (g i) (f i) x)) 2 (μ i 1) ∧
      (∫ x, ((g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (f i) x)) ^ 2
        ∂μ i 1) ≤ 16 ^ 2 := by
    filter_upwards [hgeom 1, hG 1] with i hi hb a
    have hb' : ∀ y ∈ ball i 1, ∀ j, Real.sqrt (normGradSqFun (g i) (v i j) y) ≤ 4 := by
      norm_num only [Real.rpow_one, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at hb
      exact hb
    simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using
      gradient_pairing_second_moment_on_ball (g i) (h.complete i) (o i) zero_lt_one
        (by norm_num : (0 : ℝ) ≤ 4) (hi.2.1 a) hi.2.2.1
        (fun x hx => hb' x hx a.castSucc) (fun x hx => hb' x hx (Fin.last k))
  have hwed := hwedge (h.mono (hηm'.trans hmw)) hδ hδzero hs
  have hmix := hmixed (h.mono hηm') hp
  have hsnoc (i : ℕ) : Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i) = v i :=
    Fin.snoc_init_self (v i)
  let F₀ := fun i => differentialWedgeNorm (g i) (Fin.snoc (α := fun _ => M i → ℝ) (u i) (f i))
  let m₀ := fun i => ∫ y, F₀ i y ∂μ i 2
  have heF : F₀ = F := funext fun i => congrArg (differentialWedgeNorm (g i)) (hsnoc i)
  have hem : m₀ = m := congrArg (fun W => fun i => ∫ y, W i y ∂μ i 2) heF
  have hμ (i : ℕ) {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (μ i R) :=
    isProbabilityMeasure_cond_riemannianBall (g i) (h.complete i) (o i) hR
  have hc := eventually_componentSplitting_after_reference_last_correction
    M g h.complete o hn κ hκ hκzero u f (C := 16) (by norm_num) (δ := 1 / 2) (by norm_num)
    (fun R _ => hgeom R) (fun R _ => hbound R) (fun i => μ i 1) (fun i => μ i 2)
    (fun i => hμ i zero_lt_one) (fun i => hμ i (by norm_num)) hmoment
  specialize hc (by
    change ∀ᶠ i in atTop, Integrable (F₀ i) (μ i 2) ∧ (∫ y, |F₀ i y - 1| ∂μ i 2) ≤ 1 / 2
    rw [heF]
    exact hwed.1.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
    (fun R hR a b => h.prefix_gram hp R hR a b)
    (fun R hR a => (hmix a (Fin.last k) R hR).2) (by
      change ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ y, ‖F₀ i y - m₀ i‖ₑ ^ 2 ∂μ i R) atTop (𝓝 0)
      rw [heF, hem]
      exact fun R hR => (hwed.2 2 (by norm_num) R hR).2)
  change ∀ R : ℝ, 0 < R → ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
    (A i).IsLowerTriangular ∧ (∀ j, 0 < A i j j) ∧
    IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A i a b * v i b y) (o i) R e
  intro R hR e he
  filter_upwards [hc R hR e he] with i hi
  obtain ⟨ht, hpos, hsplit⟩ := hi
  change (Matrix.lastRowCorrection (c i) (m₀ i)⁻¹).IsLowerTriangular at ht
  change ∀ a, 0 < Matrix.lastRowCorrection (c i) (m₀ i)⁻¹ a a at hpos
  change IsComponentSplittingOnBall (g i) (Fin.snoc (α := fun _ => M i → ℝ) (u i)
    (fun y => (m₀ i)⁻¹ * (f i y - ∑ a, c i a * u i a y))) (o i) R e at hsplit
  rw [hem] at ht hpos hsplit
  refine ⟨ht, hpos, ?_⟩
  have heq : (fun a y => ∑ b, A i a b * v i b y) =
      Fin.snoc (α := fun _ => M i → ℝ) (u i)
        (fun y => (m i)⁻¹ * (f i y - ∑ a, c i a * u i a y)) := by
    funext a y
    have hrow := Matrix.lastRowCorrection_mulVec (c i) (m i)⁻¹
      (fun a => u i a y) (f i y)
    have hpnt : Fin.snoc (fun a => u i a y) (f i y) = fun a => v i a y :=
      Fin.snoc_init_self (fun a => v i a y)
    rw [hpnt] at hrow
    change (A i *ᵥ fun b => v i b y) a = _
    rw [congrFun hrow a]
    refine Fin.lastCases ?_ (fun a => ?_) a <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [heq]
  exact hsplit

end DifferentialGeometry
