/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingBlowups
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.RicciLimit.ComponentSplittingPrefixMeasures
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalPrefixBlowupMeasures

/-! Original native prefix measures and actual all-index blowup families. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private theorem choose_eventual_with_default {α β : Type*} {L : Filter α}
    {P : α → β → Prop} {Q : β → Prop} (b : β) (hb : Q b)
    (h : ∀ᶠ i in L, ∃ b, Q b ∧ P i b) :
    ∃ f : α → β, (∀ i, Q (f i)) ∧ ∀ᶠ i in L, P i (f i) := by
  classical
  let f (i : α) := if hi : ∃ b, Q b ∧ P i b then Classical.choose hi else b
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ b, Q b ∧ P i b
    · simpa only [f, dite_eq_left hi] using (Classical.choose_spec hi).1
    · simpa only [f, dite_eq_right hi] using hb
  · filter_upwards [h] with i hi
    simpa only [f, dite_eq_left hi] using (Classical.choose_spec hi).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Construct the original native prefix measures first. Actual nonempty
failure sets above their weighted singular scales then produce radii and
all-index normalizations, with explicit native blowup measures and singular
scale at most one. Good splitting and failed-unit conclusions remain eventual;
no reindexing or separately supplied transformed measure family is assumed. -/
theorem exists_native_componentSplitting_blowups
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 0 < Module.finrank ℝ E)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hu : ∀ i, IsComponentSplittingOnBall (g i) (u i) (o i) 2 (δ i))
    (x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (o i) 1) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let w := fun i (h : SmoothRiemannianMetric I (M i))
        (v : Fin k → M i → ℝ) (ℓ : Fin (k + 1)) (y : M i) =>
      letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨h.toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
          mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖;
    ∃ σ : ∀ i, Fin (k + 1) → SignedMeasure (M i),
      (∀ i ℓ, IsFiniteMeasure (σ i ℓ).variation ∧
        (σ i ℓ).variation (riemannianBallOf (g i) (o i) 2)ᶜ = 0 ∧
        ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
          tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (x i) (1 / 2) →
          (∫ y, w i (g i) (u i) ℓ y * ΔG (g i) φ y
            ∂riemannianVolumeMeasure I (M i) (g i)) = ∫ᵛ y, φ y ∂<•σ i ℓ) ∧
      let s := fun i => variationSingularScale (riemannianBallOf (g i) (x i))
        (fun ℓ => (σ i ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
          (fun y => ENNReal.ofReal (w i (g i) (u i) ℓ y))) (δ i) (1 / 2);
      ∀ {ε : ℝ}, 0 < ε →
      (∀ i, (componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε).Nonempty) →
      ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
        (A : ℕ → Matrix (Fin k) (Fin k) ℝ)
        (B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ),
        (∀ i, r i ∈ componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε) ∧
        Tendsto r atTop (𝓝 0) ∧ Tendsto (fun i => 1 / (2 * r i)) atTop atTop ∧
        (∀ i, (A i).IsLowerTriangular ∧ (∀ j, 0 < A i j j) ∧ B i 2 = 1) ∧
        let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2)
          (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i);
        let v := fun i j y => ∑ b, A i j b * ((r i)⁻¹ * (u i b y - u i b (x i)));
        let τ := fun i (ℓ : Fin (k + 1)) =>
          (∏ b : Fin ℓ.val, A i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)
            (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) •
            (((r i)⁻¹ ^ Module.finrank ℝ E * r i ^ 2) • σ i ℓ);
        (∀ i, RiemannianMetricComplete (g' i) ∧
          ricciBoundedBelowOn (g' i) (riemannianBallOf (g' i) (x i) (r i)⁻¹)
            (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2) ∧
          (∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i j)
              (riemannianBallOf (g' i) (x i) (r i)⁻¹) ∧
            (∀ y ∈ riemannianBallOf (g' i) (x i) (r i)⁻¹,
              laplacian (LeviCivita (g' i)) (g' i) (v i j) y = 0) ∧ v i j (x i) = 0) ∧
          (∀ ℓ, IsFiniteMeasure (τ i ℓ).variation ∧
            ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
              tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g' i) (x i) (1 / (2 * r i)) →
              (∫ y, w i (g' i) (v i) ℓ y * ΔG (g' i) φ y
                ∂riemannianVolumeMeasure I (M i) (g' i)) = ∫ᵛ y, φ y ∂<•τ i ℓ) ∧
          variationSingularScale (riemannianBallOf (g' i) (x i))
            (fun ℓ => (τ i ℓ).variation)
            (fun ℓ => (riemannianVolumeMeasure I (M i) (g' i)).withDensity
              (fun y => ENNReal.ofReal (w i (g' i) (v i) ℓ y))) (δ i) (1 / (2 * r i)) ≤ 1) ∧
        ∀ᶠ i in atTop,
          (¬∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
            (∀ j, 0 < C j j) ∧ IsComponentSplittingOnBall (g' i)
              (fun j y => ∑ b, C j b * v i b y) (x i) 1 ε) ∧
          ∀ R ∈ Icc (2 : ℝ) (1 / (2 * r i)), (B i R).IsLowerTriangular ∧
            (∀ j, 0 < B i R j j) ∧ IsComponentSplittingOnBall (g' i)
              (fun j y => ∑ b, B i R j b * v i b y) (x i) R ε := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let w := fun i (h : SmoothRiemannianMetric I (M i))
      (v : Fin k → M i → ℝ) (ℓ : Fin (k + 1)) (y : M i) =>
    letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨h.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
        mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖
  have hex (i : ℕ) := (hu i).exists_prefix_laplacians_on_ball (hg i)
    (show (0 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) by positivity)
    (fun y hy z => hRic i y (riemannianBallOf_mono (g i) (o i)
      (by norm_num : (2 : ℝ) ≤ 3) hy) z)
    (hx i) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  choose σ hσ using hex
  dsimp only
  refine ⟨σ, hσ, ?_⟩
  let s := fun i => variationSingularScale (riemannianBallOf (g i) (x i))
    (fun ℓ => (σ i ℓ).variation)
    (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
      (fun y => ENNReal.ofReal (w i (g i) (u i) ℓ y))) (δ i) (1 / 2)
  intro ε hε hfail
  obtain ⟨r, hr, hrfail, hrzero, hcap, hgood⟩ :=
    exists_componentSplitting_blowup_normalizations M g hg o hn hRic u δ hδzero
      hu x hx s hε hfail
  let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i)
  let P := fun i (d : Matrix (Fin k) (Fin k) ℝ × (ℝ → Matrix (Fin k) (Fin k) ℝ)) =>
    let v := fun j y => ∑ b, d.1 j b * ((r i)⁻¹ * (u i b y - u i b (x i)))
    (¬∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
      (∀ j, 0 < C j j) ∧ IsComponentSplittingOnBall (g' i)
        (fun j y => ∑ b, C j b * v b y) (x i) 1 ε) ∧
    ∀ R ∈ Icc (2 : ℝ) (1 / (2 * r i)), (d.2 R).IsLowerTriangular ∧
      (∀ j, 0 < d.2 R j j) ∧ IsComponentSplittingOnBall (g' i)
        (fun j y => ∑ b, d.2 R j b * v b y) (x i) R ε
  let Q := fun d : Matrix (Fin k) (Fin k) ℝ × (ℝ → Matrix (Fin k) (Fin k) ℝ) =>
    d.1.IsLowerTriangular ∧ (∀ j, 0 < d.1 j j) ∧ d.2 2 = 1
  have hdefault : Q (1, fun _ => 1) := by
    refine ⟨?_, ?_, rfl⟩
    · intro i j hij
      have hne : i ≠ j := by
        intro h
        subst j
        exact lt_irrefl _ hij
      simp [hne]
    · intro j
      simp
  have hevent : ∀ᶠ i in atTop, ∃ d, Q d ∧ P i d := by
    filter_upwards [hgood] with i hi
    obtain ⟨_, _, A, B, hAt, hAp, hB, _, hbad, hfamily⟩ := hi
    exact ⟨(A, B), ⟨hAt, hAp, hB⟩, hbad, hfamily⟩
  obtain ⟨d, hd, hevent⟩ := choose_eventual_with_default (1, fun _ => 1) hdefault hevent
  let A := fun i => (d i).1
  let B := fun i => (d i).2
  let v := fun i j y => ∑ b, A i j b * ((r i)⁻¹ * (u i b y - u i b (x i)))
  refine ⟨r, hr, A, B, hrfail, hrzero, hcap, hd, ?_, hevent⟩
  intro i
  have hgeometry := (hu i).blowup_geometry (hg i) (hx i) (hRic i) (hr i) (A i)
  refine ⟨hgeometry.1, hgeometry.2.1, hgeometry.2.2, ?_⟩
  have hU : IsOpen (riemannianBallOf (g i) (x i) (1 / 2)) :=
    isOpen_lt (continuous_riemannianEDist (g i) (x i)) continuous_const
  have hsub : riemannianBallOf (g i) (x i) (1 / 2) ⊆
      riemannianBallOf (g i) (o i) 2 := by
    intro y hy
    have hh := ENNReal.add_lt_add
      (show riemannianEDistOf (g i) (o i) (x i) < ENNReal.ofReal 1 from hx i)
      (show riemannianEDistOf (g i) (x i) y < ENNReal.ofReal (1 / 2) from hy)
    have hc : ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact (riemannianEDistOf_triangle (g i) (o i) (x i) y).trans_lt (hh.trans_le hc)
  have ht := original_prefix_laplacians_centered_blowup (g i) (x i) (hr i)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (u i) (fun j => u i j (x i))
    (A i) (hd i).1 (hd i).2.1 hU
    (fun j => ((hu i).smooth j).mdifferentiableOn (by simp) |>.mono hsub)
    (fun t _ ht => riemannianBallOf_mono (g i) (x i) ht.le)
    (σ i) (fun ℓ => (hσ i ℓ).1) (fun ℓ => (hσ i ℓ).2.2)
  have hcap_eq : (1 / 2 : ℝ) / r i = 1 / (2 * r i) := by field_simp
  have hball : riemannianBallOf (g' i) (x i) (1 / (2 * r i)) =
      riemannianBallOf (g i) (x i) (1 / 2) := by
    have hh := riemannianBallOf_scaleMetric ((r i)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i) (x i) (1 / 2)
    rw [Real.sqrt_sq (inv_nonneg.mpr (hr i).le)] at hh
    simpa only [show (r i)⁻¹ * (1 / 2) = 1 / (2 * r i) by field_simp] using hh
  constructor
  · intro ℓ
    refine ⟨(ht.1 ℓ).1, ?_⟩
    intro φ hc hs
    exact (ht.1 ℓ).2 φ hc (by rwa [hball] at hs)
  · have hscale := ht.2 (δ i)
    rw [hcap_eq] at hscale
    exact hscale.le.trans ((div_le_one (hr i)).2 (hrfail i).2.2.1)
end DifferentialGeometry
