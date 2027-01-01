/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.NativeRankOneSplitting
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.NativeComponentSplittingBlowups
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianSingularScale
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Actual scalar splitting sequences have no persistent failures above their native scales. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- For original scalar splitting maps with errors tending to zero, every
fixed positive target tolerance eventually admits positive scalar normalizations
at all positive half-ball radii above the actual native singular scale.
The native representative is arbitrary subject to its original local tests. -/
theorem eventually_scalarSplitting_above_native_singularScale
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (u : ∀ i, Fin 1 → M i → ℝ) (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hu : ∀ i, IsComponentSplittingOnBall (g i) (u i) (o i) 2 (δ i))
    (x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (o i) 1) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let w := fun i (ℓ : Fin 2) (y : M i) =>
      letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
          mfderiv I 𝓘(ℝ, ℝ) (u i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖;
    ∀ σ : ∀ i, Fin 2 → SignedMeasure (M i),
    (∀ i ℓ, ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
      tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (x i) (1 / 2) →
      (∫ y, w i ℓ y * ΔG (g i) φ y ∂riemannianVolumeMeasure I (M i) (g i)) =
        ∫ᵛ y, φ y ∂<•σ i ℓ) →
    let s := fun i => variationSingularScale (riemannianBallOf (g i) (x i))
      (fun ℓ => (σ i ℓ).variation)
      (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
        (fun y => ENNReal.ofReal (w i ℓ y))) (δ i) (1 / 2);
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ R : ℝ,
      0 < R → R ≤ 1 / 2 → s i ≤ R → ∃ A : ℝ, 0 < A ∧
        IsComponentSplittingOnBall (g i) (fun (_ : Fin 1) y => A * u i 0 y) (x i) R ε := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσ ε hε
  let w := fun i (ℓ : Fin 2) (y : M i) =>
    letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
        mfderiv I 𝓘(ℝ, ℝ) (u i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖
  let s := fun i => variationSingularScale (riemannianBallOf (g i) (x i))
    (fun ℓ => (σ i ℓ).variation)
    (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
      (fun y => ENNReal.ofReal (w i ℓ y))) (δ i) (1 / 2)
  obtain ⟨η, hη, hηε, _, hscalar⟩ := exists_pos_native_scalar_splitting_tolerance
    (I := I) hn hε
  by_contra hnot
  obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hnot)
  obtain ⟨τ, hτ, hblow⟩ := exists_native_componentSplitting_blowups
    (fun i => M (ns i)) (fun i => g (ns i)) (fun i => hg (ns i)) (fun i => o (ns i))
    (by omega) (fun i => hRic (ns i)) (fun i => u (ns i))
    (fun i => δ (ns i)) (hδzero.comp hns) (fun i => hu (ns i))
    (fun i => x (ns i)) (fun i => hx (ns i))
  let t := fun i => variationSingularScale (riemannianBallOf (g (ns i)) (x (ns i)))
    (fun ℓ => (τ i ℓ).variation)
    (fun ℓ => (riemannianVolumeMeasure I (M (ns i)) (g (ns i))).withDensity
      (fun y => ENNReal.ofReal (w (ns i) ℓ y))) (δ (ns i)) (1 / 2)
  have hrep (i : ℕ) : t i = s (ns i) := by
    apply variationSingularScale_eq_of_local_laplacian_scaling
      (g (ns i)) (w (ns i)) (w (ns i)) (fun _ => 1) (fun _ => by norm_num)
      (isOpen_lt (continuous_riemannianEDist (g (ns i)) (x (ns i))) continuous_const)
      (fun _ _ _ => (one_mul _).symm) (σ (ns i)) (τ i)
      (hσ (ns i)) (fun ℓ => (hτ i ℓ).2.2)
    intro R _ hR
    exact ⟨(isOpen_lt (continuous_riemannianEDist (g (ns i)) (x (ns i)))
      continuous_const).measurableSet,
      riemannianBallOf_mono (g (ns i)) (x (ns i)) hR.le⟩
  have hfail (i : ℕ) :
      (componentSplittingFailureRadii (g (ns i)) (u (ns i)) (x (ns i)) (t i) η).Nonempty := by
    by_contra hnone
    apply hbad i
    intro R hR hRhalf hsR
    have hnormal : ∃ C : Matrix (Fin 1) (Fin 1) ℝ, C.IsLowerTriangular ∧
        (∀ j, 0 < C j j) ∧ IsComponentSplittingOnBall (g (ns i))
          (fun j y => ∑ b, C j b * u (ns i) b y) (x (ns i)) R η := by
      by_contra hC
      exact hnone ⟨R, hR, hRhalf, by simpa only [hrep i] using hsR, hC⟩
    obtain ⟨C, _, hCp, hCs⟩ := hnormal
    refine ⟨C 0 0, hCp 0, ?_⟩
    have he : (fun j y => ∑ b, C j b * u (ns i) b y) =
        (fun (_ : Fin 1) y => C 0 0 * u (ns i) 0 y) := by
      funext j y
      rw [Subsingleton.elim j (0 : Fin 1)]
      simp only [Fin.sum_univ_one]
    rw [he] at hCs
    exact hCs.mono hηε
  obtain ⟨r, hr, A, B, _, hrzero, _, hAlg, hgeo, hevent⟩ := hblow hη hfail
  let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr (hr i))) (g (ns i))
  let v := fun i j y => ∑ b, A i j b * ((r i)⁻¹ * (u (ns i) b y - u (ns i) b (x (ns i))))
  let τ' := fun i (ℓ : Fin 2) =>
    (∏ b : Fin ℓ.val, A i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)
      (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) •
      (((r i)⁻¹ ^ Module.finrank ℝ E * r i ^ 2) • τ i ℓ)
  have hclose := hscalar (fun i => M (ns i)) g' (fun i => (hgeo i).1)
    (fun i => x (ns i)) r hr hrzero (fun i => (hgeo i).2.1) v
    (fun i j => ((hgeo i).2.2.1 j).1)
    (fun i j => ((hgeo i).2.2.1 j).2.1)
    B (fun i => (hAlg i).2.2) (hevent.mono fun _ hi => hi.2)
    (fun i => δ (ns i)) (fun i => (hu (ns i)).tolerance_pos.le) (hδzero.comp hns)
    τ' (fun i ℓ => ((hgeo i).2.2.2.1 ℓ).1)
    (fun i ℓ => ((hgeo i).2.2.2.1 ℓ).2) (fun i => (hgeo i).2.2.2.2)
  let m := fun i => ∫ y, Real.sqrt (normGradSqFun (g' i) (v i 0) y)
    ∂(riemannianVolumeMeasure I (M (ns i)) (g' i))[|riemannianBallOf (g' i) (x (ns i)) 2]
  obtain ⟨i, hi, hmi, hsplit⟩ :=
    (hevent.and (hclose.1.and (hclose.2 1 (by norm_num) η hη))).exists
  apply hi.1
  refine ⟨fun _ _ => (m i)⁻¹, ?_, fun _ => hmi.2.1, ?_⟩
  · intro a b hab
    exact (lt_irrefl a (Subsingleton.elim b a ▸ hab)).elim
  · simpa only [Fin.sum_univ_one, m, v] using hsplit

end DifferentialGeometry
