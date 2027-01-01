/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalPrefixCentering
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalPrefixSingularScaleRescaling
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalTriangularSingularScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianTransport

/-! Explicit native prefix Laplacians of centered, scaled, triangular blow-ups. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The prefix Laplacians after centering, metric/coordinate scaling and a
positive triangular row change are explicit multiples of the original native
measures. They are finite, satisfy the actual new Laplacian test identities,
and have the original weighted singular scale divided by the length scale. -/
theorem original_prefix_laplacians_centered_blowup
    (g : SmoothRiemannianMetric I M) (o : M) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    {k : ℕ} (u : Fin k → M → ℝ) (c : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsLowerTriangular) (hpos : ∀ j, 0 < A j j)
    {U : Set M} (hU : IsOpen U) (hu : ∀ j, MDifferentiableOn I 𝓘(ℝ, ℝ) (u j) U)
    (hB : ∀ r : ℝ, 0 ≤ r → r < R → riemannianBallOf g o r ⊆ U) :
    let w (h : SmoothRiemannianMetric I M) (v : Fin k → M → ℝ)
        (ℓ : Fin (k + 1)) (x : M) :=
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun b =>
          mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) x)‖;
    let g' := scaleMetric ((a⁻¹) ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) g;
    let v := fun j x => ∑ b, A j b * (a⁻¹ * (u b x - c b));
    ∀ σ : Fin (k + 1) → SignedMeasure M,
    (∀ ℓ, IsFiniteMeasure (σ ℓ).variation) →
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w g u ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•σ ℓ) →
    let τ := fun ℓ : Fin (k + 1) =>
      (∏ b : Fin ℓ.val, A (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)
        (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) •
        (((a⁻¹) ^ Module.finrank ℝ E * a ^ 2) • σ ℓ);
    (∀ ℓ, IsFiniteMeasure (τ ℓ).variation ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        tsupport (φ : M → ℝ) ⊆ U →
        (∫ x, w g' v ℓ x * ΔG g' φ x ∂riemannianVolumeMeasure I M g') =
          ∫ᵛ x, φ x ∂<•τ ℓ) ∧
    ∀ δ : ℝ,
      variationSingularScale (riemannianBallOf g' o) (fun ℓ => (τ ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I M g').withDensity
          (fun x => ENNReal.ofReal (w g' v ℓ x))) δ (R / a) =
      variationSingularScale (riemannianBallOf g o) (fun ℓ => (σ ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
          (fun x => ENNReal.ofReal (w g u ℓ x))) δ R / a := by
  let w (h : SmoothRiemannianMetric I M) (v : Fin k → M → ℝ)
      (ℓ : Fin (k + 1)) (x : M) :=
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun b =>
        mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) x)‖
  let g' := scaleMetric ((a⁻¹) ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) g
  let u₀ := fun j x => u j x - c j
  let u₁ := fun j => a⁻¹ • u₀ j
  let v := fun j x => ∑ b, A j b * u₁ b x
  let d := (a⁻¹) ^ Module.finrank ℝ E * a ^ 2
  let b := fun ℓ : Fin (k + 1) => ∏ j : Fin ℓ.val,
    A (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)
      (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)
  have hu₀ (j : Fin k) : MDifferentiableOn I 𝓘(ℝ, ℝ) (u₀ j) U :=
    (hu j).sub mdifferentiableOn_const
  have hu₁ (j : Fin k) : MDifferentiableOn I 𝓘(ℝ, ℝ) (u₁ j) U :=
    MDifferentiableOn.const_smul a⁻¹ (hu₀ j)
  have hw₁ (ℓ : Fin (k + 1)) : EqOn (w g' u₁ ℓ)
      (fun x => (1 : ℝ) * w g u₀ ℓ x) U := by
    intro x hx
    have hd (j : Fin ℓ.val) : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (u₀ (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)) x :=
      (hu₀ _ x hx).mdifferentiableAt (hU.mem_nhds hx)
    have hh := norm_exterior_mfderiv_simultaneous_scaling g
      (sq_pos_of_pos (inv_pos.mpr ha))
      (fun j : Fin ℓ.val => u₀ (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)) x hd
    dsimp only at hh
    rw [Real.sqrt_sq (inv_nonneg.mpr ha.le)] at hh
    simpa only [one_mul] using hh
  have hwv (ℓ : Fin (k + 1)) : EqOn (w g' v ℓ) (fun x => b ℓ * w g' u₁ ℓ x) U := by
    intro x hx
    have hℓ : ℓ.val ≤ k := Nat.le_of_lt_succ ℓ.isLt
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hℓ
    have hd (j : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (u₁ j) x :=
      (hu₁ j x hx).mdifferentiableAt (hU.mem_nhds hx)
    rcases ℓ with ⟨l, hl⟩
    dsimp only [w, v, b]
    dsimp only at hm
    subst k
    simpa only using! norm_exterior_mfderiv_positive_lowerTriangular_prefix
      (l := l) (m := m) g' A hA hpos u₁ x hd
  dsimp only
  intro σ hfinite hσ
  let σ₁ := fun ℓ => d • σ ℓ
  let τ := fun ℓ => b ℓ • σ₁ ℓ
  have hσ₀ (ℓ : Fin (k + 1)) (φ : C^∞⟮I, M; ℝ⟯)
      (hc : HasCompactSupport (φ : M → ℝ)) (hs : tsupport (φ : M → ℝ) ⊆ U) :
      (∫ x, w g u₀ ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•σ ℓ := by
    simpa only [w, u₀, mfderiv_sub_const] using hσ ℓ φ hc hs
  have hσ₁ (ℓ : Fin (k + 1)) (φ : C^∞⟮I, M; ℝ⟯)
      (hc : HasCompactSupport (φ : M → ℝ)) (hs : tsupport (φ : M → ℝ) ⊆ U) :
      (∫ x, w g' u₁ ℓ x * ΔG g' φ x ∂riemannianVolumeMeasure I M g') =
        ∫ᵛ x, φ x ∂<•σ₁ ℓ := by
    have hh := signedMeasure_laplacian_scaleMetric g
      (sq_pos_of_pos (inv_pos.mpr ha)) (w g u₀ ℓ) (σ ℓ) (hσ₀ ℓ)
    have he : (Real.sqrt ((a⁻¹) ^ 2)) ^ Module.finrank ℝ E * ((a⁻¹) ^ 2)⁻¹ = d := by
      rw [Real.sqrt_sq (inv_nonneg.mpr ha.le)]
      simp only [d, inv_pow, inv_inv]
    rw [he] at hh
    simpa only [one_smul] using
      signedMeasure_laplacian_of_eqOn_mul g' (w g u₀ ℓ) (w g' u₁ ℓ) 1
        (hw₁ ℓ) (σ₁ ℓ) hh φ hc hs
  have hτ (ℓ : Fin (k + 1)) :=
    signedMeasure_laplacian_of_eqOn_mul g' (w g' u₁ ℓ) (w g' v ℓ) (b ℓ)
      (hwv ℓ) (σ₁ ℓ) (hσ₁ ℓ)
  constructor
  · intro ℓ
    refine ⟨?_, hτ ℓ⟩
    let : IsFiniteMeasure (σ ℓ).variation := hfinite ℓ
    change IsFiniteMeasure (b ℓ • (d • σ ℓ)).variation
    rw [VectorMeasure.variation_smul, VectorMeasure.variation_smul]
    infer_instance
  · intro δ
    have hball (r : ℝ) : riemannianBallOf g' o r = riemannianBallOf g o (a * r) := by
      have hh := riemannianBallOf_scaleMetric ((a⁻¹) ^ 2)
        (sq_pos_of_pos (inv_pos.mpr ha)) g o (a * r)
      rw [Real.sqrt_sq (inv_nonneg.mpr ha.le), ← mul_assoc,
        inv_mul_cancel₀ ha.ne', one_mul] at hh
      exact hh
    have hB' (r : ℝ) (hr : 0 ≤ r) (hrR : r < R / a) :
        MeasurableSet (riemannianBallOf g' o r) ∧ riemannianBallOf g' o r ⊆ U := by
      refine ⟨(isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g' o)
        continuous_const).measurableSet, ?_⟩
      rw [hball]
      exact hB (a * r) (mul_nonneg ha.le hr)
        (by simpa only [mul_comm] using (lt_div_iff₀ ha).mp hrR)
    have htri := variationSingularScale_original_prefixes_eq_of_positive_lowerTriangular
      g' u₁ A hA hpos hU hu₁ σ₁ τ hσ₁ hτ (riemannianBallOf g' o) δ (R / a) hB'
    have hscale := variationSingularScale_original_prefixes_rescale
      g o ha hR δ u₀ hU hu₀ hB σ σ₁ hσ₀ hσ₁
    have hcenter := variationSingularScale_original_prefixes_sub_const
      g u c hU σ σ hσ hσ₀ (riemannianBallOf g o) δ R (fun r hr hrR =>
        ⟨(isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o)
          continuous_const).measurableSet, hB r hr hrR⟩)
    exact htri.trans (hscale.trans (congrArg (fun s : ℝ => s / a) hcenter))
end DifferentialGeometry
