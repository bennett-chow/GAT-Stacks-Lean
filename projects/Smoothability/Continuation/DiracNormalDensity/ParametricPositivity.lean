import Continuation.DiracNormalDensity.ParametricDensity
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Positivity of the original metric density for injective parameter derivatives. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Matrix
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma paramGramMatrix_isHermitian
    (g : SmoothRiemannianMetric I M)
    (Ψ : E → M) (w : E) :
    (paramGramMatrix (I := I) g Ψ w).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  show star (paramGramMatrix (I := I) g Ψ w j i) =
    paramGramMatrix (I := I) g Ψ w i j
  simp only [paramGramMatrix_apply, star_trivial]
  exact g.symm (Ψ w)
    (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) j))
    (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))

private lemma paramGramMatrix_dotProduct_mulVec
    (g : SmoothRiemannianMetric I M)
    (Ψ : E → M) (w : E)
    (c : Fin (Module.finrank ℝ E) → ℝ) :
    star c ⬝ᵥ (paramGramMatrix (I := I) g Ψ w) *ᵥ c =
      g.inner (Ψ w)
        (∑ i, c i • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))
        (∑ j, c j • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) j)) := by
  have hexpand' :
      g.inner (Ψ w)
          (∑ i, c i • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))
          (∑ j, c j • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) j))
        = ∑ i, ∑ j, (c i * c j) *
            g.inner (Ψ w)
              (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))
              (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) j)) := by
    have hL :
        g.inner (Ψ w)
            (∑ i, c i • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))
          = ∑ i, c i •
              g.inner (Ψ w)
                (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
    rw [hL]
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [smul_apply]
    have hR :
        g.inner (Ψ w)
            (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))
            (∑ j, c j • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) j))
          = ∑ j, c j *
              g.inner (Ψ w)
                (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i))
                (mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_smul, smul_eq_mul]
    rw [hR, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hexpand']
  simp only [dotProduct, Matrix.mulVec, paramGramMatrix_apply, Pi.star_apply, star_trivial]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma paramGramMatrix_posDef_of_injective
    (g : SmoothRiemannianMetric I M)
    (Ψ : E → M)
    {w : E} (hΨ : Function.Injective (mfderiv 𝓘(ℝ, E) I Ψ w)) :
    (paramGramMatrix (I := I) g Ψ w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (paramGramMatrix_isHermitian (I := I) g Ψ w) ?_
  intro c hc
  set v : TangentSpace I (Ψ w) :=
    ∑ i, c i • mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i) with hv_def
  have heq := paramGramMatrix_dotProduct_mulVec (I := I) g Ψ w c
  rw [heq]
  have hker := LinearMap.ker_eq_bot.mpr hΨ
  have hli : LinearIndependent ℝ
      (fun i : Fin (Module.finrank ℝ E) =>
        mfderiv 𝓘(ℝ, E) I Ψ w ((chartModelBasis E) i)) := by
    change LinearIndependent ℝ
      ((mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap ∘ chartModelBasis E)
    exact (chartModelBasis E).linearIndependent.map'
      (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap hker
  have hvnz : v ≠ 0 := by
    intro hv0
    rw [Fintype.linearIndependent_iff] at hli
    have : c = 0 := funext (hli c hv0)
    exact hc this
  exact g.pos (Ψ w) v hvnz

lemma paramGramMatrix_det_pos_of_injective
    (g : SmoothRiemannianMetric I M)
    (Ψ : E → M)
    {w : E} (hΨ : Function.Injective (mfderiv 𝓘(ℝ, E) I Ψ w)) :
    0 < (paramGramMatrix (I := I) g Ψ w).det :=
  (paramGramMatrix_posDef_of_injective (I := I) g Ψ hΨ).det_pos

lemma paramDensity_pos_of_injective
    (g : SmoothRiemannianMetric I M)
    (Ψ : E → M)
    {w : E} (hΨ : Function.Injective (mfderiv 𝓘(ℝ, E) I Ψ w)) :
    0 < paramDensity (I := I) g Ψ w :=
  Real.sqrt_pos.mpr (paramGramMatrix_det_pos_of_injective (I := I) g Ψ hΨ)

/-- A genuine local diffeomorphism has positive density for the given original metric. -/
theorem paramDensity_pos_of_isLocalDiffeomorphAt (g : SmoothRiemannianMetric I M)
    {Ψ : E → M} {w : E} (hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ Ψ w) :
    0 < paramDensity g Ψ w := by
  exact paramDensity_pos_of_injective g Ψ
    (hΨ.mfderivToContinuousLinearEquiv (by simp)).injective

end DifferentialGeometry.Integral.Measure
