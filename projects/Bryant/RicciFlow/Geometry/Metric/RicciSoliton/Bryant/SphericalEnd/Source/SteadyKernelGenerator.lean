/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPositiveEnergy
import RicciFlow.Analysis.Heat.BlowUpChart

/-!
# The infinitesimal generator of the actual stationary transition probabilities

For a smooth bounded test with bounded first and second generator iterates,
a quadratic time barrier controls the uniform first-order Taylor remainder.
The argument uses the noncompact comparison theorem, including when the
test has either sign.
-/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

private theorem integral_le_taylor_barrier (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (φ ψ : C^∞⟮I₄, M; ℝ⟯) (hψ : ∀ x, weightedLaplacian g (-f) φ x = ψ x)
    {A B C : ℝ} (hφ : ∀ x, |φ x| ≤ A) (h₁ : ∀ x, |ψ x| ≤ B)
    (h₂ : ∀ x, weightedLaplacian g (-f) ψ x ≤ C) (hC : 0 ≤ C)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (x : M) :
    let h := (t : ℝ) - s
    ∫ y, φ y ∂(backwardProbabilityIn e t x s : Measure M) ≤ φ x + h * ψ x + C * h^2 / 2 := by
  let : ConnectedSpace M := H.connected
  obtain ⟨E,hE,hen⟩ := H.exists_positive_hamiltonEnergy
  let b : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let h := fun r : ℝ => r - (b : ℝ)
  let V := fun r => ContMDiffMap.const A + φ + (h r) • ψ +
    ContMDiffMap.const (C * (h r)^2 / 2)
  let U := ContMDiffMap.const (I := I₄) (I' := 𝓘(ℝ)) (M := M) (n := ∞) A + φ
  let δ := fun r y => ψ y + C * h r
  have hd (r : ℝ) (y : M) : HasDerivAt (fun z => V z y) (δ r y) r := by
    have h' : HasDerivAt h 1 r := (hasDerivAt_id r).sub_const (b : ℝ)
    change HasDerivAt (fun z => A + φ y + h z * ψ y + C * (h z)^2 / 2) _ r
    convert (((h'.mul_const (ψ y)).const_add (A + φ y)).add
      (((h'.pow 2).const_mul C).div_const 2)) using 1
    dsimp [δ]
    ring
  have hc : Continuous (fun z : ℝ × M => V z.1 z.2) := by
    change Continuous (fun z : ℝ × M => A + φ z.2 + h z.1 * ψ z.2 + C * (h z.1)^2 / 2)
    exact ((continuous_const.add (φ.contMDiff.continuous.comp continuous_snd)).add
      ((continuous_fst.sub continuous_const).mul (ψ.contMDiff.continuous.comp continuous_snd))).add
      ((continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)).div_const 2)
  have hs : Icc (b : ℝ) t ⊆ Iio 0 := fun r hr => hr.2.trans_lt t.property
  have hcomp (η : C^∞⟮I₄, M; ℝ⟯) (hη : HasCompactSupport (η : M → ℝ)) (hη₀ : ∀ y, 0 ≤ η y)
      (hηU : ∀ y, η y ≤ U y) : ∫ y, η y ∂(backwardProbabilityIn e t x s : Measure M) ≤ V t x := by
    rw [integral_backwardProbabilityIn e t x s η.contMDiff.continuous]
    apply steady_kernelEvolution_le_supersolution g f H.complete H.steady (Real.sqrt_nonneg E)
      (fun y => (hen y).trans (Real.sq_sqrt hE.le).symm) H.scalar_nonneg he b t s.property hs
      V δ hc.continuousOn ?_ (fun r _ y => (hd r y).hasDerivWithinAt) ?_
      η.contMDiff hη hη₀ ?_ _ (right_mem_Icc.mpr s.property.le) x
    · refine ⟨-B * h t,fun r hr y => ?_⟩
      have hy := (abs_le.mp (h₁ y)).1
      have hφy := (abs_le.mp (hφ y)).1
      have hB : 0 ≤ B := (abs_nonneg (ψ y)).trans (h₁ y)
      have h₀ : 0 ≤ h r := sub_nonneg.mpr hr.1
      have hrt : h r ≤ h t := sub_le_sub_right hr.2 _
      change -B * h t ≤ A + φ y + h r * ψ y + C * (h r)^2 / 2
      nlinarith only [hφy,mul_le_mul_of_nonneg_left hy h₀,
        mul_le_mul_of_nonneg_left hrt hB,mul_nonneg hC (sq_nonneg (h r))]
    · intro r hr y
      dsimp only [V]
      rw [weightedLaplacian_add,weightedLaplacian_add,weightedLaplacian_add,
        weightedLaplacian_const_smul,weightedLaplacian_const,weightedLaplacian_const,
        zero_add,add_zero,hψ]
      change ψ y + h r * _ ≤ ψ y + C * h r
      rw [mul_comm C]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h₂ y) (sub_nonneg.mpr hr.1.le))
    · intro y
      change η y ≤ (A + φ y) + h b * ψ y + C * (h b)^2 / 2
      simpa [h] using (show η y ≤ A + φ y from hηU y)
  have hU (y : M) : U y = A + φ y := rfl
  have cmp := integral_le_of_smooth_compact_minorants (backwardProbabilityIn e t x s) U
    (fun y => (hU y) ▸ (by linarith only [(abs_le.mp (hφ y)).1]))
    (C := A + A) (fun y => (hU y) ▸ (by linarith only [(abs_le.mp (hφ y)).2])) hcomp
  let μ := (backwardProbabilityIn e t x s : Measure M)
  have hi : Integrable (fun y => φ y) μ := Integrable.of_bound
    φ.contMDiff.continuous.aestronglyMeasurable A (.of_forall fun y => hφ y)
  change (∫ y, A + φ y ∂μ) ≤ A + φ x + h t * ψ x + C * (h t)^2 / 2 at cmp
  rw [integral_add (integrable_const A) hi,integral_const,probReal_univ,smul_eq_mul,one_mul] at cmp
  change (∫ y, φ y ∂μ) ≤ φ x + h t * ψ x + C * (h t)^2 / 2
  linarith only [cmp]

/-- The actual row has generator the drifted Laplacian, uniformly in its
physical point, with an explicit second order remainder. -/
theorem SmoothCylindricalModel.abs_integral_sub_generator_le (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (φ ψ : C^∞⟮I₄, M; ℝ⟯) (hψ : ∀ x, weightedLaplacian g (-f) φ x = ψ x)
    {A B C : ℝ} (hφ : ∀ x, |φ x| ≤ A) (h₁ : ∀ x, |ψ x| ≤ B)
    (h₂ : ∀ x, |weightedLaplacian g (-f) ψ x| ≤ C)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (x : M) :
    let h := (t : ℝ) - s
    |(∫ y, φ y ∂(backwardProbabilityIn e t x s : Measure M)) - φ x - h * ψ x| ≤ C * h^2 / 2 := by
  let h := (t : ℝ) - s
  let μ := (backwardProbabilityIn e t x s : Measure M)
  have hC := (abs_nonneg _).trans (h₂ x)
  have hub := integral_le_taylor_barrier H he φ ψ hψ hφ h₁
    (fun y => (le_abs_self _).trans (h₂ y)) hC t s x
  have hlb := integral_le_taylor_barrier H he ((-1:ℝ) • φ) ((-1:ℝ) • ψ)
    (fun y => by rw [weightedLaplacian_const_smul,hψ]; rfl)
    (fun y => by simpa using hφ y) (fun y => by simpa using h₁ y)
    (fun y => by
      rw [weightedLaplacian_const_smul]
      linarith only [(abs_le.mp (h₂ y)).1]) hC t s x
  change (∫ y, φ y ∂μ) ≤ φ x + h * ψ x + C*h^2/2 at hub
  change (∫ y, -1 * φ y ∂μ) ≤ -1 * φ x + h * (-1 * ψ x) + C*h^2/2 at hlb
  simp only [neg_one_mul,integral_neg] at hlb
  apply abs_le.mpr
  constructor <;> linarith only [hub,hlb]

end BryantBlueprint
