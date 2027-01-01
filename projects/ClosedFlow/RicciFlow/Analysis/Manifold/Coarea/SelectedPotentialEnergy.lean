/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.CommonTimeTwoScalarFibers
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarFiberEnergy
import RicciFlow.Analysis.Manifold.PotentialCutoffEnergy

/-! # Actual cutoff-gradient energy on the selected regular fiber

Both inclusions and their induced metrics are constructed from the selected
levels. Their composition is proved isometric. Positivity of the original
Gram Jacobian follows from successive regularity. The only geometric bound
required on a patch is an UPPER bound for that Jacobian.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    MeasurableSpace {x : X // p x} := borel _
private local instance {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    BorelSpace {x : X // p x} := ⟨rfl⟩

/-- On the SAME selected fiber, coarea energy gives actual intrinsic fourth
energy of `exp(-θ/4)`. The volume, inclusion isometry, gradient projection,
exponential chain rule and positive Gram determinant are all derived. -/
theorem RegularTimeTwoScalarFiber.cutoff_fourth_energy_le
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber g f h w T L) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ)
    (hw : ∀ x, w z.time x = ENNReal.ofReal
      (normGradSqFun (g z.time) θ x ^ 2 * Real.exp (-θ x)))
    {A : Set {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}}
    (hA : MeasurableSet A) {Jmax : ℝ}
    (hupper : ∀ x ∈ A, Real.sqrt
      (spatialTwoScalarGram (g z.time) (f z.time) (h z.time) x.1.1).det ≤ Jmax) :
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let _ : CompactSpace {x : M // f z.time x = z.first} :=
      isCompact_iff_compactSpace.mp
        (isClosed_eq z.firstSmooth.continuous continuous_const).isCompact
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let _ : CompactSpace {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      isCompact_iff_compactSpace.mp
        (isClosed_eq (z.secondSmooth.continuous.comp continuous_subtype_val)
          continuous_const).isCompact
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    (∫⁻ x in A, ENNReal.ofReal
      (normGradSqFun gFiber (fun x => Real.exp (-θ x.1.1 / 4)) x ^ 2)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (M := {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}) gFiber) ≤
      (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) * L := by
  let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
  let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
  let _ : CompactSpace {x : M // f z.time x = z.first} :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq z.firstSmooth.continuous continuous_const).isCompact
  let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
  let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
    z.secondSmooth.comp
      (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n))
      {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
    regularLevelChartedSpace hhL z.second z.secondRegular
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
    regularLevelIsManifold hhL z.second z.secondRegular
  let _ : CompactSpace {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (z.secondSmooth.continuous.comp continuous_subtype_val)
          continuous_const).isCompact
  let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
    regularLevelMetric gL hhL z.second z.secondRegular
  let Fiber := {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second}
  let ι₁ : {x : M // f z.time x = z.first} → M := Subtype.val
  let ι₂ : Fiber → {x : M // f z.time x = z.first} := Subtype.val
  let ι : Fiber → M := ι₁ ∘ ι₂
  let jac := fun x : Fiber => Real.sqrt
    (spatialTwoScalarGram (g z.time) (f z.time) (h z.time) x.1.1).det
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := Fiber) gFiber
  have hι₁ := contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular
  have hι₂ := contMDiff_regularLevelInclusion hhL z.second z.secondRegular
  have hι : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ ι := hι₁.comp hι₂
  have hmetric (x : Fiber) (v v' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
      (g z.time).inner (ι x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ι x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ι x v') = gFiber.inner x v v' := by
    change _ = (g z.time).inner (ι x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ι₁ x.1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι₂ x v))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ι₁ x.1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ι₂ x v'))
    rw [show ι = ι₁ ∘ ι₂ from rfl,
      mfderiv_comp x (hι₁.mdifferentiable (by simp) x.1) (hι₂.mdifferentiable (by simp) x)]
    rfl
  have hjac (x : Fiber) : 0 < jac x := by
    have hfirst := (metricGradientNorm_pos_iff_mfderiv_ne_zero (g z.time)
      z.firstSmooth x.1.1).mpr (z.firstRegular x.1.1 x.1.2)
    have hsecond := (metricGradientNorm_pos_iff_mfderiv_ne_zero gL hhL x.1).mpr
      (z.secondRegular x.1 x.2)
    exact (mul_pos hfirst hsecond).trans_eq
      (gradient_norm_mul_regularLevel_eq_sqrt_gram (g z.time) z.firstSmooth
        z.secondSmooth z.first z.firstRegular x.1)
  have hfull : (∫⁻ x : Fiber, w z.time (ι x) / ENNReal.ofReal (jac x) ∂μ) ≤ L :=
    (lintegral_two_scalar_fiber_volume_eq_gram_energy (g z.time) z.firstSmooth
      z.secondSmooth z.first z.firstRegular z.second z.secondRegular (w z.time)).le.trans
        z.energy_lt.le
  have hp :=
    lintegral_potential_cutoff_gradient_fourth_le_inverse_jacobian_energy
      μ
      (g z.time) gFiber hA (fun x _ => hι.mdifferentiable (by simp) x)
      (fun x _ => hθ.mdifferentiable (by simp) (ι x)) (fun x _ => hmetric x)
      jac (fun x hx => ⟨hjac x, hupper x hx⟩)
  have hpatch : (∫⁻ x in A, ENNReal.ofReal
      (normGradSqFun (g z.time) θ (ι x) ^ 2 * Real.exp (-θ (ι x))) /
        ENNReal.ofReal (jac x) ∂μ) ≤ L := by
    simp_rw [← hw]
    exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans hfull
  exact hp.trans (mul_le_mul_right hpatch _)

end RicciFlow.Analysis.Manifold.Coarea
