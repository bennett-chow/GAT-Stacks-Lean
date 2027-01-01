/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalClusterGeometry
import RicciFlow.VolumeDichotomy.SectionalEvolutionHodgeProduct
import RicciFlow.VolumeDichotomy.LocalSignCanonical
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-! # Scalar normalization of an adapted frame under a chart embedding -/

noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
theorem potentialUnitNormal_positive_affine (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I, M; ℝ⟯) {a : ℝ} (ha : 0 < a) (b : ℝ) (x : M) :
    potentialUnitNormal g (fun y => a * u y + b) x = potentialUnitNormal g u x := by
  have hu := u.contMDiff.mdifferentiable (by simp) x
  have hm : MDifferentiableAt I 𝓘(ℝ) (fun y => a * u y) x :=
    mdifferentiableAt_const.mul hu
  have hg : gradFun g (fun y => a * u y + b) x = a • gradFun g u x := by
    change gradientFun _ _ _ = a • gradientFun _ _ _
    rw [gradientFun_add _ hm mdifferentiableAt_const, gradientFun_const, add_zero]
    exact gradientFun_const_smul g a hu
  rw [potentialUnitNormal, localSign_affine_normGradSq g u u.contMDiff, hg, smul_smul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]
  rfl

omit [T2Space M] in
theorem potentialUnitNormal_scaleMetric (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    {c : ℝ} (hc : 0 < c) (x : M) :
    potentialUnitNormal (scaleMetric c hc g) u x =
      (Real.sqrt c)⁻¹ • potentialUnitNormal g u x := by
  unfold potentialUnitNormal
  rw [normGradSqFun_scaleMetric, show gradFun (scaleMetric c hc g) u x = c⁻¹ • gradFun g u x
    from gradientFun_scale c hc g u x, smul_smul, smul_smul,
    Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv, mul_inv_rev, inv_inv]
  congr 1
  have hc' := (Real.sqrt_pos.mpr hc).ne'
  have h : Real.sqrt c * c⁻¹ = (Real.sqrt c)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt hc.le]
  rw [mul_assoc, h, mul_comm]

theorem pointwiseHorizontalHodgeMatrix_normalize (g : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (x : M) (b : Fin 3 → TangentSpace I x) :
    pointwiseHorizontalHodgeMatrix (scaleMetric c hc g) x (fun i => (Real.sqrt c)⁻¹ • b i) =
      c⁻¹ • pointwiseHorizontalHodgeMatrix g x b := by
  ext i j
  simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply]
  let v := ![b (horizontalHodgePair i).1, b (horizontalHodgePair i).2,
    b (horizontalHodgePair j).2, b (horizontalHodgePair j).1]
  convert! metricRm04At_scaleMetric_inv_sqrt_smul c hc g x v using 2
  ext k
  fin_cases k <;> rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- Push an adapted orthonormal basis through an isometry of the two
scalar-normalized metrics. The scalar-normalized Hodge matrix is computed in
the resulting original frame, including all four rescaling factors. -/
theorem exists_scalarSectionalFrame_of_localPull
    (G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric J N) (f : C^∞⟮J, N; ℝ⟯)
    (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (y : M) {R : ℝ} (hR : 0 < R)
    (hS : 0 < metricScalarAt g (φ y))
    (hmetric : scaleMetric R hR G = localPullMetric (scaleMetric _ hS g) φ hφ)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I y))
    (hON : ∀ i j, G.inner y (b i) (b j) = if i = j then 1 else 0)
    (hN : b 0 = potentialUnitNormal G (localPullPotential f φ hφ) y) :
    ∃ p : ScalarSectionalFrame g f, p.center = φ y ∧ p.matrix =
      R⁻¹ • pointwiseHorizontalHodgeMatrix G y (fun i => b i.succ) := by
  let c := (Real.sqrt R)⁻¹
  let L := (LinearEquiv.smulOfNeZero ℝ (TangentSpace I y) c
    (inv_ne_zero (Real.sqrt_pos.mpr hR).ne')).trans
      (hφ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
  let B := b.map L
  have he (i : Fin 4) : B i = mfderiv I J φ y (c • b i) := rfl
  let p : ScalarSectionalFrame g f := {
    center := φ y
    scalar_pos := hS
    basis := B
    orthonormal := by
      intro i j
      rw [he i, he j, ← localPullMetric_inner _ φ hφ, ← hmetric]
      exact (scaleMetric_inner_inv_sqrt_smul _ hR _ _ _ _).trans (hON i j)
    normal := by
      rw [he, hN]
      change mfderiv I J φ y ((Real.sqrt R)⁻¹ • _) = _
      rw [← potentialUnitNormal_scaleMetric _ _ hR, hmetric]
      exact potentialUnitNormal_localPull_pushforward _ f φ hφ y }
  refine ⟨p, rfl, ?_⟩
  change pointwiseHorizontalHodgeMatrix (scaleMetric _ hS g) (φ y)
    (fun i => mfderiv I J φ y (c • b i.succ)) = _
  rw [← pointwiseHorizontalHodgeMatrix_localPullMetric _ φ hφ y, ← hmetric]
  exact pointwiseHorizontalHodgeMatrix_normalize G hR y (fun i => b i.succ)

open DifferentialGeometry.PDE.RicciFlow.Soliton

variable [J.Boundaryless] [T2Space (TangentBundle J N)] [SigmaCompactSpace N] [ConnectedSpace N]

/-- Recanonicalization uses the scalar at the new point, independent of the
old basepoint's normalization. The unit centered potential normal is mapped
to the potential normal in the original scalar-normalized metric. -/
theorem exists_scalarSectionalFrame_of_canonical_chart
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s f₀ : ℝ}
    (hQ : 0 < Q) (hs : s < Q) (hf : 0 < f₀)
    (ψ : M → N) (hψ : IsLocalDiffeomorph I J ∞ ψ) (y : M)
    (hR : 0 < metricScalarAt (localSignScaledMetric hn Q hQ s) (ψ y))
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I y))
    (hON : ∀ i j, (localPullMetric (localSignScaledMetric hn Q hQ s) ψ hψ).inner y
      (b i) (b j) = if i = j then 1 else 0)
    (hN : b 0 = potentialUnitNormal (localPullMetric (localSignScaledMetric hn Q hQ s) ψ hψ)
      (localPullPotential (localSignCenteredPotential hn Q f₀ s) ψ hψ) y) :
    ∃ p : ScalarSectionalFrame g f, p.center = localSignCanonicalPoint hn (s / Q) (ψ y) ∧
      p.matrix = (metricScalarAt (localSignScaledMetric hn Q hQ s) (ψ y))⁻¹ •
        pointwiseHorizontalHodgeMatrix (localPullMetric (localSignScaledMetric hn Q hQ s) ψ hψ)
          y (fun i => b i.succ) := by
  let φ := canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 (s / Q))
  let R := metricScalarAt (localSignScaledMetric hn Q hQ s) (ψ y)
  have hz : metricScalarAt g ((φ ∘ ψ) y) = (Q - s) * R := localSign_original_scalar hn hQ hs (ψ y)
  have hS : 0 < metricScalarAt g ((φ ∘ ψ) y) := hz ▸ mul_pos (sub_pos.mpr hs) hR
  have hc := isLocalDiffeomorph_comp φ.isLocalDiffeomorph hψ
  apply exists_scalarSectionalFrame_of_localPull _ g f (φ ∘ ψ) hc y hR hS _ b hON
  · let a := (Q - s) / Real.sqrt (Q * f₀)
    let d := ((Module.finrank ℝ F : ℝ) * s / 2 - Q * f₀) / Real.sqrt (Q * f₀)
    have ha : 0 < a := div_pos (sub_pos.mpr hs) (Real.sqrt_pos.mpr (mul_pos hQ hf))
    change b 0 = potentialUnitNormal _ (localPullPotential f (φ ∘ ψ) hc) y
    rw [hN]
    exact potentialUnitNormal_positive_affine _ (localPullPotential f (φ ∘ ψ) hc) ha d y
  · rw [← localPullMetric_comp _ φ ψ φ.isLocalDiffeomorph hψ hc, ← localPullMetric_scaleMetric]
    congr 1
    apply SmoothRiemannianMetric.ext_inner
    intro w v u
    rw [scaleMetric_inner, localPullMetric_inner]
    change R * _ = (metricScalarAt g ((φ ∘ ψ) y)) * g.inner (φ w) _ _
    rw [hz]
    unfold localSignScaledMetric scalarCanonicalMetric
    rw [scaleMetric_inner, canonicalMetricFamily_eq _ _ _ _ _ (localSign_time_mem hQ hs),
      canonicalMetric_inner, ← canonicalFlowDiffeomorph_apply]
    dsimp only [φ, one_mul]
    field_simp

end RicciFlow.VolumeDichotomy
