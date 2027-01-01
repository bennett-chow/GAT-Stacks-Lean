/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRotationCoercivity
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # The normal loss in eigenline derivative coercivity

The projection convention is Chow et al., GSM206,
`tex/Chapter-5-Hypersurfaces.tex`, equations `Tang Proj` and
`Induced Cov Deriv Embedded Hyp`. Here the induced distribution connection
allows every ambient differentiation direction.
-/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Pythagoras for the actual normal-complement projection. -/
theorem normalComplementProjection_normSq (g : SmoothRiemannianMetric I M)
    (x : M) (ν V : TangentSpace I x) (hν : g.inner x ν ν = 1) :
    g.inner x V V =
      g.inner x (normalComplementProjection g x ν V) (normalComplementProjection g x ν V) +
        (g.inner x V ν) ^ 2 := by
  simp only [normalComplementProjection, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  rw [hν, g.symm x ν V]
  ring

omit [T2Space M] in
/-- Exact derivative decomposition for a genuinely horizontal field. The
normal component is produced by differentiating local horizontality. -/
theorem horizontal_derivative_normSq_decomposition (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M) (V : TangentSpace I x)
    (hν : g.inner x (ν x) (ν x) = 1)
    (hn : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0) :
    g.inner x (metricCov g (fun y => n y) x V) (metricCov g (fun y => n y) x V) =
      g.inner x (normalComplementCov g (fun y => ν y) (fun y => n y) x V)
        (normalComplementCov g (fun y => ν y) (fun y => n y) x V) +
      (g.inner x (n x) (metricCov g (fun y => ν y) x V)) ^ 2 := by
  rw [normalComplementProjection_normSq g x (ν x) _ hν,
    horizontal_connection_normal_component g ν n x V hn]
  simp only [neg_sq]
  rfl

omit [T2Space M] in
/-- For a unit horizontal field, its ambient derivative differs from its
induced derivative by at most the squared derivative of the unit normal. -/
theorem horizontal_derivative_normSq_le_induced_add_normal
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M) (V : TangentSpace I x)
    (hν : g.inner x (ν x) (ν x) = 1) (hunit : g.inner x (n x) (n x) = 1)
    (hn : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0) :
    g.inner x (metricCov g (fun y => n y) x V) (metricCov g (fun y => n y) x V) ≤
      g.inner x (normalComplementCov g (fun y => ν y) (fun y => n y) x V)
        (normalComplementCov g (fun y => ν y) (fun y => n y) x V) +
      g.inner x (metricCov g (fun y => ν y) x V) (metricCov g (fun y => ν y) x V) := by
  rw [horizontal_derivative_normSq_decomposition g ν n x V hν hn]
  apply add_le_add_right
  have h := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
    (n x) (metricCov g (fun y => ν y) x V)
  rw [hunit, Real.sqrt_one, one_mul] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, Real.sq_sqrt (metric_inner_self_nonneg g x _)] at hh
  exact hh

omit [T2Space M] in
/-- Summed ambient coercivity with the precise normal derivative loss. This
transfers any proved induced rotation estimate to ambient derivatives. -/
theorem horizontal_rotation_coercive_with_normal_loss
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    {ι : Type*} (s : Finset ι) (V : ι → TangentSpace I x) {δ K : ℝ}
    (hδ : 0 ≤ δ) (hν : g.inner x (ν x) (ν x) = 1)
    (hunit : g.inner x (n x) (n x) = 1)
    (hn : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0)
    (hrotation : δ * ∑ i ∈ s,
      g.inner x (normalComplementCov g (fun y => ν y) (fun y => n y) x (V i))
        (normalComplementCov g (fun y => ν y) (fun y => n y) x (V i)) ≤ K) :
    δ * ∑ i ∈ s,
      g.inner x (metricCov g (fun y => n y) x (V i))
        (metricCov g (fun y => n y) x (V i)) -
    δ * ∑ i ∈ s,
      g.inner x (metricCov g (fun y => ν y) x (V i))
        (metricCov g (fun y => ν y) x (V i)) ≤ K := by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ s) =>
    horizontal_derivative_normSq_le_induced_add_normal g ν n x (V i) hν hunit hn
  rw [Finset.sum_add_distrib] at hs
  have hm := mul_le_mul_of_nonneg_left hs hδ
  linarith

omit [T2Space M] in
/-- A quantitative radial derivative bound yields a quadratic radial loss.
The estimate is pointwise and permits every ambient derivative direction. -/
theorem horizontal_rotation_coercive_with_radial_bound
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M) (V : TangentSpace I x)
    {δ K B : ℝ} (hδ : 0 ≤ δ) (hν : g.inner x (ν x) (ν x) = 1)
    (hunit : g.inner x (n x) (n x) = 1)
    (hn : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0)
    (hbound : Real.sqrt (g.inner x (metricCov g (fun y => ν y) x V)
      (metricCov g (fun y => ν y) x V)) ≤ B)
    (hrotation : δ * g.inner x
      (normalComplementCov g (fun y => ν y) (fun y => n y) x V)
      (normalComplementCov g (fun y => ν y) (fun y => n y) x V) ≤ K) :
    δ * g.inner x (metricCov g (fun y => n y) x V)
      (metricCov g (fun y => n y) x V) - δ * B ^ 2 ≤ K := by
  have hs := horizontal_derivative_normSq_le_induced_add_normal g ν n x V hν hunit hn
  have hb := (Real.sqrt_le_iff).mp hbound
  have hm := mul_le_mul_of_nonneg_left hs hδ
  have hmb := mul_le_mul_of_nonneg_left hb.2 hδ
  nlinarith

/-- For the actual potential-normal distribution the radial loss is bounded
by the soliton curvature estimate. The smooth representative `G.normal`
has exactly the genuine potential-normal covariant derivative at the center. -/
theorem potential_horizontal_rotation_coercive_with_radial_loss
    [I.Boundaryless] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hreg : metricScalarAt g x < f x)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (frame : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (frame i) (frame j) = if i = j then 1 else 0)
    (hnrm : frame 0 = potentialUnitNormal g f x)
    (n : SmoothTangentField (I := I) (M := M)) (V : TangentSpace I x)
    (hV : g.inner x V V = 1) (hunit : g.inner x (n x) (n x) = 1)
    (hhorizontal : (fun y => g.inner y (n y) (G.normal y)) =ᶠ[𝓝 x] fun _ => 0)
    {δ K R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R)
    (hrotation : δ * g.inner x
      (normalComplementCov g (fun y => G.normal y) (fun y => n y) x V)
      (normalComplementCov g (fun y => G.normal y) (fun y => n y) x V) ≤ K) :
    δ * g.inner x (metricCov g (fun y => n y) x V)
      (metricCov g (fun y => n y) x V) -
    δ * (2 * (Real.sqrt (normGradSqFun g f x))⁻¹ * (1/2 + 4*R)) ^ 2 ≤ K := by
  have hp : 0 < normGradSqFun g f x := by
    have hh := hn.2.2 x
    linarith
  have hb := potential_normal_derivative_norm_le_curvature hn hdim x hreg frame hON hnrm V hV hR hRm
  have hcov := congrArg (fun L => L V) (G.normal_covDerivative hp)
  have hbound : Real.sqrt (g.inner x (metricCov g (fun y => G.normal y) x V)
      (metricCov g (fun y => G.normal y) x V)) ≤
      2 * (Real.sqrt (normGradSqFun g f x))⁻¹ * (1/2 + 4*R) := by
    rw [hcov]
    exact hb
  exact horizontal_rotation_coercive_with_radial_bound g G.normal n x V hδ
    G.orthonormal_germ.self_of_nhds.1 hunit hhorizontal hbound hrotation

end RicciFlow.VolumeDichotomy
