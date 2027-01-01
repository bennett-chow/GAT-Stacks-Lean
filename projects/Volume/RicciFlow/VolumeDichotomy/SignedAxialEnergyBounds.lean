/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGaussian
import RicciFlow.VolumeDichotomy.SignedNormalFrame

/-! # Hilbert–Schmidt estimates for the axial covariant derivative and Yano flux -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A four-frame estimate for an arbitrary endomorphism in the physical metric,
including its trace and its quadratic trace. Symmetry of the derivative is unnecessary. -/
theorem signed_four_frame_endomorphism_bounds (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (e : Fin 4 → TangentSpace I x)
    (ho : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    let X := Real.sqrt (∑ i, g.inner x (A (e i)) (A (e i)))
    (∀ V, Real.sqrt (g.inner x (A V) (A V)) ≤ 4*X*Real.sqrt (g.inner x V V)) ∧
      |LinearMap.trace ℝ (TangentSpace I x) A| ≤ 4*X ∧
      |LinearMap.trace ℝ (TangentSpace I x) (A*A)| ≤ 16*X^2 := by
  classical
  intro X
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg (a b : TangentSpace I x) : g.inner x a b = Inner.inner ℝ a b := by
    rw [← TangentMetricData.inner_eq (tangentMetricData (I := I) g x) a b]
    exact (MetricFiberData.toCore_inner D a b).symm
  have hnorm (a : TangentSpace I x) : Real.sqrt (g.inner x a a) = ‖a‖ := by
    rw [hg,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg a)]
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hrow (i : Fin 4) : ‖A (e i)‖ ≤ X := by
    rw [← hnorm]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (fun j _ => metric_inner_self_nonneg g x (A (e j)))
      (Finset.mem_univ i))
  have he (i : Fin 4) : ‖e i‖ = 1 := by rw [← hnorm,ho]; simp
  have hcs (a b : TangentSpace I x) : |g.inner x a b| ≤ ‖a‖*‖b‖ := by
    simpa only [← hnorm] using SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
      g x a b
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin,← hdim]
    rfl
  have hA (V : TangentSpace I x) : ‖A V‖ ≤ 4*X*‖V‖ := by
    have hrep := congrArg A (Riemannian.expand_orthonormal g x hcard e ho V)
    simp only [map_sum,map_smul] at hrep
    calc ‖A V‖ = _ := congrArg norm hrep
         _ ≤ ∑ i, ‖g.inner x (e i) V • A (e i)‖ := norm_sum_le _ _
         _ ≤ ∑ _i : Fin 4, ‖V‖*X := by
           apply Finset.sum_le_sum
           intro i _
           rw [norm_smul,Real.norm_eq_abs]
           exact mul_le_mul (by simpa only [he,one_mul] using hcs (e i) V) (hrow i)
             (norm_nonneg _) (norm_nonneg _)
         _ = _ := by simp; ring
  have htrace (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) B = ∑ i, g.inner x (B (e i)) (e i) := by
    have hh := trace_eq_ortho_sum g x B (fun j => e (finCongr hdim j)) (fun i j => by
      simpa only [Equiv.apply_eq_iff_eq] using ho (finCongr hdim i) (finCongr hdim j))
    exact hh.trans ((finCongr hdim).sum_comp (fun i => g.inner x (B (e i)) (e i)))
  refine ⟨fun V => by simpa only [hnorm] using hA V,?_,?_⟩
  · rw [htrace]
    calc _ ≤ ∑ i, |g.inner x (A (e i)) (e i)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _i : Fin 4, X := Finset.sum_le_sum fun i _ =>
           (hcs _ _).trans (by simpa only [he,mul_one] using hrow i)
         _ = _ := by simp
  · rw [htrace]
    calc _ ≤ ∑ i, |g.inner x ((A*A) (e i)) (e i)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _i : Fin 4, 4*X*X := by
           apply Finset.sum_le_sum
           intro i _
           have hh := (hA (A (e i))).trans (mul_le_mul_of_nonneg_left (hrow i) (by positivity))
           exact (hcs _ _).trans (by rw [he,mul_one]; exact hh)
         _ = _ := by simp; ring

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The same energy as in the signed rotation estimate bounds all the undifferentiated
axial test coefficients, including the absolute value of the quadratic trace defect. -/
theorem signed_axial_flux_energy_bounds (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (n : SmoothTangentField (I := I) (M := M))
    (x : M) (hn : g.inner x (n x) (n x) = 1) :
    let A := (metricCov g (fun y => n y) x).toLinearMap
    let e := signedDifferentiationFrame g hdim x
    let X := Real.sqrt (∑ i, g.inner x (A (e i x)) (A (e i x)))
    let q := projectedEvolutionFieldDerivative g n n x
    let Y := axialYanoFlux g n x
    |axialDivergence g n x| ≤ 4*X ∧ Real.sqrt (g.inner x q q) ≤ 4*X ∧
      |LinearMap.trace ℝ (TangentSpace I x) (A*A)-(axialDivergence g n x)^2| ≤ 32*X^2 ∧
      Real.sqrt (g.inner x Y Y) ≤ 8*X := by
  intro A e X q Y
  obtain ⟨hA,htr,hsq⟩ := signed_four_frame_endomorphism_bounds g hdim x
    (fun i => e i x) (signedDifferentiationFrame_orthonormal g hdim x) A
  change |axialDivergence g n x| ≤ 4*X at htr
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hq : Real.sqrt (g.inner x q q) ≤ 4*X := by
    have hh := hA (n x)
    rw [hn,Real.sqrt_one,mul_one] at hh
    exact hh
  have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr htr
  rw [sq_abs] at h₂
  refine ⟨htr,hq,?_,?_⟩
  · have h := abs_sub_le (LinearMap.trace ℝ (TangentSpace I x) (A*A)) 0 ((axialDivergence g n x)^2)
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg (axialDivergence g n x))] at h
    linarith only [h,hsq,h₂]
  have hflux := Riemannian.sqrt_inner_add_le g x q ((-(axialDivergence g n x)) • n x)
  rw [Riemannian.sqrt_inner_smul,abs_neg,hn,Real.sqrt_one,mul_one,
    neg_smul,← sub_eq_add_neg] at hflux
  change Real.sqrt (g.inner x (q-axialDivergence g n x • n x) (q-axialDivergence g n x • n x)) ≤ _
  linarith only [hflux,hq,htr]

end RicciFlow.VolumeDichotomy
