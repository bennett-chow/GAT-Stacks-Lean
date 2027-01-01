/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicWeakStress
import HarmonicMaps.Topology.Manifold.CompactScalarExtension
import HarmonicMaps.Geometry.Operator.LocalWeightedGradient
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-!
# Local potential tests and Hessian errors for intrinsic weak stress

Compact tests retain the original local potential, weak gradients and metric
volume. Quadratic Hessian error gives exactly the source-dimension-plus-two
pointwise and integrated bounds. No global smoothness of the potential,
source completeness, stationarity, or radial monotonicity is assumed.

Source: Chapter3, e:stationary_integrated; the V148 covariant stress-test lemma.
The actual geometric first-variation and normal-ball bridges remain separate.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless]
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- The weighted-gradient test contracts the same weak gradients with the
actual metric Hessian. No derivative of the Sobolev map is differentiated. -/
private theorem weakIntrinsicStressPairing_smul_grad_global
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {η f : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    weakIntrinsicStressPairing hu (η • fun y => gradFun g f y) x =
      η x * (weakIntrinsicEnergyDensity hu x * laplacian (LeviCivita g) g f x -
        2 * ∑ a, hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x)) +
      mvfderiv I η x (gradFun g f x) * weakIntrinsicEnergyDensity hu x -
        2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) *
          mvfderiv I f x ((hu a).weakGrad x) := by
  have hg := (gradFun_contMDiff_total g hf).mdifferentiable (by simp) x
  have he := hη.mdifferentiable (by simp) x
  have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.leibniz hg he
  have hterm (a : Fin n) :
      g.inner x ((LeviCivita g) (η • fun y => gradFun g f y) x
          ((hu a).weakGrad x)) ((hu a).weakGrad x) =
        η x * hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) +
        mvfderiv I η x ((hu a).weakGrad x) *
          mvfderiv I f x ((hu a).weakGrad x) := by
    rw [hcov]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul]
    rw [← hessFun_eq_cov_grad g hf, inner_gradFun]
    rfl
  unfold weakIntrinsicStressPairing
  rw [divergence_smul (LeviCivita g) inferInstance he hg]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change weakIntrinsicEnergyDensity hu x *
    (η x * laplacian (LeviCivita g) g f x + mvfderiv I η x (gradFun g f x)) -
    2 * (η x * ∑ a, hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) +
      ∑ a, mvfderiv I η x ((hu a).weakGrad x) * mvfderiv I f x ((hu a).weakGrad x)) = _
  ring


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

section
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

omit [SigmaCompactSpace M] in
/-- A pointwise quadratic Hessian error controls the trace error with exactly
one source dimension factor. -/
private theorem abs_laplacian_sub_dim_le_of_hessian_error
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {x : M} (hx : x ∈ U) {ε : ℝ}
    (herr : ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    |laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)| ≤
      (Module.finrank ℝ E : ℝ) * ε := by
  classical
  obtain ⟨B, hB⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have htrace : laplacian (LeviCivita g) g f x =
      ∑ i, hessFun g f x (B i) (B i) := by
    have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal g B hB
    rw [lap_eq_hess_on g hU hf hx,
      metricTracePair0SAt_eq_sum_basis g B _ hinv (hessTensorAt g f x)]
    simp [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric,
      hessTensorAt_apply]
  rw [htrace]
  have hid : (Module.finrank ℝ E : ℝ) =
      ∑ i, g.inner x (B i) (B i) := by simp [hB, hdim]
  rw [hid, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |hessFun g f x (B i) (B i) - g.inner x (B i) (B i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * g.inner x (B i) (B i) :=
      Finset.sum_le_sum fun i _ => herr (B i)
    _ = _ := by simp [hB, hdim, mul_comm]

/-- The exact intrinsic weak stress error has coefficient dimension plus two.
The target dimension does not enter this bound. -/
theorem abs_weakIntrinsicStress_hessian_error_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {x : M} (hx : x ∈ U) {ε : ℝ}
    (herr : ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    |weakIntrinsicEnergyDensity hu x *
        (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
      2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
        g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))| ≤
      ((Module.finrank ℝ E : ℝ) + 2) * ε * weakIntrinsicEnergyDensity hu x := by
  have htrace := abs_laplacian_sub_dim_le_of_hessian_error hU hf hx herr
  have hsum : |∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
      g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))| ≤
      ε * weakIntrinsicEnergyDensity hu x := by
    calc
      _ ≤ ∑ a, |hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
          g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ε * g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x) :=
        Finset.sum_le_sum fun a _ => herr ((hu a).weakGrad x)
      _ = _ := by rw [← Finset.mul_sum]; rfl
  calc
    _ ≤ |weakIntrinsicEnergyDensity hu x *
        (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ))| +
      |2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
        g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))| := abs_sub _ _
    _ = weakIntrinsicEnergyDensity hu x *
        |laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)| +
      2 * |∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
        g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (weakIntrinsicEnergyDensity_nonneg hu x),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ weakIntrinsicEnergyDensity hu x * ((Module.finrank ℝ E : ℝ) * ε) +
        2 * (ε * weakIntrinsicEnergyDensity hu x) :=
      add_le_add (mul_le_mul_of_nonneg_left htrace (weakIntrinsicEnergyDensity_nonneg hu x))
        (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by ring

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end

section
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integrable_weighted_hessian_error
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {η f : M → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Integrable (fun x => η x *
      (weakIntrinsicEnergyDensity hu x *
          (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
        2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
          g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))))
      (riemannianVolumeMeasure I M g) := by
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => gradFun g f x, gradFun_contMDiff_total g hf⟩
  have hcov := leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (LeviCivita g) Y x⟩ : TotalSpace (E →L[ℝ] E)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff Y.contMDiff.contMDiffOn
  have hLap : Continuous (laplacian (LeviCivita g) g f) :=
    (divergence_contMDiff (LeviCivita g) hcov Y).continuous
  have he : Integrable (fun x => η x * (weakIntrinsicEnergyDensity hu x *
      (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ))))
      (riemannianVolumeMeasure I M g) := by
    have hc : Continuous (fun x => η x *
        (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ))) :=
      hη.mul (hLap.sub continuous_const)
    have hs : HasCompactSupport (fun x => η x *
        (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ))) := hηc.mul_right
    have heLoc := (integrable_weakIntrinsicEnergyDensity hu).locallyIntegrable
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      heLoc.integrable_smul_left_of_hasCompactSupport hc hs
  have hq : Integrable (fun x => η x * ∑ a,
      (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
        g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)))
      (riemannianVolumeMeasure I M g) := by
    simp only [Finset.mul_sum]
    apply integrable_finsetSum
    intro a _
    have hHloc := (hu a).hasWeakGrad.locallyIntegrable_inner_smoothHom
      (hu a).memLp_grad ((LeviCivita g) Y) hT
    have hH := hHloc.integrable_smul_left_of_hasCompactSupport hη hηc
    have heA : Integrable (fun x => g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))
        (riemannianVolumeMeasure I M g) :=
      (hu a).memLp_grad.integrable_sq.congr (Eventually.of_forall fun x =>
        Real.sq_sqrt (metric_inner_self_nonneg g x ((hu a).weakGrad x)))
    have heη := heA.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hη hηc
    apply (hH.sub heη).congr
    filter_upwards [] with x
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [hessFun_eq_cov_grad g hf, g.symm x ((hu a).weakGrad x)]
    rfl
  apply (he.sub (hq.const_mul 2)).congr
  filter_upwards [] with x
  simp only [Pi.sub_apply]
  ring

/-- A support-local Hessian error integrates with exactly the coefficient
source-dimension plus two and the actual weighted Dirichlet energy. -/
private theorem abs_integral_weakIntrinsicStress_hessian_error_le_global
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {η f : M → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {ε : ℝ}
    (herr : ∀ x ∈ tsupport η, ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    let B := fun x => η x *
      (weakIntrinsicEnergyDensity hu x *
          (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
        2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
          g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)))
    Integrable B (riemannianVolumeMeasure I M g) ∧
      |∫ x, B x ∂riemannianVolumeMeasure I M g| ≤
        ((Module.finrank ℝ E : ℝ) + 2) * ε *
          ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  dsimp only
  refine ⟨integrable_weighted_hessian_error hu hη hηc hf, ?_⟩
  have heLoc := (integrable_weakIntrinsicEnergyDensity hu).locallyIntegrable
  have hweight : Integrable (fun x => |η x| * weakIntrinsicEnergyDensity hu x)
      (riemannianVolumeMeasure I M g) := by
    simpa only [smul_eq_mul] using
      heLoc.integrable_smul_left_of_hasCompactSupport hη.abs hηc.abs
  have hb (x : M) :
      ‖η x * (weakIntrinsicEnergyDensity hu x *
          (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
        2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
          g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)))‖ ≤
      (((Module.finrank ℝ E : ℝ) + 2) * ε) *
        (|η x| * weakIntrinsicEnergyDensity hu x) := by
    by_cases hx : x ∈ tsupport η
    · rw [Real.norm_eq_abs, abs_mul]
      have hb := abs_weakIntrinsicStress_hessian_error_le hu isOpen_univ hf.contMDiffOn
        (mem_univ x) (herr x hx)
      calc
        _ ≤ |η x| * (((Module.finrank ℝ E : ℝ) + 2) * ε *
            weakIntrinsicEnergyDensity hu x) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = _ := by ring
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero, abs_zero,
        mul_zero, le_refl]
  have hbInt := norm_integral_le_of_norm_le
    (hweight.const_mul (((Module.finrank ℝ E : ℝ) + 2) * ε)) (Eventually.of_forall hb)
  simpa only [Real.norm_eq_abs, integral_const_mul] using hbInt

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end

section
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The dimension-plus-two integral bound requires smoothness of the potential
only near the actual compact weight support. -/
theorem abs_integral_weakIntrinsicStress_hessian_error_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {η f : M → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {U : Set M} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {ε : ℝ}
    (herr : ∀ x ∈ tsupport η, ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    let B := fun x => η x *
      (weakIntrinsicEnergyDensity hu x *
          (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
        2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
          g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)))
    Integrable B (riemannianVolumeMeasure I M g) ∧
      |∫ x, B x ∂riemannianVolumeMeasure I M g| ≤
        ((Module.finrank ℝ E : ℝ) + 2) * ε *
          ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨F, hF, _, _, heq⟩ := Topology.exists_contMDiff_compactExtension_near hηc hU hηU hf
  have hnear (x : M) (hx : x ∈ tsupport η) : F =ᶠ[𝓝 x] f :=
    eventually_nhdsSet_iff_forall.mp heq x hx
  have hH (x : M) (hx : x ∈ tsupport η) : hessFun g F x = hessFun g f x :=
    hessFun_congr g (hnear x hx)
  have hL (x : M) (hx : x ∈ tsupport η) :
      laplacian (LeviCivita g) g F x = laplacian (LeviCivita g) g f x :=
    laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds (hηU hx))) (hnear x hx)
  have hbound := abs_integral_weakIntrinsicStress_hessian_error_le_global hu hη hηc hF
    (fun x hx v => by rw [hH x hx]; exact herr x hx v)
  have hB : (fun x => η x * (weakIntrinsicEnergyDensity hu x *
        (laplacian (LeviCivita g) g F x - (Module.finrank ℝ E : ℝ)) -
      2 * ∑ a, (hessFun g F x ((hu a).weakGrad x) ((hu a).weakGrad x) -
        g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)))) =
      (fun x => η x * (weakIntrinsicEnergyDensity hu x *
        (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
      2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
        g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)))) := by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [hL x hx, hH x hx]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  dsimp only at hbound ⊢
  rwa [hB] at hbound

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end

section
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- Construct the genuine admissible compact test from a locally smooth
potential, retaining its literal field and its pointwise covariant stress. -/
theorem exists_compact_weightedGradientTest
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {η f : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hηc : HasCompactSupport η)
    {U : Set M} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport X ∧ tsupport X ⊆ tsupport η ∧
      (∀ x, X x = η x • gradFun g f x) ∧
      ∀ x, weakIntrinsicStressPairing hu X x =
        η x * (weakIntrinsicEnergyDensity hu x * laplacian (LeviCivita g) g f x -
          2 * ∑ a, hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x)) +
        mvfderiv I η x (gradFun g f x) * weakIntrinsicEnergyDensity hu x -
          2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) *
            mvfderiv I f x ((hu a).weakGrad x) := by
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => η x • gradFun g f x,
      contMDiff_smul_gradFun_of_tsupport_subset g hη hU hηU hf⟩
  have hXc : HasCompactSupport X := hηc.smul_right
  refine ⟨X, hXc, tsupport_smul_subset_left η (fun x => gradFun g f x), fun _ => rfl, ?_⟩
  obtain ⟨F, hF, _, _, heq⟩ := Topology.exists_contMDiff_compactExtension_near hηc hU hηU hf
  have hnear (x : M) (hx : x ∈ tsupport η) : F =ᶠ[𝓝 x] f :=
    eventually_nhdsSet_iff_forall.mp heq x hx
  have hgrad (x : M) (hx : x ∈ tsupport η) : gradFun g F x = gradFun g f x := by
    rw [gradFun, gradFun, (hnear x hx).mfderiv_eq, (hnear x hx).eq_of_nhds]
    rfl
  have hvec : (η • fun x => gradFun g F x) = (X : (x : M) → TangentSpace I x) := by
    funext x
    by_cases hx : x ∈ tsupport η
    · exact congrArg (fun v => η x • v) (hgrad x hx)
    · change η x • gradFun g F x = η x • gradFun g f x
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  intro x
  rw [← hvec, weakIntrinsicStressPairing_smul_grad_global hu hη hF]
  by_cases hx : x ∈ tsupport η
  · have hL := laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds (hηU hx))) (hnear x hx)
    have hD : mvfderiv I F x = mvfderiv I f x := by
      unfold mvfderiv
      rw [(hnear x hx).mfderiv_eq, (hnear x hx).eq_of_nhds]
      rfl
    rw [hL, hessFun_congr g (hnear x hx), hgrad x hx, hD]
  · have hnearη : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    have hDη : mvfderiv I η x = 0 := by
      unfold mvfderiv
      rw [hnearη.mfderiv_eq, mfderiv_const]
      simp only [ContinuousLinearMap.comp_zero]
    simp only [image_eq_zero_of_notMem_tsupport hx, hDη, zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero, sub_zero]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
