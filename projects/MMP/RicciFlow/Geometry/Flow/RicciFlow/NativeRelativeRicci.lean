/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStaticSchwarz
import RicciFlow.Analysis.Complex.SchwarzPotentialRealization
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci
import RicciFlow.Analysis.Sobolev.VectorAdjointForm

/-! # The source Ricci product from the relative log density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

open CurvedMapEnergy
variable [T2Space M]

/-- The fixed background supplies a curvature constant. For any
other closed positive form only the relative scalar Hessian enters. -/
def nativeRelativeRicciContract : Prop :=
  ∀ (θ : DifferentialForm II M 2) (ht : IsReal11 θ) (htp : ∀ y, PosAt θ y),
    DifferentialForm.exteriorDerivative θ = 0 →
    let q := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : DifferentialForm II M 2) (ho : IsReal11 Ω)
      (hop : ∀ y, PosAt Ω y), DifferentialForm.exteriorDerivative Ω = 0 →
      let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hop
      ∀ (f : C^∞⟮II, M; ℝ⟯) (D : ℝ), 0 ≤ D →
        (∀ y, f y = Real.log (volumeRatio Ω θ y)) →
        (∀ (y : M) (v : TangentSpace II y),
          |manifoldDdc JJ f f.contMDiff y ![v, JJ y v]| ≤ D * θ y ![v, JJ y v]) →
        nativeRicciPair g q (K + D)

open private metric_bilin_bound from RicciFlow.Analysis.Sobolev.VectorAdjointForm
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

private theorem product_lower {a b r t K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (hr : |r| ≤ K * Real.sqrt a * Real.sqrt b) (ht : t ^ 2 ≤ a * b) :
    -(K * a * b) ≤ r * t := by
  have h : |t| ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs t]
    exact Real.sqrt_le_sqrt ht
  apply neg_le.mp
  apply (neg_le_abs (r * t)).trans
  rw [abs_mul]
  apply (mul_le_mul hr h (abs_nonneg _) (by positivity)).trans
  rw [show K * Real.sqrt a * Real.sqrt b * (Real.sqrt a * Real.sqrt b) =
    K * (Real.sqrt a) ^ 2 * (Real.sqrt b) ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem relative_product (g q : SmoothRiemannianMetric II M) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ (y : M) (v : TangentSpace II y), |ricciTensor g y v v| ≤ K * q.inner y v v) :
    nativeRicciPair g q K := by
  intro y v w
  have he := metric_bilin_bound (Tensor0SBundle.tangentMetricData q y).metric (ricciTensorBilin g y)
    (ricciTensor_symm g y) (h y) v w
  exact product_lower (metric_inner_self_nonneg q y v) (metric_inner_self_nonneg q y w)
    hk he (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq q y v w)

variable [CompactSpace M] [Nontrivial E]

private theorem fixed_ricci_bound (q : SmoothRiemannianMetric II M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : M) (v : TangentSpace II y),
      |ricciTensor q y v v| ≤ K * q.inner y v v := by
  let : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  obtain ⟨C, hc, h⟩ := Analysis.Elliptic.exists_uniform_riemannOp_LeviCivita_gNorm_bound q
  refine ⟨(Module.finrank ℝ E : ℝ) * Real.sqrt C, by positivity, ?_⟩
  intro y v
  have hv := metric_inner_self_nonneg q y v
  have hb (i : Fin (Module.finrank ℝ E)) :
      |q.inner y (riemannOp (LeviCivita q) y v (frame q y i) (frame q y i)) v| ≤
        Real.sqrt C * q.inner y v v := by
    have he := (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq q y
      (riemannOp (LeviCivita q) y v (frame q y i) (frame q y i)) v).trans
      (mul_le_mul_of_nonneg_right (h y v (frame q y i) (frame q y i)) hv)
    simp only [frame_orthonormal, ite_true, mul_one] at he
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hv, ← Real.sqrt_mul hc,
      sq (q.inner y v v), ← mul_assoc]
    exact Real.sqrt_le_sqrt he
  change |ricciTensorBilin q y v v| ≤ _
  rw [ricci_eq_frame_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ => hb i).trans
  simp [mul_assoc]

/-- Use the Ricci form on the ordered pair (Jv,v). Switching back
to the potential convention introduces the alternating sign. -/
theorem native_relative_ricci : nativeRelativeRicciContract (E := E) (M := M) := by
  intro θ ht htp hc q
  obtain ⟨K, hk, hK⟩ := fixed_ricci_bound q
  refine ⟨K, hk, ?_⟩
  intro Ω ho hop hco g f D hd hf hh
  have hm : MetricOfForm g Ω :=
    metricOfPositiveReal11Form_inner JJ Ω canonicalRealTangentJ_sq ho hop
  have hq : MetricOfForm q θ :=
    metricOfPositiveReal11Form_inner JJ θ canonicalRealTangentJ_sq ht htp
  apply relative_product g q _ (add_nonneg hk hd)
  intro y v
  have he := ricciFormAt_sub_eq g q Ω θ f f.contMDiff hm hq hco hc hf y (JJ y v) v
  have hr : ricciTensor g y v v =
      ricciTensor q y v v - manifoldDdc JJ f f.contMDiff y ![v, JJ y v] := by
    rw [ricciTensor_eq_neg_ricciFormAt, ricciTensor_eq_neg_ricciFormAt q]
    rw [FCapacityPotentialRicciFlowProof.form_swap _ y v (JJ y v)] at he
    linarith only [he]
  rw [hr, add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add (hK y v)
  rw [hq y v v]
  exact hh y v

end DifferentialGeometry.PDE.RicciFlow
end
