import Continuation.SignatureJacobiField.Differential

/-! Scaling and linearity of the original exponential variation field. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma radialJacobi_scale
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ) :
    radialJacobiField (I := I) g p x w t =
      radialJacobiField (I := I) g p (t • x) (t • w) 1 := by
  have hfun :
      (fun s : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from t • (x + s • w)) : M)) =
      fun s : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from (1 : ℝ) • (t • x + s • (t • w))) : M) := by
    funext s
    apply congrArg (fun v : E =>
      (expMap (I := I) g p (show TangentSpace I p from v) : M))
    module
  unfold radialJacobiField
  rw [hfun]
  rfl

theorem radialJacobiField_smul_smul
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (c t : ℝ) :
    radialJacobiField g p (c • x) (c • w) t = radialJacobiField g p x w (c * t) := by
  have h₁ := radialJacobi_scale (I := I) g p (c • x) (c • w) t
  have h₂ := radialJacobi_scale (I := I) g p x w (c * t)
  have hx : t • (c • x) = (c * t) • x := by rw [smul_smul, mul_comm t c]
  have hw : t • (c • w) = (c * t) • w := by rw [smul_smul, mul_comm t c]
  have hmid := congrArg₂ (fun a b : E => (radialJacobiField (I := I) g p a b 1 : E)) hx hw
  exact h₁.trans (hmid.trans h₂.symm)

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

/-- The original variation field is linear in its initial variation on the exponential domain. -/
theorem radialJacobiField_sum_smul {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p)
    (c : ι → ℝ) (w : ι → E) :
    radialJacobiField g p x (∑ i, c i • w i) t =
      ∑ i, c i • radialJacobiField g p x (w i) t := by
  let D : E →L[ℝ] TangentSpace I (radialCurve g p x t) :=
    mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap g p (show TangentSpace I p from v)) (t • x)
  have hJ (v : E) : radialJacobiField g p x v t = D (t • v) :=
    radialJacobiField_eq_mfderiv_expMap g p x v t ht
  have hinput : t • (∑ i, c i • w i) = ∑ i, c i • (t • w i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm t (c i) (w i)
  have hD : D (t • ∑ i, c i • w i) = ∑ i, c i • D (t • w i) := by
    rw [hinput, map_sum]
    simp only [map_smul]
  have hlast : (∑ i, c i • D (t • w i)) =
      ∑ i, c i • radialJacobiField g p x (w i) t := by
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => c i • z) (hJ (w i)).symm
  exact (hJ _).trans (hD.trans hlast)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
