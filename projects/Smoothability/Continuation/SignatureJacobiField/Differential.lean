import Continuation.SignatureJacobiField.Exponential

/-! The original exponential variation is its actual differential on the original domain. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

theorem radialJacobiField_eq_mfderiv_expMap
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p) :
    radialJacobiField (I := I) g p x w t =
      mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v))
        (t • x) (t • w) := by
  have hfun : (fun s : ℝ =>
      expMap (I := I) g p (show TangentSpace I p from t • (x + s • w))) =
      (fun s : ℝ => expMap (I := I) g p
        (show TangentSpace I p from t • x + s • (t • w))) := by
    funext s
    apply congrArg (fun v : E =>
      expMap (I := I) g p (show TangentSpace I p from v))
    module
  have h := mfderiv_expMap_add_smul (I := I) g p (t • x) (t • w) 0
    (by simpa only [zero_smul, add_zero] using! ht)
  rw [radialJacobiField_eq, hfun]
  have hfoot : (t • x + (0 : ℝ) • (t • w) : E) = t • x := by simp
  have hCLM : (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v))
      (t • x + (0 : ℝ) • (t • w)) : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v))
        (t • x) : E →L[ℝ] E) := by
    rw [hfoot]
  exact h.trans (congrArg (fun L : E →L[ℝ] E => L (t • w)) hCLM)

theorem radialJacobiField_one
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p) :
    radialJacobiField (I := I) g p x w 1 =
      mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x w := by
  have h := radialJacobiField_eq_mfderiv_expMap (I := I) g p x w 1
    (by simpa only [one_smul] using! hx)
  have hCLM : (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v))
      ((1 : ℝ) • x) : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v))
        x : E →L[ℝ] E) := by rw [one_smul]
  exact h.trans ((congrArg (fun L : E →L[ℝ] E => L ((1 : ℝ) • w)) hCLM).trans
    (congrArg
      (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x)
      (one_smul ℝ w)))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
