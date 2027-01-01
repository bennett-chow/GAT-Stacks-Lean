import Continuation.SignatureRadialRecursion.VariableAlong
import Continuation.SignatureNormalDensity.Jacobian

/-! # Differentiating Jacobian-weighted radial alternating transport -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

@[simp] theorem radialTransportAlternatingSection_add
    (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (a b : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p (a + b) y =
      radialTransportAlternatingSection g p a y + radialTransportAlternatingSection g p b y := by
  classical
  unfold radialTransportAlternatingSection
  split
  · ext w
    rfl
  · exact (zero_add _).symm

@[simp] theorem radialTransportAlternatingSection_smul
    (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (c : ℝ) (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p (c • a) y =
      c • radialTransportAlternatingSection g p a y := by
  classical
  unfold radialTransportAlternatingSection
  split
  · ext w
    rfl
  · exact (smul_zero c).symm

/-- The variable-input derivative law for actual radial parallel transport,
weighted by the inverse square root of the normal Jacobian. Its division-free
form remains valid at the center and at both ends of the radial segment. -/
theorem radialTransportAlternatingSection_derivAlongWithin_jacobianWeight
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {k : ℕ} {a : ℝ → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1) t) :
    normalJacobian g p (t • (v : E)) •
        ((LeviCivita g).alternating k).derivAlongWithin (fun s => expMap g p (s • v))
          (fun s => (Real.sqrt (normalJacobian g p (s • (v : E))))⁻¹ •
            radialTransportAlternatingSection g p (a s) (expMap g p (s • v)))
          (Icc (0 : ℝ) 1) t +
      (derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
        (Icc (0 : ℝ) 1) t / 2) •
        ((Real.sqrt (normalJacobian g p (t • (v : E))))⁻¹ •
          radialTransportAlternatingSection g p (a t) (expMap g p (t • v))) =
      Real.sqrt (normalJacobian g p (t • (v : E))) •
        radialTransportAlternatingSection g p (derivWithin a (Icc (0 : ℝ) 1) t)
          (expMap g p (t • v)) := by
  let J : ℝ → ℝ := fun s => normalJacobian g p (s • (v : E))
  let w : ℝ := Real.sqrt (J t)
  have hn : ‖t • (v : E)‖ < expMapC2Radius g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : 0 < J t := normalJacobian_pos g p
    (mem_expMapDiffeo_source_of_norm_lt_radius g p hn)
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : w ^ 2 = J t := Real.sq_sqrt hpos.le
  have hJ : DifferentiableAt ℝ J t := by
    have hball : t • (v : E) ∈ Metric.ball 0 (expMapC2Radius g p) := by simpa using hn
    have h := (contDiffOn_normalJacobian g p).contDiffAt (Metric.isOpen_ball.mem_nhds hball)
    exact (h.comp t (contDiff_id.smul contDiff_const).contDiffAt).differentiableAt (by simp)
  have hd := (((Real.hasDerivAt_sqrt hpos.ne').comp t hJ.hasDerivAt).inv hw)
  change HasDerivAt (fun s : ℝ => (Real.sqrt (J s))⁻¹)
    (-(1 / (2 * w) * deriv J t) / w ^ 2) t at hd
  have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
  have hderiv := hd.hasDerivWithinAt.derivWithin huniq
  have hJderiv := hJ.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  erw [CovariantDerivative.derivAlongWithin_smul _ hd.differentiableAt.differentiableWithinAt
    (radialTransportAlternatingSection_mdifferentiableWithinAt_variable g p hv ht ha),
    radialTransportAlternatingSection_derivAlongWithin_variable g p hv ht ha]
  change J t • (w⁻¹ • radialTransportAlternatingSection g p
      (derivWithin a (Icc (0 : ℝ) 1) t) (expMap g p (t • v)) +
    derivWithin (fun s => (Real.sqrt (J s))⁻¹) (Icc (0 : ℝ) 1) t •
      radialTransportAlternatingSection g p (a t) (expMap g p (t • v))) +
    (derivWithin J (Icc (0 : ℝ) 1) t / 2) •
      (w⁻¹ • radialTransportAlternatingSection g p (a t) (expMap g p (t • v))) = _
  rw [hderiv, hJderiv, smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
  have hc : J t * (-(1 / (2 * w) * deriv J t) / w ^ 2) +
      (deriv J t / 2) * w⁻¹ = 0 := by rw [← hsq]; field_simp [hw]; ring
  have hc' : J t * w⁻¹ = w := by rw [← hsq]; field_simp [hw]
  rw [hc, zero_smul, add_zero, hc']

end DifferentialGeometry.Geometry.Riemannian.Variation
