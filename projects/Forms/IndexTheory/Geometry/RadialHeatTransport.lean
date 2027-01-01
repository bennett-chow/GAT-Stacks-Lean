import IndexTheory.Connection.AlongCurveScalarProduct
import IndexTheory.Connection.RadialAlternatingTransport
import IndexTheory.Geometry.RadialHeatLeadingSection

/-! # The actual zeroth radial heat transport equation

The normal Jacobian and radial alternating transport are the canonical geometric
objects. All equations hold on their controlled radial segment, including its
center and endpoint. No kernel construction or remainder estimate is asserted.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem radial_norm (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t • (v : E)‖ < expMapC2Radius g p :=
  norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem radial_jacobian_pos (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < normalJacobian g p (t • (v : E)) :=
  normalJacobian_pos g p (mem_expMapDiffeo_source_of_norm_lt_radius g p (radial_norm g p hv ht))

private theorem radial_jacobian_differentiableAt (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s : ℝ => normalJacobian g p (s • (v : E))) t := by
  have hn : t • (v : E) ∈ Metric.ball 0 (expMapC2Radius g p) := by
    simpa only [Metric.mem_ball, dist_zero_right] using radial_norm g p hv ht
  have hJ := (contDiffOn_normalJacobian g p).contDiffAt (Metric.isOpen_ball.mem_nhds hn)
  exact (hJ.comp t (contDiff_id.smul contDiff_const).contDiffAt).differentiableAt (by simp)

private theorem leading_radial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialHeatLeadingSection g p a (expMap g p (t • v)) =
      (Real.sqrt (normalJacobian g p (t • (v : E))))⁻¹ •
        radialTransportAlternatingSection g p a (expMap g p (t • v)) := by
  unfold radialHeatLeadingSection
  erw [normalChartAt_expMap_smul g p (v : E) t
    (ball_subset_normalChartAt_target g p (radial_norm g p hv ht))]
  rfl

/-- Multiplying the actual leading coefficient by the square root of the normal
Jacobian yields a parallel section on the full controlled radial segment. -/
theorem radialHeatLeadingSection_weighted_parallel
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((LeviCivita g).alternating k).derivAlongWithin (fun s => expMap g p (s • v))
      (fun s => Real.sqrt (normalJacobian g p (s • (v : E))) •
        radialHeatLeadingSection g p a (expMap g p (s • v))) (Icc (0 : ℝ) 1) t = 0 := by
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (normalJacobian g p (s • (v : E))) •
        radialHeatLeadingSection g p a (expMap g p (s • v)) =
      radialTransportAlternatingSection g p a (expMap g p (s • v)) := by
    rw [leading_radial g p hv a hs, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (radial_jacobian_pos g p hv hs)).ne', one_smul]
  rw [((LeviCivita g).alternating k).derivAlongWithin_congr heq (heq t ht)]
  exact radialTransportAlternatingSection_derivAlongWithin_radial g p hv a ht

/-- The zeroth transport equation `J ∇ₜU₀ + (J'/2) U₀ = 0`, without a division
by time and valid at the center and both endpoints of the controlled segment. -/
theorem radialHeatLeadingSection_transport
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normalJacobian g p (t • (v : E)) •
        ((LeviCivita g).alternating k).derivAlongWithin (fun s => expMap g p (s • v))
          (fun s => radialHeatLeadingSection g p a (expMap g p (s • v))) (Icc (0 : ℝ) 1) t +
      (derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E))) (Icc (0 : ℝ) 1) t / 2) •
        radialHeatLeadingSection g p a (expMap g p (t • v)) = 0 := by
  let J : ℝ → ℝ := fun s => normalJacobian g p (s • (v : E))
  let w : ℝ := Real.sqrt (J t)
  have hJ : DifferentiableAt ℝ J t := radial_jacobian_differentiableAt g p hv ht
  have hpos : 0 < J t := radial_jacobian_pos g p hv ht
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : w ^ 2 = J t := Real.sq_sqrt hpos.le
  have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
  have hd := (((Real.hasDerivAt_sqrt hpos.ne').comp t hJ.hasDerivAt).inv hw)
  change HasDerivAt (fun s : ℝ => (Real.sqrt (J s))⁻¹)
    (-(1 / (2 * w) * deriv J t) / w ^ 2) t at hd
  have hderiv := hd.hasDerivWithinAt.derivWithin huniq
  have hJderiv := hJ.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  rw [((LeviCivita g).alternating k).derivAlongWithin_congr
    (fun s hs => leading_radial g p hv a hs) (leading_radial g p hv a ht),
    leading_radial g p hv a ht]
  erw [CovariantDerivative.derivAlongWithin_smul _ hd.differentiableAt.differentiableWithinAt
      (radialTransportAlternatingSection_mdifferentiableOn_radial g p hv a t ht),
    radialTransportAlternatingSection_derivAlongWithin_radial g p hv a ht,
    smul_zero, zero_add]
  change J t • (derivWithin (fun s => (Real.sqrt (J s))⁻¹) (Icc (0 : ℝ) 1) t • _) +
    (derivWithin J (Icc (0 : ℝ) 1) t / 2) • (w⁻¹ • _) = 0
  rw [hderiv, hJderiv, smul_smul, smul_smul, ← add_smul]
  have hc : J t * (-(1 / (2 * w) * deriv J t) / w ^ 2) + (deriv J t / 2) * w⁻¹ = 0 := by
    calc
      _ = w ^ 2 * (-(1 / (2 * w) * deriv J t) / w ^ 2) + (deriv J t / 2) * w⁻¹ := by rw [hsq]
      _ = 0 := by field_simp [hw]; ring
  rw [hc, zero_smul]

end IndexTheory
