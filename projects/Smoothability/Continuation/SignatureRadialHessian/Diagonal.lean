import Continuation.SignatureRadialHessian.AlongHessian
import Continuation.SignatureRadialSmooth.All

/-! Vanishing diagonal Hessian of the original radial parallel extension. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private theorem radial_hessian_diagonal_small
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {X : TangentSpace I p} (hX : @norm E _ X < radialRadius g p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X X = 0 := by
  let σ := radialTransportSection g p v
  let γ : ℝ → M := fun s => expMap g p (s • X)
  have hγ0 : γ 0 = p := radialCurve_zero g p X
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := radialCurve_velocity g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    apply radialCurve_contMDiffAt2 g p (show E from X) 0
    rw [zero_smul, norm_zero]
    exact expMapC2Radius_pos g p
  have hσ : ContMDiffAt I I.tangent 2 (T% σ) (γ 0) := by
    rw [hγ0]
    exact (radialTransportSection_contMDiffAt_center g p v).of_le (by simp)
  have hcov : (LeviCivita g).ContMDiffCovariantDerivative ∞ :=
    ⟨leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g isOpen_univ⟩
  have hpar : ∀ᶠ s in 𝓝 (0 : ℝ),
      (LeviCivita g).derivAlongWithin γ (fun r => σ (γ r)) univ s = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)] with s hs
    have hγs : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
      (radialCurve_contMDiffAt2 g p (show E from X) s
        (norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hX
          ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mdifferentiableAt (by norm_num)
    have hx : extChartAt I (γ s) (γ s) ∈
        interior ((extChartAt I (γ s)).target : Set E) := by
      rw [(isOpen_extChartAt_target (γ s)).interior_eq]
      exact mem_extChartAt_target (γ s)
    rw [← covDerivAlong_eq_native g γ (fun r => σ (γ r)) s hx hγs]
    exact radialTransportSection_covDerivAlong_center_zero g p hX v s hs
  have hsecond : (LeviCivita g).derivAlongWithin γ
      (fun s => (LeviCivita g).derivAlongWithin γ (fun r => σ (γ r)) univ s) univ 0 = 0 := by
    rw [(LeviCivita g).derivAlongWithin_congr_of_eventuallyEq
      (W := fun _ => 0) (by simpa only [nhdsWithin_univ] using hpar)
      (mem_of_mem_nhds hpar)]
    simp only [CovariantDerivative.derivAlongWithin, map_zero, add_zero]
    change (trivializationAt E (TangentSpace I) (γ 0)).symmL ℝ (γ 0)
      (derivWithin (fun _ : ℝ => (0 : E)) univ (0 : ℝ)) = 0
    rw [derivWithin_univ, deriv_const, map_zero]
  have hfirst : (LeviCivita g) σ (γ 0) = 0 := by
    rw [hγ0]
    ext Y
    exact radialTransportSection_leviCivita_center g p v Y
  have h := (LeviCivita g).derivAlongWithin_twice_section hcov (LeviCivita g) hγ2 hσ
  dsimp only at h
  rw [hsecond, hfirst, zero_apply, add_zero] at h
  change 0 = (LeviCivita g).hessian (LeviCivita g) σ (γ 0)
    (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) at h
  rw [hvel, hγ0] at h
  exact h.symm

/-- The actual radial extension has zero diagonal Hessian at its center in every direction. -/
theorem radialTransportSection_hessian_center_self
    (g : SmoothRiemannianMetric I M) (p : M) (v X : TangentSpace I p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X X = 0 := by
  let w : E := X
  let d : ℝ := radialRadius g p / (2 * (@norm E _ X + 1))
  have hd_pos : 0 < d := by
    dsimp [d]
    exact div_pos (radialRadius_pos g p) (by
      change 0 < 2 * (‖w‖ + 1)
      positivity)
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hsmall : @norm E _ (d • X) < radialRadius g p := by
    change ‖d • w‖ < radialRadius g p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
    have hden : (@norm E _ X + 1 : ℝ) ≠ 0 := by
      change (‖w‖ + 1 : ℝ) ≠ 0
      positivity
    have hd1 : d * (@norm E _ X + 1) = radialRadius g p / 2 := by
      dsimp [d]
      field_simp [hden]
    have hlt : d * @norm E _ X < radialRadius g p / 2 := by
      rw [← hd1]
      exact mul_lt_mul_of_pos_left (by linarith) hd_pos
    linarith [radialRadius_pos g p]
  have hzero := radial_hessian_diagonal_small g p v hsmall
  simp only [map_smul, smul_apply] at hzero
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hd_ne)).resolve_left hd_ne

end DifferentialGeometry.Geometry.Riemannian.Variation
