import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.Basic
import DifferentialGeometry.Geometry.Connection.Hessian
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # The first connection jet in the canonical radial parallel frame -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem radial_smooth (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p v)) p := by
  obtain ⟨U, hU, _, hs⟩ := radialTransportSection_contMDiffOn g p v
  exact hs.contMDiffAt hU

private theorem radial_first_zero (g : SmoothRiemannianMetric I M) (p : M)
    (v X : TangentSpace I p) :
    (LeviCivita g) (radialTransportSection g p v) p X = 0 :=
  radialTransportSection_nabla_center_zero g p v X ((radial_smooth g p v).mdifferentiableAt (by simp))

private theorem radial_hessian_diagonal (g : SmoothRiemannianMetric I M) (p : M)
    (v X : TangentSpace I p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X X = 0 := by
  have hY : MDifferentiableAt I I.tangent (T% (coordExtensionTangent (I := I) p X)) p :=
    ((coordExtensionTangent_contMDiffOn (I := I) p X).contMDiffAt
      ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) p))).mdifferentiableAt (by simp)
  have h := (LeviCivita g).hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    ((radial_smooth g p v).of_le (by simp)) hY X
  rw [coordExtensionTangent_self, radial_first_zero, sub_zero] at h
  exact h.trans (radialTransportSection_nabla2_center_zero g p v X (radial_smooth g p v))

private theorem hessian_congr (g : SmoothRiemannianMetric I M)
    {σ τ : ∀ y : M, TangentSpace I y} {x : M}
    (hσ : ContMDiffAt I I.tangent 2 (T% σ) x)
    (hτ : ContMDiffAt I I.tangent 2 (T% τ) x) (heq : σ =ᶠ[𝓝 x] τ) :
    (LeviCivita g).hessian (LeviCivita g) σ x =
      (LeviCivita g).hessian (LeviCivita g) τ x := by
  let cov := LeviCivita g
  have hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  have hDs := hc.contMDiffAt (m := 1) hσ (by norm_num)
  have hDt := hc.contMDiffAt (m := 1) hτ (by norm_num)
  have hsnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I.tangent (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have htnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I.tangent (T% τ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hτ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have hdeq : ∀ᶠ y in 𝓝 x, cov σ y = cov τ y := by
    filter_upwards [heq.eventuallyEq_nhds, hsnear, htnear] with y he hs ht
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht univ_mem he
  exact (HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
    E (TangentSpace I) cov cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hDs.mdifferentiableAt (by simp)) (hDt.mdifferentiableAt (by simp)) univ_mem hdeq

private theorem radial_hessian_commutator (g : SmoothRiemannianMetric I M) (p : M)
    (v X Y : TangentSpace I p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X Y -
      (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p Y X =
      riemannOp (LeviCivita g) p X Y v := by
  obtain ⟨χ, W, _, _, hW⟩ := exists_localized_radial_transport_sections g p (fun _ : Unit => v)
  let Z := W ()
  have heq : (fun y => Z y) =ᶠ[𝓝 p] radialTransportSection g p v :=
    hW.mono (fun _ hy => hy ())
  have hZp : Z p = v := heq.eq_of_nhds.trans
    (radialTransportSection_center g p v (0 : TangentSpace I p)
      (by simpa only [norm_zero] using radialRadius_pos g p))
  have hD := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    Z.mdifferentiableAt ((radial_smooth g p v).mdifferentiableAt (by simp)) univ_mem heq
  have hZzero (u : TangentSpace I p) : (LeviCivita g) Z p u = 0 := by
    rw [hD]
    exact radial_first_zero g p v u
  have hH := hessian_congr g (Z.contMDiff.contMDiffAt.of_le (by simp))
    ((radial_smooth g p v).of_le (by simp)) heq
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p X
  obtain ⟨B, hB⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p Y
  have hXY := (LeviCivita g).hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (Z.contMDiff.contMDiffAt.of_le (by simp)) B.mdifferentiableAt (A p)
  have hYX := (LeviCivita g).hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (Z.contMDiff.contMDiffAt.of_le (by simp)) A.mdifferentiableAt (B p)
  have hcurv : (LeviCivita g).hessian (LeviCivita g) Z p (A p) (B p) -
      (LeviCivita g).hessian (LeviCivita g) Z p (B p) (A p) =
      riemannOp (LeviCivita g) p (A p) (B p) (Z p) := by
    rw [riemannOp_apply_smooth (LeviCivita g) A.contMDiff B.contMDiff Z.contMDiff,
      riemannSec_def, hXY, hYX]
    simp only [hZzero, sub_zero]
    rfl
  simpa only [hA, hB, hZp, hH] using hcurv

/-- The first connection jet in the actual radial parallel frame is one half
of the curvature. The Hessian slots are the outer direction `X`, then `Y`. -/
theorem radialTransportSection_hessian_center_eq_half_curvature
    (g : SmoothRiemannianMetric I M) (p : M) (v X Y : TangentSpace I p) :
    (LeviCivita g).hessian (LeviCivita g) (radialTransportSection g p v) p X Y =
      (1 / 2 : ℝ) • riemannOp (LeviCivita g) p X Y v := by
  have hs := radial_hessian_diagonal g p v (X + Y)
  simp only [map_add, add_apply, radial_hessian_diagonal,
    zero_add, add_zero] at hs
  have hskew := eq_neg_of_add_eq_zero_left hs
  rw [← radial_hessian_commutator g p v X Y, hskew, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

end DifferentialGeometry.Geometry.Riemannian.Variation
