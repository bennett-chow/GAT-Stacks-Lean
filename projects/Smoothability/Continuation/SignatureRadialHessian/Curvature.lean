import Continuation.SignatureRadialHessian.Diagonal
import Continuation.SignatureRadialHessian.Germ
import Continuation.DeterminantCurvature.Curvature.Sections

/-! The original radial Hessian is one half of the original curvature. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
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
    (radialTransportSection_center g p v)
  have hD := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    Z.mdifferentiableAt
    ((radialTransportSection_contMDiffAt_center g p v).mdifferentiableAt (by simp)) univ_mem heq
  have hZzero (u : TangentSpace I p) : (LeviCivita g) Z p u = 0 := by
    rw [hD]
    exact radialTransportSection_leviCivita_center g p v u
  have hH := (LeviCivita g).hessian_congr_of_eventuallyEq inferInstance (LeviCivita g)
    (Z.contMDiff.contMDiffAt.of_le (by simp))
    ((radialTransportSection_contMDiffAt_center g p v).of_le (by simp)) heq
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
  have hs := radialTransportSection_hessian_center_self g p v (X + Y)
  simp only [map_add, add_apply, radialTransportSection_hessian_center_self,
    zero_add, add_zero] at hs
  have hskew := eq_neg_of_add_eq_zero_left hs
  rw [← radial_hessian_commutator g p v X Y, hskew, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

end DifferentialGeometry.Geometry.Riemannian.Variation
