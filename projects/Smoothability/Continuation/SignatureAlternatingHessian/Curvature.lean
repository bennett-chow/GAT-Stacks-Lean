import Continuation.SignatureAlternatingHessian.Evaluation
import Continuation.SignatureAlternatingHessian.Neighborhood

/-! The original induced alternating curvature and the actual radial second jet. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem alternating_radial_commutator
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
        (radialTransportAlternatingSection g p a) p X Y -
      ((LeviCivita g).alternating k).hessian (LeviCivita g)
        (radialTransportAlternatingSection g p a) p Y X =
      riemannOp ((LeviCivita g).alternating k) p X Y a := by
  let D := (LeviCivita g).alternating k
  let A := radialTransportAlternatingSection g p a
  obtain ⟨U, ho, hp, _, hs⟩ := radialTransportAlternatingSection_contMDiffOn g p
  obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := p)
    (ho.mem_nhds hp)).ex_mem
  let Z : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) :=
    ⟨fun y => χ y • A y,
      ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn ho hχ (hs k a)⟩
  have heq : ∀ᶠ y in 𝓝 p, Z y = A y := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y • A y = A y
    have hy' : χ y = 1 := by simpa using hy
    rw [hy', one_smul]
  have hZp : Z p = a := (mem_of_mem_nhds heq).trans
    (radialTransportAlternatingSection_center g p a)
  have hA := radialTransportAlternatingSection_contMDiffAt g p a
  have hD := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    Z.mdifferentiableAt (hA.mdifferentiableAt (by simp)) univ_mem heq
  have hZzero (v : TangentSpace I p) : D Z p v = 0 := by
    rw [hD]
    exact radialTransportAlternatingSection_nabla_center_zero g p a v
  have hH := D.hessian_congr_of_eventuallyEq inferInstance (LeviCivita g)
    (Z.contMDiff.contMDiffAt.of_le (by simp)) (hA.of_le (by simp)) heq
  obtain ⟨V, hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p X
  obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p Y
  have hXY := D.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (Z.contMDiff.contMDiffAt.of_le (by simp)) W.mdifferentiableAt (V p)
  have hYX := D.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g)
    (Z.contMDiff.contMDiffAt.of_le (by simp)) V.mdifferentiableAt (W p)
  have hcurv : D.hessian (LeviCivita g) Z p (V p) (W p) -
      D.hessian (LeviCivita g) Z p (W p) (V p) = riemannOp D p (V p) (W p) (Z p) := by
    rw [riemannOp_apply_smooth D V.contMDiff W.contMDiff Z.contMDiff,
      riemannSec_def, hXY, hYX]
    simp only [hZzero, sub_zero]
    rfl
  simpa only [hV, hW, hZp, hH] using hcurv

/-- The first connection jet in the canonical radial alternating frame is
one half of the curvature of the actual induced connection, in every degree. -/
theorem radialTransportAlternatingSection_hessian_center_eq_half_curvature
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g p a) p X Y =
      (1 / 2 : ℝ) • riemannOp ((LeviCivita g).alternating k) p X Y a := by
  have hskew : ((LeviCivita g).alternating k).hessian (LeviCivita g)
        (radialTransportAlternatingSection g p a) p Y X =
      -((LeviCivita g).alternating k).hessian (LeviCivita g)
        (radialTransportAlternatingSection g p a) p X Y := by
    have hneg (v : Fin k → TangentSpace I p) (i : Fin k) (z : TangentSpace I p) :
        a (Function.update v i (-z)) = -a (Function.update v i z) :=
      a.toAlternatingMap.map_update_neg v i z
    ext v
    simp only [radialTransportAlternatingSection_hessian_center_apply,
      ContinuousAlternatingMap.neg_apply, riemannOp_swap (LeviCivita g) p Y X,
      smul_neg, hneg, Finset.sum_neg_distrib, neg_neg]
  rw [← alternating_radial_commutator g p a X Y, hskew, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

end DifferentialGeometry.Geometry.Riemannian.Variation
