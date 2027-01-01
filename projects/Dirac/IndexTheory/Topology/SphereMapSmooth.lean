import DifferentialGeometry.Topology.LocalDegree.SphereMap
import DifferentialGeometry.Topology.Manifold.SphereDirection

/-! # Smoothness of the canonical normalized sphere map -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.LocalDegree
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n m : ℕ} [Fact (finrank ℝ E = n+1)] [Fact (finrank ℝ F = m+1)]

/-- The existing normalized sphere map is smooth when the field is smooth
near its closed ball and has no zeros away from the center. -/
theorem contMDiff_sphereMap {f : E → F} {x : E} {R : ℝ} {s : Set E}
    (hs : IsOpen s) (hfs : ContDiffOn ℝ ∞ f s) (hR : closedBall x R ⊆ s)
    (hn : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0) (r : Ioc (0 : ℝ) R) :
    ContMDiff (𝓡 n) (𝓡 m) ∞
      (sphereMap f x R (hfs.continuousOn.mono hR) hn r) := by
  have hp (v : sphere (0 : E) 1) : x + (r : ℝ) • (v : E) ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg r.property.1.le, norm_eq_of_mem_sphere, mul_one]
    exact r.property.2
  have hne (v : sphere (0 : E) 1) : f (x + (r : ℝ) • (v : E)) ≠ 0 :=
    hn _ (hp v) (by
      intro heq
      have hzero : (r : ℝ) • (v : E) = 0 := add_left_cancel (heq.trans (add_zero x).symm)
      exact (smul_ne_zero r.property.1.ne' (ne_zero_of_mem_unit_sphere v)) hzero)
  have hp' : ContMDiff (𝓡 n) 𝓘(ℝ,E) ∞
      (fun v : sphere (0 : E) 1 => x + (r : ℝ) • (v : E)) :=
    contMDiff_const.add ((show ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞
      (fun _ : sphere (0 : E) 1 => (r : ℝ)) from contMDiff_const).smul contMDiff_coe_sphere)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ,F) ∞
      (fun v : sphere (0 : E) 1 => f (x + (r : ℝ) • (v : E))) :=
    fun v => (hfs.contDiffAt (hs.mem_nhds (hR (hp v)))).contMDiffAt.comp v (hp' v)
  have hnorm := (show ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞
      (fun v : sphere (0 : E) 1 => ‖f (x + (r : ℝ) • (v : E))‖) from
    fun v => (contDiffAt_norm ℝ (hne v)).contMDiffAt.comp v (hf v)).inv₀
      (fun v => norm_ne_zero_iff.mpr (hne v))
  have h := (hnorm.smul hf).codRestrict_sphere (n := m)
    (fun v => mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hne v)))
  convert h using 1
  funext v
  apply Subtype.ext
  exact sphereMap_apply f x R (hfs.continuousOn.mono hR) hn r v

/-- The canonical continuous sphere map equipped with its smoothness. -/
def smoothSphereMap {f : E → F} {x : E} {R : ℝ} {s : Set E}
    (hs : IsOpen s) (hfs : ContDiffOn ℝ ∞ f s) (hR : closedBall x R ⊆ s)
    (hn : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0) (r : Ioc (0 : ℝ) R) :
    C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓡 m, sphere (0 : F) 1⟯ :=
  ⟨sphereMap f x R (hfs.continuousOn.mono hR) hn r, contMDiff_sphereMap hs hfs hR hn r⟩

@[simp] theorem smoothSphereMap_apply {f : E → F} {x : E} {R : ℝ} {s : Set E}
    (hs : IsOpen s) (hfs : ContDiffOn ℝ ∞ f s) (hR : closedBall x R ⊆ s)
    (hn : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0) (r : Ioc (0 : ℝ) R)
    (v : sphere (0 : E) 1) :
    (smoothSphereMap (n := n) (m := m) hs hfs hR hn r v : F) =
      ‖f (x + (r : ℝ) • (v : E))‖⁻¹ • f (x + (r : ℝ) • (v : E)) :=
  sphereMap_apply f x R (hfs.continuousOn.mono hR) hn r v

end DifferentialGeometry.LocalDegree
