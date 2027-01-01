/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedVelocity
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Identification of a physical level graph in the transported angular marking

An injectively immersed three-dimensional parametrization lying in one high
potential level becomes an open chart on the fixed link by the actual inverse
normal coordinates. This gives exact metric, curvature and scalar pullbacks.
-/

open Manifold Set Metric Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantBlueprint.NormalEndChart

local notation "V₄" => Euc 4
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₃" => 𝓡 3
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Factor a true embedded potential-level graph through the fixed normal
marking, with a chart centered at the prescribed point on its marked sphere. -/
theorem exists_centered_marking_of_level_immersion {s : ℝ} (hs : C.start < s) (q : S)
    (φ : E₃ → M) (hφ : ContMDiff I₃ I₄ ∞ φ) (hinj : Injective φ)
    (hdφ : ∀ x, Injective (mfderiv I₃ I₄ φ x))
    (hf : ∀ x, f (φ x) = s) (hcenter : φ 0 = C.levelSphereMap s q) :
    ∃ e : CenteredLevelChart q, ∀ x, C.levelSphereMap s (e.chart x) = φ x := by
  have hs₀ := C.start_pos.trans hs
  have him (x : E₃) : φ x ∈ C.chart.target := by
    rw [C.target_eq]
    change C.start < f (φ x)
    rwa [hf x]
  let u := fun x => s⁻¹ • C.chart.symm (φ x)
  have hnorm (x : E₃) : ‖C.chart.symm (φ x)‖ = s :=
    (C.potential_eq _ (C.chart.map_target (him x))).symm.trans
      ((congrArg f (C.chart.right_inv (him x))).trans (hf x))
  have hu (x : E₃) : u x ∈ sphere (0 : V₄) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖s⁻¹ • C.chart.symm (φ x)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₀), hnorm x, inv_mul_cancel₀ hs₀.ne']
  let m : E₃ → S := fun x => ⟨u x, hu x⟩
  have hm : ContMDiff I₃ I₃ ∞ m := by
    apply ContMDiff.codRestrict_sphere
    refine (show ContMDiff I₃ 𝓘(ℝ) ∞ (fun _ : E₃ => s⁻¹) from contMDiff_const).smul ?_
    intro x
    exact (C.chart.contMDiffOn_invFun.contMDiffAt (C.chart.open_target.mem_nhds (him x))).comp x
      (hφ.contMDiffAt)
  have he (x : E₃) : C.levelSphereMap s (m x) = φ x := by
    change C.chart (s • (s⁻¹ • C.chart.symm (φ x))) = _
    rw [smul_smul, mul_inv_cancel₀ hs₀.ne', one_smul]
    exact C.chart.right_inv (him x)
  have hij : Injective m := fun x y hxy =>
    hinj ((he x).symm.trans ((congrArg (C.levelSphereMap s) hxy).trans (he y)))
  have hlocal : IsLocalDiffeomorph I₃ I₃ ∞ m := by
    intro x
    let A := mfderiv I₃ I₃ m x
    have hder : (mfderiv I₃ I₄ (C.levelSphereMap s) (m x)).comp A = mfderiv I₃ I₄ φ x := by
      rw [← mfderiv_comp x ((C.levelSphereMap_smooth hs).mdifferentiable (by simp) _)
        (hm.mdifferentiable (by simp) x), show C.levelSphereMap s ∘ m = φ from funext he]
    have hi : Injective A := by
      intro v w H
      apply hdφ x
      rw [← hder]
      exact congrArg (mfderiv I₃ I₄ (C.levelSphereMap s) (m x)) H
    have hsur : Surjective A :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).mp hi
    let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hsur)
    exact isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv isOpen_univ
      (mem_univ x) hm.contMDiffOn ⟨L, rfl⟩
  have hm₀ : m 0 = q := by
    apply Subtype.ext
    change s⁻¹ • C.chart.symm (φ 0) = (q : V₄)
    rw [hcenter]
    have hleft : C.chart.symm (C.levelSphereMap s q) = s • (q : V₄) :=
      C.chart.left_inv (C.ray_mem hs (norm_eq_of_mem_sphere q))
    rw [hleft, smul_smul, inv_mul_cancel₀ hs₀.ne', one_smul]
  exact ⟨⟨hlocal.image, diffeomorphRangeOfInjective hlocal hij, hm₀⟩, he⟩

end BryantBlueprint.NormalEndChart
