/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.Patch
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.MeasuredOriginal

/-! The second fundamental form on actual tangent vectors at the original boundary. -/
noncomputable section
open Set Manifold TopologicalSpace Metric
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator HarmonicRadius
  Metric.SplitCone DifferentialGeometry.Topology.Manifold
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] {Q : RoundSphereQuotient V₄ 3}
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {u : M → ℝ} {r : positiveRadius}

/-- The smooth clipping of the radius defines the true original boundary. At every
point of that level the outward normal gives a second fundamental form bounded by 104
on original unit tangent vectors. -/
theorem HasControlledBoundarySlice.original_second_form {C : ℝ≥0∞}
    (H : HasControlledBoundarySlice Q g e r C) (hu : IsBoundaryRadius Q g p e u)
    (he : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 (1 / 64) e)
    (hr : r.val ∈ Icc (23 / 16 : ℝ) (25 / 16)) (y : M) (hy : u y = r.val)
    (v w : TangentSpace (𝓡 4) y) (hv : g.inner y v v = 1) (hw : g.inner y w w = 1)
    (ht : mfderiv (𝓡 4) 𝓘(ℝ) u y w = 0) : |levelSecondForm g u y v w| ≤ 104 := by
  let K := coordinateCollar 4 (23/16) (25/16)
  let φ := e ∘ roundShellCover Q
  obtain ⟨G,V,hKV,hG,hII,_⟩ := H
  have hr' : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hylevel : y ∈ {z | u z = r.val} := hy
  rw [hu.level_eq hr'] at hylevel
  obtain ⟨q,rfl⟩ := hylevel
  obtain ⟨s,rfl⟩ := Q.proj_surjective q
  let z := r.val • s.val
  have hrpos : 0 < r.val := r.property
  have hnorm : ‖z‖ = r.val := by
    simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos hrpos,norm_eq_of_mem_sphere]
  have hzφ : φ z = e (r,Q.proj s) := congrArg e (roundShellCover_smul_of_direction Q r s)
  have hzK : z ∈ K := by change ‖z‖ ∈ Icc _ _; rwa [hnorm]
  let U := V ⊓ openCartesianAnnulus (11/8) (13/8)
  have hzU : z ∈ U := ⟨hKV hzK,show ‖z‖ ∈ Ioo _ _ from hnorm.symm ▸ hr'⟩
  have hsub : (U : Set V₄) ⊆ openCartesianAnnulus (1/2) 2 := fun x hx =>
    ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
  obtain ⟨hd,_,_,_⟩ := he.collar_data (by norm_num)
  let f := φ ∘ (Subtype.val : U → V₄)
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞ f :=
    (hd.mono hsub).comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  have hf (x : U) : mfderiv (𝓡 4) (𝓡 4) f x = mfderiv (𝓡 4) (𝓡 4) φ x.val := by
    have hdφ := ((hd.mono hsub).contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp (f := (Subtype.val : U → V₄)) x hdφ
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)),
      mfderiv_subtype_val]
    rfl
  have hpairs (x : U) (a b : TangentSpace (𝓡 4) x) :
      (G.restrictOpen U).inner x a b = g.inner (f x) (mfderiv (𝓡 4) (𝓡 4) f x a)
        (mfderiv (𝓡 4) (𝓡 4) f x b) := by
    rw [hf]
    exact hG x.val x.property.1 a b
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x => by
    apply isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv
      hs BoundarylessManifold.isInteriorPoint rfl
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    by_contra hn
    have h := hpairs x a a
    change mfderiv (𝓡 4) (𝓡 4) f x a = 0 at ha
    rw [ha,map_zero] at h
    exact (ne_of_gt ((G.restrictOpen U).pos x a hn)) h
  have hmetric : G.restrictOpen U = localPullMetric g f hl := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    exact (hpairs y a b).trans (localPullMetric_inner g f hl y a b).symm
  have hmark (x : U) : u (f x) = ‖x.val‖ := by
    have hrad : ‖x.val‖ ∈ Ioo (11/8:ℝ) (13/8) := x.property.2
    have hne := norm_ne_zero_iff.mp (show 0 < ‖x.val‖ by linarith [hrad.1]).ne'
    have hsrc : roundShellCover Q x.val ∈ roundShell Q (1/2) 2 := by
      change (1/2:ℝ) ≤ (roundShellCover Q x.val).1.val ∧ (roundShellCover Q x.val).1.val ≤ 2
      rw [roundShellCover_radius Q _ hne]
      exact ⟨by linarith [hrad.1],by linarith [hrad.2]⟩
    exact (hu.model _ hsrc).trans (by rw [roundShellCover_radius Q _ hne,
      collarRadiusProfile_middle ⟨hrad.1.le,hrad.2.le⟩])
  let x : U := ⟨z,hzU⟩
  have hfx : f x = e (r,Q.proj s) := hzφ
  have hreg : 0 < normGradSqFun g u (f x) := by
    apply lt_of_le_of_ne (normGradSqFun_nonneg g u _)
    intro hz
    obtain ⟨a,ha⟩ := hu.exists_unit_derivative he.source (f x)
      (by rw [hmark x]; exact hnorm.symm ▸ hr')
    rw [normGradSqFun_eq_zero_iff.mp hz.symm] at ha
    exact zero_ne_one (show (0:ℝ) = 1 from ha)
  have hj := levelSecondForm_bound_of_radial_chart G g U f hl hmetric u hu.smooth hmark x
    (show 0 < ‖z‖ from hnorm.symm ▸ r.property) hreg (hII z hzK)
  rw [hfx] at hj
  exact hj v w hv hw ht

end DifferentialGeometry.FourManifold
