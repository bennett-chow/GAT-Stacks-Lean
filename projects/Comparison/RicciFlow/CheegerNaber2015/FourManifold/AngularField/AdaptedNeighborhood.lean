/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.AngularField.Reflection
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame

/-! Every smooth unit tangent field on a four-manifold is the first vector
of an actual smooth orthonormal frame near each point. -/
noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.Geometry.Curvature Geometry.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M}
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem sign_for_bisector {T : Type*} [AddCommGroup T] [Module ℝ T]
    (e n : T) (hn : n ≠ 0) :
    ∃ s : ℝ, s*s=1 ∧ s • e+n ≠ 0 := by
  by_cases h : e+n=0
  · refine ⟨-1,by norm_num,?_⟩
    simp only [neg_smul,one_smul]
    intro he
    have heq : e = -n := eq_neg_of_add_eq_zero_left h
    have hn' : n+n=0 := by simpa only [heq,neg_neg] using he
    have hs : (2:ℝ) • n = 0 := by simpa only [two_smul] using hn'
    exact hn ((smul_eq_zero.mp hs).resolve_left (by norm_num))
  · exact ⟨1,by norm_num,by simpa only [one_smul] using h⟩

/-- Local existence with the given section, rather than merely its value at a
single point, as distinguished first frame field. -/
theorem exists_adapted_frame_neighborhood (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (N : Sec) (hN : ∀ x, g.inner x (N x) (N x) = 1)
    (x : M) : ∃ U : Opens M, x ∈ U ∧ ∃ F : OrthonormalFourFrame (g.restrictOpen U),
      F.field 0 = restrictOpenTangentSection U N := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let Y (i : Fin 4) : Sec := ⟨smoothOrthoFrame g x ((finCongr hdim).symm i),
    smoothOrthoFrame_smooth g x _⟩
  have horth (y : M) (hy : y ∈ smoothOrthoOpen (I := I) x) (i j : Fin 4) :
      g.inner y (Y i y) (Y j y) = if i = j then 1 else 0 := by
    change g.inner y (smoothOrthoFrame g x ((finCongr hdim).symm i) y)
      (smoothOrthoFrame g x ((finCongr hdim).symm j) y) = _
    simpa only [Equiv.apply_eq_iff_eq] using smoothOrthoFrame_orthonormal g x
      (interior_subset hy) ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  have hn : N x ≠ 0 := fun he => by simpa only [he,map_zero, zero_ne_one] using hN x
  obtain ⟨s,hs,hsx⟩ := sign_for_bisector (Y 0 x) (N x) hn
  let V (i : Fin 4) : Sec := s • Y i
  let B : Sec := V 0 + N
  let U : Opens M := ⟨smoothOrthoOpen (I := I) x ∩ {y | 0 < g.inner y (B y) (B y)},
    (smoothOrthoOpen_open x).inter (isOpen_lt continuous_const
      (contMDiff_g_inner_of_smooth_sections g B B).continuous)⟩
  have hu : x ∈ U := ⟨mem_smoothOrthoOpen x,g.pos x _ hsx⟩
  let n := restrictOpenTangentSection U N
  let v (i : Fin 4) := restrictOpenTangentSection U (V i)
  let u := v 0 + n
  have ho (y : U) (i j : Fin 4) : (g.restrictOpen U).inner y (v i y) (v j y) =
      if i = j then 1 else 0 := by
    change g.inner (y : M) (restrictOpenTangentSection U (V i) y)
      (restrictOpenTangentSection U (V j) y) = _
    rw [restrictOpenTangentSection_apply,restrictOpenTangentSection_apply]
    change g.inner (y : M) (s • Y i y) (s • Y j y) = _
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,hs,one_mul,horth y y.property.1]
  have hnu (y : U) : (g.restrictOpen U).inner y (n y) (n y) = 1 := by
    change g.inner (y : M) (restrictOpenTangentSection U N y) (restrictOpenTangentSection U N y) = 1
    rw [restrictOpenTangentSection_apply,hN]
  have hz (y : U) : u y ≠ 0 := by
    have hh : 0 < (g.restrictOpen U).inner y (u y) (u y) := by
      have he : u y = B (y : M) := by
        change restrictOpenTangentSection U (V 0) y + restrictOpenTangentSection U N y = _
        rw [restrictOpenTangentSection_apply,restrictOpenTangentSection_apply]
        rfl
      rw [he]
      exact y.property.2
    intro he
    rw [he,map_zero] at hh
    exact lt_irrefl _ hh
  refine ⟨U,hu,OrthonormalFourFrame.ofFields hdim (fun i => lineReflection _ u hz (v i))
    (fun y i j => (lineReflection_inner _ _ _ _ _).trans (ho y i j)),?_⟩
  exact lineReflection_bisector (v 0) n (fun y => by simpa using ho y 0 0) hnu hz

end DifferentialGeometry.FourManifold.Chern
