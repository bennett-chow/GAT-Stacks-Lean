/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalGlue

/-! # Scalar gluing for an unoriented axial line -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The axial Ricci value depends on the unit line projector, including when
local orientations disagree. -/
theorem axial_ricci_eq_of_line_tensor_eq (g : SmoothRiemannianMetric I M)
    (n m : SmoothTangentField (I := I) (M := M)) (x : M)
    (hm : g.inner x (m x) (m x) = 1)
    (hP : bianchiLineTensor g n x = bianchiLineTensor g m x) :
    ricciTensor g x (n x) (n x) = ricciTensor g x (m x) (m x) := by
  have he (V : TangentSpace I x) :
      g.inner x (n x) (m x) * g.inner x (n x) V = g.inner x (m x) V := by
    have h := congrArg (fun P => P ![m x,V]) hP
    simpa only [bianchiLineTensor_apply, hm, one_mul] using h
  have hv : g.inner x (n x) (m x) • n x = m x := by
    apply metricFlatLinear_injective g x
    ext V
    change g.inner x (g.inner x (n x) (m x) • n x) V = g.inner x (m x) V
    simpa only [map_smul, _root_.smul_apply, smul_eq_mul] using he V
  have ha : (g.inner x (n x) (m x)) ^ 2 = 1 := by
    have hh := he (m x)
    rw [hm] at hh
    nlinarith
  rw [← hv]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  linear_combination -(ricciTensor g x (n x) (n x)) * ha

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Compatible local smooth scalars glue without partition derivative terms. -/
theorem exists_axial_global_scalar {ι : Type*}
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (r : ι → C^∞⟮I, M; ℝ⟯)
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → r i x = r j x) :
    ∃ R : C^∞⟮I, M; ℝ⟯, ∀ i x, x ∈ U i → R x = r i x := by
  classical
  let pick := fun x => (hcover x).choose
  let raw := fun x => r (pick x) x
  have heq i x (hx : x ∈ U i) : raw x = r i x :=
    hcompat (pick x) i x (hcover x).choose_spec hx
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ raw := by
    intro x
    apply (r (pick x)).contMDiff.contMDiffAt.congr_of_eventuallyEq
    exact Filter.eventually_of_mem ((hU (pick x)).mem_nhds (hcover x).choose_spec)
      (heq (pick x))
  exact ⟨⟨raw, hs⟩, heq⟩

end RicciFlow.VolumeDichotomy
