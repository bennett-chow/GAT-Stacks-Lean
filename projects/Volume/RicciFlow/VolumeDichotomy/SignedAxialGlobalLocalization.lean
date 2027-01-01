/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalGlue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Compact localization of an unoriented line atlas -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- A cutoff localizes a line atlas on a proper open region. The resulting
smooth tensor has the original local line projector wherever the cutoff is
identically one. Only overlap equality of the projectors is required. -/
theorem exists_axial_localized_line_tensor {ι : Type*}
    (g : SmoothRiemannianMetric I M) (Ω : Set M)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x)
    (V : Set M) (hV : IsClosed V) (hVΩ : V ⊆ Ω)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : ∀ x ∉ V, χ x = 0) :
    ∃ P : Tensor0SField (I := I) (M := M) ∞ 2,
      ∀ i x, x ∈ U i → χ x = 1 → P x = bianchiLineTensor g (n i) x := by
  let W : Option ι → Set M := fun i => i.elim Vᶜ U
  let m : Option ι → SmoothTangentField (I := I) (M := M) :=
    fun i => i.elim 0 (fun j => smoothSmul (χ : M → ℝ) χ.contMDiff (n j))
  have hW : ∀ i, IsOpen (W i) := by
    intro i; cases i with
    | none => exact hV.isOpen_compl
    | some i => exact hU i
  have hc : ∀ x, ∃ i, x ∈ W i := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨i,hi⟩ := hcover x (hVΩ hx)
      exact ⟨some i,hi⟩
    · exact ⟨none,hx⟩
  have hp : ∀ i j x, x ∈ W i → x ∈ W j →
      bianchiLineTensor g (m i) x = bianchiLineTensor g (m j) x := by
    intro i j x hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have hz := hχ x hi
        ext v
        have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
        rw [hv]
        simp [m, bianchiLineTensor_apply, smoothSmul, hz]
    | some i =>
      cases j with
      | none =>
        have hz := hχ x hj
        ext v
        have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
        rw [hv]
        simp [m, bianchiLineTensor_apply, smoothSmul, hz]
      | some j =>
        have he := hcompat i j x hi hj
        ext v
        have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
        rw [hv]
        have h := congrArg (fun A => A ![v 0,v 1]) he
        simp only [bianchiLineTensor_apply] at h
        simp only [m, Option.elim_some, bianchiLineTensor_apply, smoothSmul_apply,
          map_smul, _root_.smul_apply, smul_eq_mul]
        linear_combination (χ x)^2 * h
  obtain ⟨P,hP⟩ := exists_axial_global_line_tensor g W hW hc m hp
  refine ⟨P,fun i x hx hχx => ?_⟩
  rw [hP (some i) x hx]
  ext v
  have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
  rw [hv]
  simp [m, bianchiLineTensor_apply, smoothSmul, hχx]

end RicciFlow.VolumeDichotomy
