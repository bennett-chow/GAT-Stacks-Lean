import IndexTheory.Integration.CylinderClosedHomotopy
import IndexTheory.Topology.CylinderDomainAtlas

/-! # Homotopy invariance from a neighborhood of a closed cylinder -/
noncomputable section
open Set Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- A homotopy smooth on a neighborhood of the closed time interval preserves
closed-form integrals. Only the actual time cylinder must lie in that neighborhood. -/
theorem integralTopForm_pullback_eq_of_open_cylinder
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3)
    (η : DifferentialForm J N 3) (hη : DifferentialForm.exteriorDerivative η = 0)
    (f₀ f₁ : C^∞⟮𝓡 3, M; J, N⟯)
    {h : ℝ × M → N} {U : Set (ℝ × M)}
    (hU : Icc (0 : ℝ) 1 ×ˢ univ ⊆ U)
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) J ∞ h U)
    (h₀ : ∀ x, h (0,x) = f₀ x) (h₁ : ∀ x, h (1,x) = f₁ x) :
    integralTopForm g o (DifferentialForm.pullback f₁ f₁.contMDiff η) =
      integralTopForm g o (DifferentialForm.pullback f₀ f₀.contMDiff η) := by
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := M) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0 : ℝ) 1 : Set (M × ℝ))
  have hs : ContMDiff (𝓡∂ 4) (𝓘(ℝ,ℝ).prod (𝓡 3)) ∞
      (fun p : K => (p.val.2,p.val.1)) :=
    (contMDiff_snd.comp C.contMDiff_subtype_val).prodMk
      (contMDiff_fst.comp C.contMDiff_subtype_val)
  let Hc : C^∞⟮𝓡∂ 4, K; J, N⟯ := ⟨fun p => h (p.val.2,p.val.1),
    hh.comp_contMDiff hs (fun p => hU ⟨p.property.2,mem_univ _⟩)⟩
  have heq := C.integralTopForm_pullback_eq_of_closed_cylinder zero_lt_one g o η hη Hc
  have hupper : Hc ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩ = f₁ := by
    funext x
    exact h₁ x
  have hlower : Hc ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩ = f₀ := by
    funext x
    exact h₀ x
  simpa only [hupper,hlower] using heq

end IndexTheory
