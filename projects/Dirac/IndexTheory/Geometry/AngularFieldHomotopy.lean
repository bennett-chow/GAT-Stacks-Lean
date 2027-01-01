import IndexTheory.Geometry.AngularCylinderTransgression
import IndexTheory.Geometry.UnitTangentAffineCylinder
import IndexTheory.Tensor.TopFormClosed
import IndexTheory.Topology.CylinderDomainAtlas

/-! # Angular integrals of positively paired fields agree -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
namespace IndexTheory.AngularForm
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- Smooth fields with pointwise positive metric pairing have identical angular
integrals after normalization. The homotopy is the actual normalized affine
interpolation at each fixed basepoint, so its Euler-form contribution vanishes. -/
theorem integral_four_normalizeAlong_eq_of_inner_pos
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (q : C^∞⟮𝓡 3, P; 𝓡 4, M⟯)
    (V W : (p : P) → TangentSpace (𝓡 4) (q p))
    (hV : ContMDiff (𝓡 3) (𝓡 4).tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle (𝓡 4) M)))
    (hW : ContMDiff (𝓡 3) (𝓡 4).tangent ∞ (fun p => (⟨q p,W p⟩ : TangentBundle (𝓡 4) M)))
    (hpair : ∀ p, 0 < g.inner (q p) (V p) (W p))
    (gP : SmoothRiemannianMetric (𝓡 3) P) (oP : ManifoldOrientation (𝓡 3) P 3) :
    let u := normalizeAlong g q V hV (fun p hv => by simpa [hv] using hpair p)
    let v := normalizeAlong g q W hW (fun p hw => by simpa [hw] using hpair p)
    integralTopForm gP oP (DifferentialForm.pullback u u.contMDiff (four g o)) =
      integralTopForm gP oP (DifferentialForm.pullback v v.contMDiff (four g o)) := by
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := P)
    (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let H := affineCylinder C g q V W hV hW hpair
  let f : C^∞⟮𝓡∂ 4, K; 𝓡 3, P⟯ :=
    ⟨fun p => p.val.1,contMDiff_fst.comp C.contMDiff_subtype_val⟩
  have hp : projection g ∘ H = q ∘ f := by funext p; rfl
  have hzero : DifferentialForm.pullback (projection g ∘ H)
      ((projection g).contMDiff.comp H.contMDiff) (EulerForm.four g o) = 0 := by
    simp only [hp]
    rw [DifferentialForm.pullback_comp f f.contMDiff q q.contMDiff]
    rw [DifferentialForm.eq_zero_of_finrank_lt
      (DifferentialForm.pullback q q.contMDiff (EulerForm.four g o)) (by simp)]
    exact map_zero (DifferentialForm.pullbackLinearMap f f.contMDiff 4)
  have hi := integral_four_cylinder zero_lt_one C gP oP g o H
  dsimp only at hi
  rw [hzero,integralTopForm_zero,add_zero] at hi
  simpa only [H,affineCylinder_one,affineCylinder_zero] using hi.symm

end IndexTheory.AngularForm
