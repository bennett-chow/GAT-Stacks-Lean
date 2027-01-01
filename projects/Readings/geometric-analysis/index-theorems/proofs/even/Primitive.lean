import CylinderOrientation
import AngularDatum
import IndexTheory.Geometry.AngularTransgression
import IndexTheory.Integration.CylinderStokes
import IndexTheory.Geometry.AngularCylinderTransgression
import IndexTheory.Geometry.UnitTangentAffineCylinder
import IndexTheory.Tensor.TopFormClosed
import IndexTheory.Topology.CylinderDomainAtlas
import IndexTheory.Geometry.AngularFieldHomotopy
import IndexTheory.Geometry.SmoothDomainNormalLift
import IndexTheory.Geometry.AngularBoundaryNormal
import IndexTheory.Geometry.SmoothDomainFieldLift
import IndexTheory.Geometry.SmoothSubdomainFieldLift
import IndexTheory.Geometry.AngularOutwardField
import IndexTheory.Integration.PuncturedOuterIntegral
import IndexTheory.Geometry.PuncturedFieldStokes
import IndexTheory.Integration.ChartBallIntegralDecomposition

set_option maxHeartbeats 1800000

/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

/-! # The exact integral transgression on a smooth cylinder -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.AngularForm
variable {n : ℕ} [NeZero n]
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ ((EuclideanSpace ℝ (Fin (n+1))) × (EuclideanSpace ℝ (Fin (n+1)))) - finrank ℝ ℝ) → ℝ)

omit [T2Space M] in
/-- The upper angular integral plus the actual projected base integral equals
its lower angular integral. Both face maps come from the same smooth cylinder;
the transgression identity is the differential condition on the angular datum. -/
theorem integral_general_cylinder
    {a b : ℝ} (hab : a < b)
    (C : Topology.SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ,ℝ)) (n+1)
      (univ ×ˢ Icc a b : Set (P × ℝ)))
    (q : SmoothRiemannianMetric (𝓡 n) P) (oP : ManifoldOrientation (𝓡 n) P n)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (P × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    ∀ (H : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc a b : Set (P × ℝ)); SModel, MetricUnitTangent g⟯),
    integralTopForm q oP
      (DifferentialForm.pullback (H ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
        (H.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) Ω.angular) +
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation_general q oP))
      (DifferentialForm.pullback (projection g ∘ H)
        ((projection g).contMDiff.comp H.contMDiff) Ω.baseForm) =
    integralTopForm q oP
      (DifferentialForm.pullback (H ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
        (H.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) Ω.angular) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (P × ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro H
  have hs := C.integralTopForm_pullback_sub_eq_of_cylinder_general hab q oP Ω.angular H
  rw [Ω.transgression] at hs
  change _ = integralTopForm _ _ (DifferentialForm.pullback H H.contMDiff
    ((-1 : ℝ) • DifferentialForm.pullback (projection g) (projection g).contMDiff
      Ω.baseForm)) at hs
  rw [DifferentialForm.pullback_smul, integralTopForm_smul,
    ← DifferentialForm.pullback_comp] at hs
  linarith

end IndexTheory.AngularForm
end

/-! # Angular integrals of positively paired fields agree -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
namespace IndexTheory.AngularForm
variable {n : ℕ} [NeZero n]
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M]

/-- Smooth fields with pointwise positive metric pairing have identical angular
integrals after normalization. The homotopy is the actual normalized affine
interpolation at each fixed basepoint, so its base-form contribution vanishes. -/
theorem integral_general_normalizeAlong_eq_of_inner_pos
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (q : C^∞⟮𝓡 n, P; 𝓡 (n+1), M⟯)
    (V W : (p : P) → TangentSpace (𝓡 (n+1)) (q p))
    (hV : ContMDiff (𝓡 n) (𝓡 (n+1)).tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hW : ContMDiff (𝓡 n) (𝓡 (n+1)).tangent ∞ (fun p => (⟨q p,W p⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hpair : ∀ p, 0 < g.inner (q p) (V p) (W p))
    (gP : SmoothRiemannianMetric (𝓡 n) P) (oP : ManifoldOrientation (𝓡 n) P n) :
    let u := normalizeAlong g q V hV (fun p hv => by simpa [hv] using hpair p)
    let v := normalizeAlong g q W hW (fun p hw => by simpa [hw] using hpair p)
    integralTopForm gP oP (DifferentialForm.pullback u u.contMDiff Ω.angular) =
      integralTopForm gP oP (DifferentialForm.pullback v v.contMDiff Ω.angular) := by
  let C := Topology.cylinderBoundaryAtlas (n := n) (M := P)
    (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let H := affineCylinder C g q V W hV hW hpair
  let f : C^∞⟮𝓡∂ (n+1), K; 𝓡 n, P⟯ :=
    ⟨fun p => p.val.1,contMDiff_fst.comp C.contMDiff_subtype_val⟩
  have hp : projection g ∘ H = q ∘ f := by funext p; rfl
  have hzero : DifferentialForm.pullback (projection g ∘ H)
      ((projection g).contMDiff.comp H.contMDiff) Ω.baseForm = 0 := by
    simp only [hp]
    rw [DifferentialForm.pullback_comp f f.contMDiff q q.contMDiff]
    rw [DifferentialForm.eq_zero_of_finrank_lt
      (DifferentialForm.pullback q q.contMDiff Ω.baseForm) (by simp)]
    exact map_zero (DifferentialForm.pullbackLinearMap f f.contMDiff (n+1))
  have hi := integral_general_cylinder zero_lt_one C gP oP g o Ω H
  dsimp only at hi
  rw [hzero,integralTopForm_zero,add_zero] at hi
  simpa only [H,affineCylinder_one,affineCylinder_zero] using hi.symm

end IndexTheory.AngularForm
end

/-! # Outward boundary fields give the actual normal angular integral -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {n : ℕ} [NeZero n]
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ ((EuclideanSpace ℝ (Fin (n+1))) × (EuclideanSpace ℝ (Fin (n+1)))) - finrank ℝ ℝ) → ℝ)

/-- Every smooth strictly outward field on the boundary has the same normalized
angular integral as the actual outward unit normal. The metric and the
outward-first boundary orientation are those induced by the given domain. -/
theorem integral_general_boundaryField_eq_outwardNormal
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let B := BoundaryManifold (𝓡∂ (n+1)) K
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) B :=
      inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ (n+1))) B)
    let _ : IsManifold (𝓡 n) ∞ B :=
      inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) ∞ B)
    let q : C^∞⟮𝓡 n, B; 𝓡 (n+1), M⟯ :=
      ⟨fun x => x.val.val,C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff⟩
    ∀ (V : (p : B) → TangentSpace (𝓡 (n+1)) p.val.val)
      (hV : ContMDiff (𝓡 n) (𝓡 (n+1)).tangent ∞
        (fun p => (⟨p.val.val,V p⟩ : TangentBundle (𝓡 (n+1)) M)))
      (hout : ∀ p, 0 < g.inner p.val.val (V p) (vec (C.outwardUnitNormalMap g p))),
    let u := normalizeAlong g q V hV (fun p hv => (ne_of_gt (hout p)) (by rw [hv,map_zero]; rfl))
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback u u.contMDiff Ω.angular) =
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff Ω.angular) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  intro V hV hout
  let B := BoundaryManifold (𝓡∂ (n+1)) K
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) B :=
    inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ (n+1))) B)
  let _ : IsManifold (𝓡 n) ∞ B :=
    inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) ∞ B)
  let q : C^∞⟮𝓡 n, B; 𝓡 (n+1), M⟯ :=
    ⟨fun x => x.val.val,C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff⟩
  let ν := C.outwardUnitNormalMap g
  let N : (p : B) → TangentSpace (𝓡 (n+1)) (q p) := fun p => vec (ν p)
  have hN : ContMDiff (𝓡 n) (𝓡 (n+1)).tangent ∞
      (fun p => (⟨q p,N p⟩ : TangentBundle (𝓡 (n+1)) M)) :=
    (MetricUnitTangent.contMDiff_iff g ν).mp ν.contMDiff
  have hpair : ∀ p, 0 < g.inner (q p) (V p) (N p) := hout
  have hν : normalizeAlong g q N hN
      (fun p hv => by simpa [hv] using hpair p) = ν := by
    apply ContMDiffMap.ext
    intro p
    apply Subtype.ext
    change (⟨q p,(Real.sqrt (g.inner (q p) (N p) (N p)))⁻¹ • N p⟩ :
      TangentBundle (𝓡 (n+1)) M) = (ν p).val
    have hunit : g.inner (q p) (N p) (N p) = 1 := (ν p).property
    rw [hunit,Real.sqrt_one,inv_one,one_smul]
    rfl
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ (n+1)).isClosed_boundary (M := K) (n := ∞) (by simp)).isCompact)
  have hi := integral_general_normalizeAlong_eq_of_inner_pos g o Ω q V N hV hN hpair
    (inducedMetric (C.inducedMetric g))
    (boundaryOrientation (C.inducedMetric g) (C.orientation o))
  dsimp only at hi
  simpa only [hν] using hi

end IndexTheory.AngularForm
end

/-! # The outward-field boundary term in compact Chern--Gauss--Bonnet -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {n : ℕ} [NeZero n]
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}

/-- A smooth domain field with negative outward-coordinate sign has the actual
normal boundary term. The field may have zeros anywhere in the interior. -/
theorem integral_general_outwardField_eq_normal
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (hout : ∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) (V x) < 0),
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.normalizedBoundaryField g V hV hout)
        (C.normalizedBoundaryField g V hV hout).contMDiff Ω.angular) =
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff Ω.angular) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  intro V hV hout
  let B := BoundaryManifold (𝓡∂ (n+1)) K
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) B :=
    inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ (n+1))) B)
  let _ : IsManifold (𝓡 n) ∞ B :=
    inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) ∞ B)
  let W : (p : B) → TangentSpace (𝓡 (n+1)) p.val.val := fun p =>
    mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) p.val (V p.val)
  have hW : ContMDiff (𝓡 n) (𝓡 (n+1)).tangent ∞
      (fun p => (⟨p.val.val,W p⟩ : TangentBundle (𝓡 (n+1)) M)) :=
    (C.contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hV.comp boundaryInclusion_contMDiff)
  exact integral_general_boundaryField_eq_outwardNormal C hK g o Ω W hW
    (fun p => C.inner_inclusion_outwardNormal_pos_of_head_neg g p (V p.val)
      (hout p.val p.property))

end IndexTheory.AngularForm
end

/-! # The actual punctured field has the outward-normal outer boundary term -/
noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {n : ℕ} [NeZero n]
variable {A M : Type} [Finite A] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}

/-- Removing only interior balls on whose complement the given field is
nonzero preserves its actual outer angular term, which equals the normal
boundary term when the original field points outward. -/
theorem integral_general_punctured_field_outer_eq_normal
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (c : A → Topology.BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 2)
      ((c b).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1 ⊆ interior K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (_ : ∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) (V x) < 0)
      (hne : ∀ x : P, V ⟨x.val,x.property.1⟩ ≠ 0),
    let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
    integralTopFormOn (inducedMetric (D.inducedMetric g))
      (boundaryOrientation (D.inducedMetric g) (D.orientation o))
      (DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) P)
        (u.contMDiff.comp boundaryInclusion_contMDiff) Ω.angular)
      {x : BoundaryManifold (𝓡∂ (n+1)) P | x.val.val ∈ frontier K} =
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff Ω.angular) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
  dsimp only
  intro V hV hout hne
  rw [C.integralTopForm_punctured_outer_boundary hK c hdisj hinside g o]
  rw [← DifferentialForm.pullback_comp,← DifferentialForm.pullback_comp]
  exact integral_general_outwardField_eq_normal C hK g o Ω V hV hout

end IndexTheory.AngularForm
end

/-! # Localization of the compact base integral to actual chart balls -/

noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory.AngularForm
variable {n : ℕ} [NeZero n]
variable {A M : Type} [Fintype A] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M] {K : Set M}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- The base integral plus the original normal boundary term localizes to
the sum of the same field's angular integrals and bulk base integrals on the
deleted chart balls. All geometric signs and additivity are derived. -/
theorem integral_euler_add_normal_eq_sum_field_residues_general
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (c : A → Topology.BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 2)
      ((c b).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1 ⊆ interior K)
    (hpos : ∀ (a : A) (z : sphere (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1),
      Orientation.map (Fin (n+1))
        (((c a).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
          ((c a).sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation = o.orientation ((c a).chart z.val))
    (σ : SmoothRiemannianMetric (𝓡 n) (sphere (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp
      (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (_ : ∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) (V x) < 0)
      (hne : ∀ x : P, V ⟨x.val,x.property.1⟩ ≠ 0),
    let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
    let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) P)
      (u.contMDiff.comp boundaryInclusion_contMDiff) Ω.angular
    integralTopFormOn g o Ω.baseForm K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff Ω.angular) =
      ∑ a, (integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
        (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
          (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) +
        integralTopFormOn g o Ω.baseForm
          ((c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1
  let D := C.punctureBalls c hdisj hinside
  let hP := Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  dsimp only
  intro V hV hout hne
  let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
  let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) P)
    (u.contMDiff.comp boundaryInclusion_contMDiff) Ω.angular
  have hu : projection g ∘ u = (Subtype.val : P → M) := rfl
  have loc := EvenRank.integral_punctured_section C hK g o Ω.baseForm Ω.angular Ω.transgression
    c hdisj hinside hpos σ u hu
  have hOuter := (C.integralTopForm_punctured_outer_boundary hK c hdisj hinside g o β).symm.trans
    (integral_general_punctured_field_outer_eq_normal C hK g o Ω c hdisj hinside V hV hout hne)
  rw [← hOuter]
  exact loc

end IndexTheory.AngularForm
end
