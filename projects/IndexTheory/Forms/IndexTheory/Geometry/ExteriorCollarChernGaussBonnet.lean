import IndexTheory.Geometry.CompactChernGaussBonnet
import IndexTheory.Topology.ExteriorCollarHomology
import IndexTheory.Topology.ExteriorCollarSmoothTruncation
import IndexTheory.Topology.ExteriorCollarExhaustion

/-! # Compact Chern–Gauss–Bonnet on the actual collar exhaustion -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {L M : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L] [CompactSpace L]
  [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] {K : Set M}

/-- The actual collar gives a smooth truncation whose CGB identity uses the
Euler characteristic of the entire manifold. The atlas and the topological
comparison are produced from the same compact core and closed collar. -/
theorem exists_chernGaussBonnet_exteriorCollarTruncation
    (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : L, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z,r) = (e (z,⟨r,hr.le⟩) : M))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    {T : ℝ} (hT : 0 < T) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∃ C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T),
      let _ := C.toChartedSpace
      let _ := C.isManifold
      let _ : CompactSpace (exteriorCollarTruncation e T) :=
        isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
      (Homology.eulerChar ℚ (TopCat.of M) : ℝ) =
        integralTopFormOn g o (EulerForm.four g o) (exteriorCollarTruncation e T) +
        integralTopForm (inducedMetric (C.inducedMetric g))
          (boundaryOrientation (C.inducedMetric g) (C.orientation o))
          (DifferentialForm.pullback (C.outwardUnitNormalMap g)
            (C.outwardUnitNormalMap g).contMDiff (AngularForm.four g o)) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  obtain ⟨C,_⟩ := exists_smoothBoundaryAtlas_exteriorCollarTruncation
    hK.isClosed e hzero p hsource hp hT
  refine ⟨C,?_⟩
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace (exteriorCollarTruncation e T) :=
    isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
  have hχ := ((finiteHomologyType_and_eulerChar_exterior_collar
    C₀ hK e hboundary hzero ℚ).2.2 T).2
  have h := (chernGaussBonnet_compact_domain C
    (isCompact_exteriorCollarTruncation hK e T) g o).2
  rw [hχ] at h
  exact h

end IndexTheory
