import IndexTheory.Topology.SmoothDomainAmbientIndex
import IndexTheory.Integration.SmoothDomainMetric
import DifferentialGeometry.Topology.VectorField.MorseReferenceField

/-! # Ambient local indices for the actual outward Morse field -/
noncomputable section
open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
  {K : Set M} (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)

/-- The actual gradient for the induced metric has finitely many interior zeros.
Each zero is realized by a smooth ambient field that agrees near that zero with
its inclusion derivative; the sum of these ambient local indices equals the
independent rational singular-homology Euler characteristic of the domain. -/
theorem exists_outward_gradient_ambient_indices_eq_eulerChar
    (hK : IsCompact K) (g : SmoothRiemannianMetric (𝓡 (n+1)) M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∃ f : C^∞⟮𝓡∂ (n+1), K; ℝ⟯,
    ∃ V : (x : K) → TangentSpace (𝓡∂ (n+1)) x,
      V = gradientFun (C.inducedMetric g) f ∧
    ∃ _ : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)),
      (∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1)) (V x) < 0) ∧
    ∃ hfinite : {x | V x = 0}.Finite,
    ∃ Z : (p : hfinite.toFinset) → (x : M) → TangentSpace (𝓡 (n+1)) x,
    ∃ hZ : ∀ p, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun x => (⟨x,Z p x⟩ : TangentBundle (𝓡 (n+1)) M)),
    ∃ hiZ : ∀ p, VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) (Z p) p.val.val,
      (∀ p : hfinite.toFinset, p.val.val ∈ interior K) ∧
      (∀ p, LinearMap.det (VectorField.linearizationAtZero
        ((hZ p).mdifferentiableAt (by simp)) (hiZ p).zero).toLinearMap ≠ 0) ∧
      (∀ p : hfinite.toFinset, ∀ᶠ x in 𝓝 p.val.val, ∀ hx : x ∈ K, Z p x =
        mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩)) ∧
      Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (∑ p : hfinite.toFinset, VectorField.index (𝓡 (n+1)) (Z p) p.val.val (hiZ p)) =
        Homology.eulerChar ℚ (TopCat.of K) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  classical
  have hprod := VectorField.exists_outward_gradient_indexSum_eq_eulerChar (C.inducedMetric g)
  rcases hprod with ⟨f,hneg,hzero,hnondeg,hV,hout,hfinite,hinterior,hisolated,hdet,hχ⟩
  let V := gradientFun (C.inducedMetric g) f
  have hp (p : hfinite.toFinset) : p.val.val ∈ interior K :=
    (C.isInteriorPoint_iff_mem_interior C.ambientChart_eq_zero_iff_mem_frontier p.val).mp
      (hinterior p.val (hfinite.mem_toFinset.mp p.property))
  have hext (p : hfinite.toFinset) := C.exists_nondegenerate_ambient_field_germ V hV p.val
    (hp p) (hfinite.mem_toFinset.mp p.property)
    (hdet p.val (hfinite.mem_toFinset.mp p.property))
  choose hi Z hZ hz hd hgerm hiZ hiP hindex using hext
  refine ⟨f,V,rfl,hV,hout,hfinite,Z,hZ,hiZ,hp,hd,hgerm,(hχ ℚ).1,?_⟩
  calc
    _ = ∑ p : hfinite.toFinset, VectorField.interiorIndex (𝓡∂ (n+1)) V p.val
        (hisolated p.val (hfinite.mem_toFinset.mp p.property))
        (hinterior p.val (hfinite.mem_toFinset.mp p.property)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact hindex p
    _ = _ := (hχ ℚ).2

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
