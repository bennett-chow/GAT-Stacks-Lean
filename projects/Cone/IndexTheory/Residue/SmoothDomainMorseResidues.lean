import IndexTheory.Residue.FiniteResidueBallCharts
import IndexTheory.Topology.SmoothDomainMorseField

/-! # Actual Morse residue balls in a compact smooth domain -/
noncomputable section
open Bundle Set Filter Manifold Metric Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.MetricUnitTangent
open IndexTheory

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {K : Set M} (C : SmoothBoundaryAtlas (𝓡 4) 4 K)

/-- The actual induced-metric outward Morse gradient admits disjoint interior
residue balls. Each sphere carries its true normalized field, whose angular
integral plus the ball Euler integral equals the independent local index.
These same local indices sum to the rational homological Euler characteristic. -/
theorem exists_outward_gradient_residue_ballCharts
    (hK : IsCompact K) (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4) (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∃ f : C^∞⟮𝓡∂ 4, K; ℝ⟯,
    ∃ V : (x : K) → TangentSpace (𝓡∂ 4) x,
      V = gradientFun (C.inducedMetric g) f ∧
    ∃ _ : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ 4) K)),
      (∀ x, (𝓡∂ 4).IsBoundaryPoint x →
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) (V x) < 0) ∧
    ∃ hfinite : {x | V x = 0}.Finite,
    ∃ Z : (p : hfinite.toFinset) → (x : M) → TangentSpace (𝓡 4) x,
    ∃ hZ : ∀ p, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Z p x⟩ : TangentBundle (𝓡 4) M)),
    ∃ hi : ∀ p, VectorField.HasContinuousIsolatedZero (𝓡 4) (Z p) p.val.val,
    ∃ b : hfinite.toFinset → BallChart 4 (𝓡 4) M,
      (∀ p, (b p).chart 0 = p.val.val) ∧
      (∀ p, (b p).chart '' closedBall (0 : E4) 2 ⊆ interior K) ∧
      (∀ p x, x ∈ (b p).chart '' closedBall (0 : E4) 2 → ∀ hx : x ∈ K,
        Z p x = mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩)) ∧
      Pairwise (fun p q : hfinite.toFinset => Disjoint
        ((b p).chart '' closedBall (0 : E4) 2)
        ((b q).chart '' closedBall (0 : E4) 2)) ∧
      (∀ p x (hx : x ∈ (b p).chart.source), Orientation.map (Fin 4)
        (((b p).chart.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
            o.orientation ((b p).chart x)) ∧
    ∃ q : hfinite.toFinset → C^∞⟮𝓡 3, S3; 𝓡 4, M⟯,
      (∀ p x, q p x = (b p).chart x.val) ∧
    ∃ hne : ∀ p x, Z p (q p x) ≠ 0,
      (∀ p,
        integralTopForm σ (sphereOrientation 3 (by decide))
          (DifferentialForm.pullback
            (normalizeAlong g (q p) (fun x => Z p (q p x))
              ((hZ p).comp (q p).contMDiff) (hne p))
            (normalizeAlong g (q p) (fun x => Z p (q p x))
              ((hZ p).comp (q p).contMDiff) (hne p)).contMDiff (AngularForm.four g o)) +
        integralTopFormOn g o (EulerForm.four g o)
          ((b p).chart '' closedBall (0 : E4) 1) =
        (VectorField.index (𝓡 4) (Z p) p.val.val (hi p) : ℝ)) ∧
      Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (∑ p : hfinite.toFinset, VectorField.index (𝓡 4) (Z p) p.val.val (hi p)) =
        Homology.eulerChar ℚ (TopCat.of K) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  classical
  obtain ⟨f,V,hgrad,hV,hout,hfinite,Z,hZ,hiZ,hp,hdet,hgerm,hhom,hχ⟩ :=
    C.exists_outward_gradient_ambient_indices_eq_eulerChar hK g
  let W (p : hfinite.toFinset) : Set M :=
    {x | ∀ hx : x ∈ K, Z p x =
      mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩)} ∩ interior K
  have hW (p : hfinite.toFinset) : W p ∈ 𝓝 p.val.val :=
    (hgerm p).and (isOpen_interior.mem_nhds (hp p))
  have hinj : Function.Injective (fun p : hfinite.toFinset => p.val.val) := by
    intro p q he
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨hi,b,hcenter,hsub,hdis,hpos,q,hq,hne,hres⟩ :=
    IndexTheory.Residue.exists_pairwise_disjoint_residue_ballCharts g o
      (fun p : hfinite.toFinset => p.val.val) hinj Z hZ (fun p => (hiZ p).zero) hdet σ W hW
  refine ⟨f,V,hgrad,hV,hout,hfinite,Z,hZ,hi,b,hcenter,?_,?_,hdis,hpos,q,hq,hne,hres,hhom,?_⟩
  · intro p x hx
    exact (hsub p hx).2
  · intro p x hx hxK
    exact (hsub p hx).1 hxK
  · exact hχ

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
