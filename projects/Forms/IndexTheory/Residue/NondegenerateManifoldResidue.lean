import IndexTheory.Topology.FrameLocalIndex
import IndexTheory.Residue.NondegenerateFieldResidue

/-! # The exact small-radius angular residue is the manifold vector-field index -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- For an actual smooth field with an intrinsically nondegenerate zero, every
sufficiently small positive coordinate sphere satisfies the exact angular
residue formula with the independently defined manifold vector-field index.
No coordinate determinant, index-integral equality, or boundary nonvanishing
premise is required: all three are produced from the given field. -/
theorem exists_field_residue_eq_index
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (V : Opens M)
    (Φ : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4) ≃ₘ⟮𝓡 4,𝓡 4⟯ V)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp)).restrictOpen ⟨ball (0 : E4) ρ,isOpen_ball⟩) (o.restrictOpen V))
    (b : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) →
      Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 4) M)))
    (ho : (b ⟨0,mem_ball_self hρ⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self hρ⟩).val)
    (Z : (x : M) → TangentSpace (𝓡 4) x)
    (hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) M)))
    (hz : Z (Φ ⟨0,mem_ball_self hρ⟩).val = 0)
    (hdet : LinearMap.det
      (DifferentialGeometry.VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :

    let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    ∃ hi : DifferentialGeometry.VectorField.HasContinuousIsolatedZero (𝓡 4) Z
      (Φ ⟨0,mem_ball_self hρ⟩).val,
    ∃ R > 0, ∃ hR : R < ρ,
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : S3, Z (q (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x)) ≠ 0,
    let top := normalizeAlong g (q.comp (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR)))
      (fun x => Z (q (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x)))
      (hZ.comp (q.comp (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR))).contMDiff) hne
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback top top.contMDiff (AngularForm.four g o)) +
    integralTopFormOn g o (EulerForm.four g o)
      (q '' ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r.val)) =
    (DifferentialGeometry.VectorField.index (𝓡 4) Z (Φ ⟨0,mem_ball_self hρ⟩).val hi : ℝ) := by
  let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  obtain ⟨hi,hf,hd,heq⟩ := exists_frameCoordinates_localDegree_eq_index g o U V Φ hΦ
    b hb hs ⟨0,mem_ball_self hρ⟩ ho Z hZ hz hdet
  obtain ⟨hc,R,hRpos,hRρ,hint⟩ := exists_field_residue_eq_localDegree hρ g o V Φ hΦ
    b hb hs ho (fun y => Z (q y)) (hZ.comp q.contMDiff) hz hd σ
  refine ⟨hi,R,hRpos,hRρ,?_⟩
  intro r
  obtain ⟨hne,hres⟩ := hint r
  refine ⟨hne,?_⟩
  exact hres.trans (congrArg (fun k : ℤ => (k : ℝ)) heq)

end IndexTheory.Residue
