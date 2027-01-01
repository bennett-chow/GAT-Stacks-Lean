import IndexTheory.Geometry.UnitSphereBundleOrientedFrames
import IndexTheory.Topology.ModelOrientation
import DifferentialGeometry.Topology.Manifold.OrientationDiffeomorphTransport
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

/-! # Positive metric frames on centered coordinate balls -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The metric and orientation produce a centered, positive ball chart together
with a smooth positive orthonormal frame on its whole image. -/
theorem exists_positive_ball_chart_frame
    (hn : 0 < n) (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n) (p : M) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ∃ V : Opens M,
    ∃ Φ : (⟨ball (0 : (EuclideanSpace ℝ (Fin n))) ρ,isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≃ₘ⟮𝓡 n,𝓡 n⟯ V,
      (Φ ⟨0,mem_ball_self hρ⟩).val = p ∧
      Φ.preservesOrientation
        ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
          (by simp)).restrictOpen ⟨ball (0 : (EuclideanSpace ℝ (Fin n))) ρ,isOpen_ball⟩) (o.restrictOpen V) ∧
      ∃ b : (y : (⟨ball (0 : (EuclideanSpace ℝ (Fin n))) ρ,isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))) →
        Basis (Fin n) ℝ (TangentSpace (𝓡 n) (Φ y).val),
        (∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i=j then 1 else 0) ∧
        (∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
          (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 n) M))) ∧
        (∀ y, (b y).orientation = o.orientation (Φ y).val) := by
  obtain ⟨W,hWo,hpW,b,hbs,hbON,hbpos⟩ := exists_pos_metricOrthonormalFrame g o hn p
  let c := DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart (I := 𝓡 n) p
  let ψ := (DifferentialGeometry.Topology.translateDiffeomorph (c p)).toPartialDiffeomorph.trans c.symm
  have hψs : (0 : (EuclideanSpace ℝ (Fin n))) ∈ ψ.source := by
    refine ⟨mem_univ _,?_⟩
    change (0 : (EuclideanSpace ℝ (Fin n))) + c p ∈ c.target
    rw [zero_add]
    exact c.map_source' (mem_extChartAt_source p)
  have hψp : ψ (0 : (EuclideanSpace ℝ (Fin n))) = p := by
    change c.symm (0 + c p) = p
    rw [zero_add]
    exact c.left_inv' (mem_extChartAt_source p)
  let Q := (ψ.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hψs).mfderivToContinuousLinearEquiv (by simp)
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)) := (e.equiv (b p) (Equiv.refl _)).toContinuousLinearEquiv
  let L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)) := B.trans Q.symm
  let F := L.toDiffeomorph.toPartialDiffeomorph.trans ψ
  have hFs : (0 : (EuclideanSpace ℝ (Fin n))) ∈ F.source := by
    refine ⟨mem_univ _,?_⟩
    change L 0 ∈ ψ.source
    simpa only [map_zero] using hψs
  have hFp : F (0 : (EuclideanSpace ℝ (Fin n))) = p := by
    change ψ (L 0) = p
    rw [map_zero,hψp]
  let A := F.source ∩ F ⁻¹' W
  have hAo : IsOpen A := F.toOpenPartialHomeomorph.isOpen_inter_preimage hWo
  have h0A : (0 : (EuclideanSpace ℝ (Fin n))) ∈ A := by
    refine ⟨hFs,?_⟩
    change F 0 ∈ W
    rw [hFp]
    exact hpW
  obtain ⟨ρ,hρ,hρA⟩ := Metric.mem_nhds_iff.mp (hAo.mem_nhds h0A)
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball (0 : (EuclideanSpace ℝ (Fin n))) ρ,isOpen_ball⟩
  have hUF : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ F.source := fun x hx => (hρA hx).1
  let V : Opens M := ⟨F '' (U : Set (EuclideanSpace ℝ (Fin n))),DifferentialGeometry.image_opens_isOpen F hUF⟩
  let Φ : U ≃ₘ⟮𝓡 n,𝓡 n⟯ V := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo F hUF
  let a : U := ⟨0,mem_ball_self hρ⟩
  have hΦp : (Φ a).val = p := hFp
  have hΦW (y : U) : (Φ y).val ∈ W := (hρA y.property).2
  let : PreconnectedSpace U := Subtype.preconnectedSpace (convex_ball (0 : (EuclideanSpace ℝ (Fin n))) ρ).isPreconnected
  let : PreconnectedSpace V := Φ.surjective.denseRange.preconnectedSpace Φ.continuous
  have hder : (Φ.mfderivToContinuousLinearEquiv (by simp) a).toLinearEquiv = B.toLinearEquiv := by
    ext v
    change mfderiv (𝓡 n) (𝓡 n) Φ a v = B v
    rw [DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo F hUF a v]
    have hd := mfderiv_comp (0 : (EuclideanSpace ℝ (Fin n)))
      (ψ.mdifferentiableAt (by simp) (by simpa only [ContinuousLinearEquiv.coe_toDiffeomorph,map_zero] using hψs))
      (L.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    change mfderiv (𝓡 n) (𝓡 n) (ψ ∘ L) 0 = _ at hd
    change mfderiv (𝓡 n) (𝓡 n) (ψ ∘ L) 0 (v : (EuclideanSpace ℝ (Fin n))) = B v
    rw [hd]
    simp only [ContinuousLinearEquiv.coe_toDiffeomorph]
    rw [mfderiv_eq_fderiv, L.fderiv,map_zero]
    change Q (L v) = B v
    exact Q.apply_symm_apply (B v)
  have hBbasis : e.map B.toLinearEquiv = b p := by
    ext i : 1
    change e.equiv (b p) (Equiv.refl _) (e i) = b p i
    simp only [Basis.equiv_apply,Equiv.refl_apply]
  have hΦpos : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace e.orientation (by simp)).restrictOpen U)
      (o.restrictOpen V) := by
    apply Diffeomorph.preservesOrientation_of_eq_at Φ _ _ a
    change Orientation.map (Fin n) (Φ.mfderivToContinuousLinearEquiv (by simp) a).toLinearEquiv
      e.orientation = o.orientation (Φ a).val
    rw [hder]
    change Orientation.map (Fin n) B.toLinearEquiv e.orientation = o.orientation (Φ a).val
    rw [← Basis.orientation_map,hBbasis,hΦp]
    exact hbpos p hpW
  refine ⟨ρ,hρ,V,Φ,hΦp,hΦpos,(fun y => b (Φ y).val),?_,?_,?_⟩
  · intro y i j
    exact hbON _ (hΦW y) i j
  · intro i
    exact (hbs i).comp_contMDiff (contMDiff_subtype_val.comp Φ.contMDiff) hΦW
  · intro y
    exact hbpos _ (hΦW y)

end IndexTheory
