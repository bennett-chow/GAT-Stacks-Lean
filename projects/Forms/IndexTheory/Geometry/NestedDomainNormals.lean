import IndexTheory.Geometry.SmoothDomainLevelNormal

/-! # Normals of nested smooth domains agree on their common boundary -/
noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ} [NeZero n] {K L : Set M}

/-- For nested smooth domains with the same ambient metric, their actual
outward unit normals agree at every common boundary point. -/
theorem inclusion_outwardNormal_eq_of_subset
    (C : SmoothBoundaryAtlas I n K) (D : SmoothBoundaryAtlas I n L)
    (hLK : L ⊆ K) (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (x : BoundaryManifold (𝓡∂ n) K) (y : BoundaryManifold (𝓡∂ n) L),
      x.val.val = y.val.val →
      mfderiv (𝓡∂ n) I (Subtype.val : K → M) x.val
        (outwardNormal (C.inducedMetric g) x) =
      mfderiv (𝓡∂ n) I (Subtype.val : L → M) y.val
        (outwardNormal (D.inducedMetric g) y) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro x y hxy
  let φ := C.ambientChart x.val
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n))
  let f : M → ℝ := ℓ ∘ φ
  have hφ : MDifferentiableAt I (𝓡 n) φ x.val.val :=
    (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds (C.mem_source x.val))).mdifferentiableAt (by simp)
  have hℓ : MDifferentiableAt (𝓡 n) 𝓘(ℝ,ℝ) ℓ (φ x.val.val) :=
    (ℓ.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x.val.val := hℓ.comp x.val.val hφ
  have hdf : mfderiv I 𝓘(ℝ,ℝ) f x.val.val = ℓ ∘L mfderiv I (𝓡 n) φ x.val.val := by
    rw [mfderiv_comp x.val.val hℓ hφ,mfderiv_eq_fderiv,ℓ.fderiv]
    rfl
  have hreg : mfderiv I 𝓘(ℝ,ℝ) f x.val.val ≠ 0 := by
    intro hz
    let A := (φ.isLocalDiffeomorphAt I (𝓡 n) ∞ (C.mem_source x.val)).mfderivToContinuousLinearEquiv (by simp)
    obtain ⟨v,hv⟩ := A.surjective (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    have he := congrArg (fun F : TangentSpace I x.val.val →L[ℝ] ℝ => F v) hz
    rw [hdf] at he
    change ℓ (A v) = 0 at he
    rw [hv] at he
    norm_num [ℓ,EuclideanSpace.proj] at he
  have hfx : f x.val.val = 0 := by
    change -(C.ambientChart x.val x.val.val 0) = 0
    rw [(C.isBoundaryPoint_iff x.val).mp x.property,neg_zero]
  have hmaxK : IsLocalMax (f ∘ (Subtype.val : K → M)) x.val := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (C.mem_source x.val))] with z hz
    change f z.val ≤ f x.val.val
    rw [hfx]
    exact neg_nonpos.mpr ((C.mem_iff x.val z.val hz).mp z.property)
  have hmaxL : IsLocalMax (f ∘ (Subtype.val : L → M)) y.val := by
    have hys : y.val.val ∈ φ.source := hxy ▸ C.mem_source x.val
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hys)] with z hz
    change f z.val ≤ f y.val.val
    rw [← hxy,hfx]
    exact neg_nonpos.mpr ((C.mem_iff x.val z.val hz).mp (hLK z.property))
  have hC := C.inclusion_outwardNormal_eq_levelSetOutwardNormal g x f hf hreg hmaxK
  have hD := D.inclusion_outwardNormal_eq_levelSetOutwardNormal g y f (hxy ▸ hf) (hxy ▸ hreg) hmaxL
  exact hC.trans ((congrArg (fun p : M => (levelSetOutwardNormal g f p : E)) hxy).trans hD.symm)

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
