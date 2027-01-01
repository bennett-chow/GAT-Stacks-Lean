import IndexTheory.Hodge.CollarGluingMinus
import IndexTheory.DeRham.DeRhamMayerVietoris
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Restricting the signature operator to an open submanifold -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Topology Manifold ContDiff

namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (U : Opens M)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

/-- The full signature Dirac operator commutes with restriction to an open submanifold,
with the metric and orientation restricted along the same inclusion. -/
theorem dirac_restrictOpen (Φ : FormsM) :
    (signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).dirac
      (pullbackT (Subtype.val : U → M) contMDiff_subtype_val Φ) =
      pullbackT (Subtype.val : U → M) contMDiff_subtype_val ((signatureComplex4 g o).dirac Φ) := by
  let L : ∀ q : U, TangentSpace (𝓡 4) q ≃L[ℝ] TangentSpace (𝓡 4) (q : M) :=
    fun _ => ContinuousLinearEquiv.refl ℝ _
  have hL : ∀ q v, L q v = mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q v := by
    intro q v
    rw [mfderiv_subtype_val]
    rfl
  have hi : ∀ q ∈ (univ : Set U), ∀ v w,
      g.inner (q : M) (L q v) (L q w) = (g.restrictOpen U).inner q v w := by
    intro q _ v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    rfl
  have ho : ∀ q ∈ (univ : Set U), Orientation.map (Fin 4) (L q).toLinearEquiv
      ((o.restrictOpen U).orientation q) = o.orientation (q : M) := by
    intro q _
    change Orientation.map (Fin 4) (LinearEquiv.refl ℝ _) (o.orientation (q : M)) = _
    rw [Orientation.map_refl]
    rfl
  have h (q : U) := mapPullAt_dirac (w := pullbackT (Subtype.val : U → M) contMDiff_subtype_val Φ) (α := Φ) (gN := g.restrictOpen U) (gM := g)
    (oN := o.restrictOpen U) (oM := o) contMDiff_subtype_val hL isOpen_univ hi ho
    (fun p _ => ⟨mapPullAt_pullback contMDiff_subtype_val hL Φ.1 p,
      mapPullAt_pullback contMDiff_subtype_val hL Φ.2.1 p,
      mapPullAt_pullback contMDiff_subtype_val hL Φ.2.2.1 p,
      mapPullAt_pullback contMDiff_subtype_val hL Φ.2.2.2.1 p,
      mapPullAt_pullback contMDiff_subtype_val hL Φ.2.2.2.2 p⟩) (mem_univ q)
  have he {k : ℕ} {α : DifferentialForm (𝓡 4) U k} {β : DifferentialForm (𝓡 4) M k}
      (hh : ∀ q, MapPullAt (Subtype.val : U → M) L α β q) :
      α = DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val β := by
    apply ContMDiffSection.ext
    intro q
    exact (hh q).trans (mapPullAt_pullback contMDiff_subtype_val hL β q).symm
  exact Prod.ext (he fun q => (h q).1) (Prod.ext (he fun q => (h q).2.1)
    (Prod.ext (he fun q => (h q).2.2.1)
      (Prod.ext (he fun q => (h q).2.2.2.1) (he fun q => (h q).2.2.2.2))))

end IndexTheory

end
