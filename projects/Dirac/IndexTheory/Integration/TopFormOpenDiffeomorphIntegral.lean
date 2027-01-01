import IndexTheory.Integration.TopFormOpenSubsetIntegral
import IndexTheory.Integration.TopFormChangeVariables

/-! # Top-form change of variables between open submanifolds -/
noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Nontrivial F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N] {n : ℕ}

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U

/-- An orientation-preserving diffeomorphism between open subsets gives the
ambient top-form integral on the actual image of every Borel source set. -/
theorem integralTopFormOn_openDiffeomorph
    (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric J N)
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation J N n)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : U ≃ₘ⟮I,J⟯ V)
    (hΦ : Φ.preservesOrientation (oM.restrictOpen U) (oN.restrictOpen V))
    (α : DifferentialForm J N n) {s : Set U} (hs : MeasurableSet s) :
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    integralTopFormOn (q.restrictOpen U) (oM.restrictOpen U)
      (DifferentialForm.pullback ((Subtype.val : V → N) ∘ Φ)
        (contMDiff_subtype_val.comp Φ.contMDiff) α) s =
      integralTopFormOn g oN α ((Subtype.val : V → N) '' (Φ '' s)) := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  have hc := integralTopFormOn_pullback (q.restrictOpen U) (g.restrictOpen V)
    Φ (oM.restrictOpen U) (oN.restrictOpen V) hΦ
    (DifferentialForm.pullback (Subtype.val : V → N) contMDiff_subtype_val α) hs
  have hi := integralTopFormOn_restrictOpen g oN V α ((Subtype.val : V → N) '' (Φ '' s))
  have himage : (Subtype.val : V → N) '' (Φ '' s) ⊆ V := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  rw [Subtype.val_injective.preimage_image, inter_eq_left.mpr himage] at hi
  rw [DifferentialForm.pullback_comp Φ Φ.contMDiff (Subtype.val : V → N)
    contMDiff_subtype_val α]
  exact hc.trans hi

end IndexTheory
