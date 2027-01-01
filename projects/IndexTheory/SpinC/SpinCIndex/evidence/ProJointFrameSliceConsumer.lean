import SpinCIndex.evidence.ProCoordinateJetConsumer

/-! Slice the SAME joint frame on an actual retained partial diffeomorphism.
Joint inverse-column smoothness gives the local column smoothness required by
the original connection API. No fixed-center frame is selected. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProCoordinateJetConsumer
namespace IndexTheory.SpinCIndex.ProJointFrameSliceConsumer

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I ∞ F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- Restrict the original joint evaluation along the constant-center map.
The target inclusion is an actual domain condition, not a smoothness premise. -/
theorem joint_inverseFrame_slice_contMDiffOn
    (q : M → ∀ y, V y ≃ₗᵢ[ℝ] F) {O : Set (M × M)}
    (hqi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × (M × F) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace F V))
      {z | (z.1, z.2.1) ∈ O})
    (p : M) {T : Set M} (hT : ∀ y ∈ T, (p, y) ∈ O) (ξ : F) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q p y).symm ξ⟩ : TotalSpace F V)) T := by
  exact hqi.comp
    (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)).contMDiffOn
    (fun y hy => hT y hy)

/-- The SAME joint coframe has smooth actual pulled coefficients, zero center
connection and the half-curvature jet on each retained radial chart. All three
facts are derived from the original smooth connection and the joint frame. -/
theorem joint_radialFrame_slice_jets
    (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : M → ∀ y, V y ≃ₗᵢ[ℝ] F) {O : Set (M × M)}
    (hqi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × (M × F) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace F V))
      {z | (z.1, z.2.1) ∈ O})
    (p : M) (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (hT : ∀ y ∈ Φ.target, (p, y) ∈ O) (h₀ : (0 : D) ∈ Φ.source)
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov (q p) Φ z z = 0) :
    (∀ x ∈ Φ.source, ContDiffAt ℝ ∞ (pulledColumnConnectionForm cov (q p) Φ) x) ∧
      columnConnectionForm cov (q p) (Φ 0) = 0 ∧
      ∀ (v w : D) (ξ : F),
        let X := coordinateVectorField Φ v
        let Y := coordinateVectorField Φ w
        fderiv ℝ (pulledColumnConnectionForm cov (q p) Φ) 0 v w ξ =
          (1 / 2 : ℝ) • q p (Φ 0)
            (cov (fun y => cov (fun z => (q p z).symm ξ) y (Y y)) (Φ 0) (X (Φ 0)) -
             cov (fun y => cov (fun z => (q p z).symm ξ) y (X y)) (Φ 0) (Y (Φ 0))) := by
  have hq := joint_inverseFrame_slice_contMDiffOn q hqi p hT
  have ha (x : D) (hx : x ∈ Φ.source) :=
    original_pulledColumn_contDiffAt cov hc (q p) Φ hq hx
  refine ⟨ha, ?_, ?_⟩
  · exact coordinate_radial_columnConnection_zero cov (q p) Φ h₀
      ((ha 0 h₀).differentiableAt (by simp)) hrad
  · exact coordinate_radial_columnConnection_first_jet cov (q p) Φ h₀ hq
      ((ha 0 h₀).of_le (by norm_num)) hrad

#check @joint_inverseFrame_slice_contMDiffOn
#print axioms joint_inverseFrame_slice_contMDiffOn
#check @joint_radialFrame_slice_jets
#print axioms joint_radialFrame_slice_jets

end IndexTheory.SpinCIndex.ProJointFrameSliceConsumer
