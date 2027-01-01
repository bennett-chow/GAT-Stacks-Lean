import IndexTheory.Analysis.HomTensorL2JetBound
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion

/-! # Smooth tensor homomorphisms on spectral Sobolev spaces

The compact geometric coefficient field supplies an order-dependent bound.
The completed action agrees with the actual field on smooth tensors and with
all inclusions between integer Sobolev levels.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private def homTensorApplyLinear (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    SmoothCcTensor g 0 b →ₗ[ℝ] SmoothCcTensor g 0 c where
  toFun := homTensorRSFieldApply g 0 b c Q
  map_add' := by
    intro S T
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change Q x (S.toSection x + T.toSection x) = Q x (S.toSection x) + Q x (T.toSection x)
    exact map_add (Q x) _ _
  map_smul' := by
    intro a S
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change Q x (a • S.toSection x) = a • Q x (S.toSection x)
    exact map_smul (Q x) a _

private theorem homTensorApply_sobolev_bound
    (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 b,
      ‖ccTensorToHs g c (n : ℝ) (homTensorRSFieldApply g 0 b c Q S)‖ ≤
        C * ‖ccTensorToHs g b (n : ℝ) S‖ := by
  obtain ⟨Co, hCo, ho⟩ := hs_le_jet g c n
  obtain ⟨Ci, hCi, hi⟩ := hsJet_le g b n
  obtain ⟨Cq, hCq, hq⟩ := exists_homTensorRSFieldApply_jet_bound g 0 b c n Q
  refine ⟨Co * Cq * Ci, by positivity, fun S => ?_⟩
  calc
    _ ≤ Co * ∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad g 0 c j (homTensorRSFieldApply g 0 b c Q S)‖ := ho _
    _ ≤ Co * (Cq * ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g 0 b j S‖) :=
      mul_le_mul_of_nonneg_left (hq S) hCo
    _ ≤ Co * (Cq * (Ci * ‖ccTensorToHs g b (n : ℝ) S‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi S) hCq) hCo
    _ = (Co * Cq * Ci) * ‖ccTensorToHs g b (n : ℝ) S‖ := by ring

/-- The actual smooth bundle homomorphism acts boundedly at every integer
spectral Sobolev level. -/
def homTensorRSFieldHs (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    TensorHs g 0 b (n : ℝ) →L[ℝ] TensorHs g 0 c (n : ℝ) :=
  ((ccToHsLin g c (n : ℝ)).comp (homTensorApplyLinear g b c Q)).extendOfNorm
    (ccToHsLin g b (n : ℝ))

/-- Agreement with pointwise application of the given smooth field. -/
@[simp] theorem homTensorRSFieldHs_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) (S : SmoothCcTensor g 0 b) :
    homTensorRSFieldHs g b c n Q (ccTensorToHs g b (n : ℝ) S) =
      ccTensorToHs g c (n : ℝ) (homTensorRSFieldApply g 0 b c Q S) := by
  obtain ⟨C, _, hC⟩ := homTensorApply_sobolev_bound g b c n Q
  unfold homTensorRSFieldHs
  exact LinearMap.extendOfNorm_eq (ccToHsLin_dense g b (by positivity)) ⟨C, hC⟩ S

/-- Lowering the Sobolev level commutes with the same geometric action. -/
theorem tensorHsInclusion_homTensorRSFieldHs
    (g : SmoothRiemannianMetric I M) (b c : ℕ) {n m : ℕ} (h : n ≤ m)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) (u : TensorHs g 0 b (m : ℝ)) :
    tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
        (homTensorRSFieldHs g b c m Q u) =
      homTensorRSFieldHs g b c n Q
        (tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ)) u) := by
  let Jb := tensorHsInclusion (g := g) (r := 0) (s := b)
    (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
  let Jc := tensorHsInclusion (g := g) (r := 0) (s := c)
    (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
  refine (ccToHsLin_dense g b (by positivity : (0 : ℝ) ≤ (m : ℝ))).induction_on u ?_ ?_
  · exact isClosed_eq (Jc.continuous.comp (homTensorRSFieldHs g b c m Q).continuous)
      ((homTensorRSFieldHs g b c n Q).continuous.comp Jb.continuous)
  intro S
  simp only [ccToHsLin_apply, homTensorRSFieldHs_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs]

end IndexTheory.Analysis
