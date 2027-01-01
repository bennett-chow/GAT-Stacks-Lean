import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.LocalTrivialization
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Tensor.RSTensor.Defs
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Bundle.Orientation.FrameTransport
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Positive local orthonormal frames

An actual smooth metric and manifold orientation produce positively oriented
local orthonormal frames. The proof refines the existing smooth coframes to
the open positive-orientation locus.
-/

open Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem orientation_compatible {n : ℕ} (o : ManifoldOrientation I M n) :
    DifferentialGeometry.VectorBundle.IsCompatibleOrientation (F := E)
      (tangentBundleCore I M).Fiber o.orientation := by
  intro x
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨U, hU, hxU, hsub, hconst⟩ := o.locally_constant x x hx
  refine ⟨trivializationAt E (tangentBundleCore I M).Fiber x, inferInstance, U,
    hU.mem_nhds hxU, hsub, o.inChart x x hx, ?_⟩
  intro y hy
  exact hconst y hy

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth positively oriented local frames orthonormal for the specified
metric. No global frame or orientability witness is assumed beyond `o`. -/
theorem exists_pos_metricOrthonormalFrame {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (hn : 0 < n) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ b : (x : M) → Module.Basis (Fin n) ℝ (TangentSpace I x),
        (∀ i, ContMDiffOn I I.tangent ∞
          (fun x => (⟨x, b x i⟩ : TangentBundle I M)) U) ∧
        (∀ x ∈ U, ∀ i j, g.inner x (b x i) (b x j) = if i = j then 1 else 0) ∧
        (∀ x ∈ U, (b x).orientation = o.orientation x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b₀ := (o.orientation x₀).finOrthonormalBasis hn o.dimension_eq
  obtain ⟨U, hU, hx₀, q, hq₀, hback, _⟩ :=
    LinearIsometryEquiv.exists_contMDiff_coframe_trivialization_to
      (I := I) (F := E) (n := ∞) x₀ b₀.repr
  let b : (x : M) → OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
    fun x => OrthonormalBasis.ofRepr (q x)
  have hb (i : Fin n) : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, b x i⟩ : TangentBundle I M)) U := by
    convert! hback.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := EuclideanSpace.single i (1 : ℝ))))
      (fun x hx => ⟨hx, Set.mem_univ _⟩) using 1
    funext x
    congr 1
    exact congrFun (OrthonormalBasis.coe_ofRepr (q x)) i
  have hb₀ : (b x₀).toBasis.orientation = o.orientation x₀ := by
    change (OrthonormalBasis.ofRepr (q x₀)).toBasis.orientation = _
    rw [hq₀]
    exact (o.orientation x₀).finOrthonormalBasis_orientation hn o.dimension_eq
  let V : Opens M := ⟨U, hU⟩
  have hbc (i : Fin n) : Continuous
      (fun x : V => (⟨x.1, b x.1 i⟩ : (tangentBundleCore I M).TotalSpace)) :=
    ((hb i).comp_contMDiff (contMDiff_subtype_val (U := V)) (fun x => x.2)).continuous
  have hlocal := DifferentialGeometry.VectorBundle.isLocallyConstant_frame_orientation
    (tangentBundleCore I M) o.dimension_eq (fun x : V => x.1) continuous_subtype_val
    o.orientation (orientation_compatible o) (fun x => (b x.1).toBasis) hbc
  let P : Set V := {x | (b x.1).toBasis.orientation = o.orientation x.1}
  have hP : IsOpen P := by
    convert! hlocal.isOpen_fiber True using 1
    ext x
    simp only [P, Set.mem_ofPred_eq, eq_iff_iff, iff_true]
    rfl
  let W : Set M := Subtype.val '' P
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ hP
  have hsub : W ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  refine ⟨W, hW, ⟨⟨x₀, hx₀⟩, hb₀, rfl⟩,
    (fun x => (b x).toBasis), (fun i => (hb i).mono hsub), ?_, ?_⟩
  · intro x _ i j
    exact (b x).inner_eq_ite i j
  · rintro x ⟨y, hy, rfl⟩
    exact hy

end IndexTheory
