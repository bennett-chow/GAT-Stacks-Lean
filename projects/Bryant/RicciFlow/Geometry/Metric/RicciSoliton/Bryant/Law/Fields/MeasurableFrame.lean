/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DirichletEnergy

/-! # Measurable orthonormal components of vector Sobolev limits

A countable collection of smooth local orthonormal frames gives measurable
components on the whole manifold. It presents the value and its covariant
derivative in fixed Euclidean spaces when taking strong integral limits.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M)
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A measurable orthonormal frame, with evaluation properties for smooth sections
and their covariant derivatives. -/
structure MeasurableTangentFrame where
  /-- An orthonormal basis of each tangent space with one common index set. -/
  vec : ι → (x : M) → TangentSpace I₄ x
  orth : ∀ x i j, g.inner x (vec i x) (vec j x) = if i = j then (1 : ℝ) else 0
  value_measurable : ∀ (V : Vec) i, Measurable fun x => g.inner x (vec i x) (V x)
  derivative_measurable : ∀ (V : Vec) i j,
    Measurable fun x => g.inner x (vec j x) ((LeviCivita g) V x (vec i x))

/-- Choose the first smooth frame defined at each point of a countable open cover. -/
theorem exists_measurableTangentFrame [Nonempty M] : Nonempty (MeasurableTangentFrame g) := by
  classical
  let O := fun p : M => smoothOrthoOpen (I := I₄) p
  have hO : ∀ x : M, IsOpen (O x) := fun _ => isOpen_interior
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover O hO
    (show (univ : Set M) ⊆ ⋃ x, O x from fun x _ => mem_iUnion.mpr ⟨x, mem_smoothOrthoOpen x⟩)
  have hh (x : M) : ∃ n, x ∈ O (p n) := mem_iUnion.mp (hp (mem_univ x))
  have hsel : Measurable fun x => Nat.find (hh x) :=
    @measurable_find M _ (fun x n => x ∈ O (p n)) (fun _ _ => Classical.propDecidable _)
      hh (fun n => (hO _).measurableSet)
  let F (n : ℕ) (i : ι) : Vec :=
    ⟨smoothOrthoFrame g (p n) i, smoothOrthoFrame_isSmooth g (p n) i⟩
  refine ⟨⟨fun i x => F (Nat.find (hh x)) i x, ?_, ?_, ?_⟩⟩
  · intro x i j
    exact smoothOrthoFrame_orthonormal g _ (interior_subset (Nat.find_spec (hh x))) i j
  · intro V i
    have hm : Measurable fun z : M × ℕ => g.inner z.1 (F z.2 i z.1) (V z.1) :=
      measurable_from_prod_countable_left fun n =>
        (vectorPairing g (F n i) V).contMDiff.continuous.measurable
    exact hm.comp (measurable_id.prodMk hsel)
  · intro V i j
    have hm : Measurable fun z : M × ℕ =>
        g.inner z.1 (F z.2 j z.1) ((LeviCivita g) V z.1 (F z.2 i z.1)) :=
      measurable_from_prod_countable_left fun n =>
        (vectorPairing g (F n j) (smoothNablaAlong g (F n i) V)).contMDiff.continuous.measurable
    exact hm.comp (measurable_id.prodMk hsel)

variable {g}
namespace MeasurableTangentFrame

omit [T3Space M] [SigmaCompactSpace M]

/-- Euclidean components in the measurable tangent frame. -/
def coords (F : MeasurableTangentFrame g) (x : M) (v : TangentSpace I₄ x) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => g.inner x (F.vec i x) v

/-- The coordinates are an actual isometry of each tangent metric norm. -/
theorem coords_norm_sq (F : MeasurableTangentFrame g) (x : M) (v : TangentSpace I₄ x) :
    ‖F.coords x v‖ ^ 2 = g.inner x v v := by
  rw [EuclideanSpace.real_norm_sq_eq, g_inner_eq_orthonormal_parseval_sum g x v v _ (F.orth x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm x v (F.vec i x), ← sq]
  rfl

/-- The Euclidean coordinates of a smooth tangent field are measurable. -/
theorem measurable_coords (F : MeasurableTangentFrame g) (V : Vec) :
    Measurable fun x => F.coords x (V x) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr (F.value_measurable V))

/-- Reconstruction in the original fiber. -/
def fromCoords (F : MeasurableTangentFrame g) (x : M) (v : EuclideanSpace ℝ ι) :
    TangentSpace I₄ x := ∑ i, v i • F.vec i x

/-- Reconstructing an arbitrary tangent field from its components preserves the field. -/
theorem fromCoords_coords (F : MeasurableTangentFrame g) (x : M) (v : TangentSpace I₄ x) :
    F.fromCoords x (F.coords x v) = v :=
  (Riemannian.expand_orthonormal g x (by rw [Fintype.card_fin]; rfl) _ (F.orth x) v).symm

/-- Euclidean components of an endomorphism in the same frame in both slots. -/
def homCoords (F : MeasurableTangentFrame g) (x : M)
    (A : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 fun ij => g.inner x (F.vec ij.2 x) (A (F.vec ij.1 x))

/-- These coordinates measure exactly the Hilbert–Schmidt norm of the first
covariant derivative of a smooth field. -/
theorem homCoords_cov_norm_sq (F : MeasurableTangentFrame g) (V : Vec) (x : M) :
    ‖F.homCoords x ((LeviCivita g) V x)‖ ^ 2 = vectorDerivativePairing g V V x := by
  let A := (LeviCivita g) V x
  let L := (g.inner x).bilinearComp A A
  have he (i : ι) : ∑ j, (F.homCoords x A (i, j)) ^ 2 =
      g.inner x (A (F.vec i x)) (A (F.vec i x)) := by
    exact (EuclideanSpace.real_norm_sq_eq (F.coords x (A (F.vec i x)))).symm.trans
      (F.coords_norm_sq x _)
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun i _ => he i).trans
    ((orthonormal_basis_bilin_trace g x L _ (F.orth x)).trans
      (orthonormal_basis_bilin_trace g x L _ (smoothOrthoFrame_orthonormal_at_center g x)).symm)

/-- Measurability of the Euclidean representative of the first covariant derivative. -/
theorem measurable_homCoords_cov (F : MeasurableTangentFrame g) (V : Vec) :
    Measurable fun x => F.homCoords x ((LeviCivita g) V x) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun ij => F.derivative_measurable V ij.1 ij.2)

end MeasurableTangentFrame
end BryantBlueprint
