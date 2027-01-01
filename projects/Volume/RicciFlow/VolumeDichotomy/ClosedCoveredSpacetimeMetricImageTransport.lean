/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricImage

/-! # Exact isometry of the prescribed partial chart into its image metric

All derivative identities use the given partial inverse. The proof is local
on its actual source and target and assumes neither domain is all of space.
-/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]

set_option backward.isDefEq.respectTransparency false in
private theorem partial_inverse_derivative
    (Φ : PartialDiffeomorph I J M N ∞) (z : N) (hz : z ∈ Φ.target)
    (v : TangentSpace J z) :
    mfderiv I J Φ (Φ.symm z) (mfderiv J I Φ.symm z v) = v := by
  have inverse : (fun y : N => Φ (Φ.symm y)) =ᶠ[𝓝 z] (fun y => y) :=
    Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hz) (fun y hy => Φ.right_inv' hy)
  have forward : MDifferentiableAt I J Φ (Φ.symm z) :=
    (Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds (Φ.map_target' hz))).mdifferentiableAt (by simp)
  have backward : MDifferentiableAt J I Φ.symm z :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have equal := congrArg (fun D => D v) (inverse.mfderiv_eq (I := J) (I' := J))
  change mfderiv J J (Φ ∘ Φ.symm) z v = mfderiv J J id z v at equal
  rw [mfderiv_comp z forward backward] at equal
  change mfderiv I J Φ (Φ.symm z) (mfderiv J I Φ.symm z v) = mfderiv J J id z v at equal
  rw [mfderiv_id] at equal
  change mfderiv I J Φ (Φ.symm z) (mfderiv J I Φ.symm z v) = v at equal
  exact equal

set_option backward.isDefEq.respectTransparency false in
private theorem inverse_on_image_derivative
    (Φ : PartialDiffeomorph I J M N ∞) (z : characteristicMetricImageDomain Φ)
    (v : TangentSpace J z) :
    mfderiv J I (fun y : characteristicMetricImageDomain Φ => Φ.symm y.val) z v =
      mfderiv J I Φ.symm z.val v := by
  have backward : MDifferentiableAt J I Φ.symm z.val :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds z.2)).mdifferentiableAt (by simp)
  have inclusion : MDifferentiableAt J J
      (Subtype.val : characteristicMetricImageDomain Φ → N) z :=
    (contMDiff_subtype_val (I := J) (U := characteristicMetricImageDomain Φ)
      (n := ∞)).mdifferentiableAt (by simp)
  change mfderiv J I (Φ.symm ∘ Subtype.val) z v = _
  rw [mfderiv_comp z backward inclusion, mfderiv_subtype_val]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space N]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- The original partial chart is exactly isometric onto the constructed
image metric, on its original source, with its actual differential. -/
theorem characteristicPartialImageMetric_pullback
    (Φ : PartialDiffeomorph I J M N ∞) (g : SmoothRiemannianMetric I M)
    (p : M) (hp : p ∈ Φ.source) (v w : TangentSpace I p) :
    (characteristicPartialImageMetric Φ g).inner
      ⟨Φ p, Φ.map_source' hp⟩ (mfderiv I J Φ p v) (mfderiv I J Φ p w) =
      g.inner p v w := by
  have left (u : TangentSpace I p) :
      mfderiv J I Φ.symm (Φ p) (mfderiv I J Φ p u) = u := by
    have h := partial_inverse_derivative Φ.symm p hp u
    change mfderiv J I Φ.symm (Φ p) (mfderiv I J Φ p u) = u at h
    exact h
  rw [characteristicPartialImageMetric_inner,
    inverse_on_image_derivative, inverse_on_image_derivative]
  change g.inner (Φ.symm (Φ p))
    (mfderiv J I Φ.symm (Φ p) (mfderiv I J Φ p v))
    (mfderiv J I Φ.symm (Φ p) (mfderiv I J Φ p w)) = g.inner p v w
  rw [left v, left w]
  exact congrArg (fun x => g.inner x v w) (Φ.left_inv' hp)

variable {G L P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace L] {K' : ModelWithCorners ℝ G L}
  [TopologicalSpace P] [ChartedSpace L P] [IsManifold K' ∞ P]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- Preservation by the actual inverse-chart composition implies equality
of the two image metrics at their common point. The composition and its
differential are the original ones. -/
theorem characteristicPartialImageMetric_overlap
    (Φ : PartialDiffeomorph I J M N ∞) (Ψ : PartialDiffeomorph K' J P N ∞)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric K' P)
    (z : N) (hzΦ : z ∈ Φ.target) (hzΨ : z ∈ Ψ.target)
    (compatible : ∀ a b : TangentSpace I (Φ.symm z),
      h.inner (Ψ.symm (Φ (Φ.symm z)))
        (mfderiv I K' (Ψ.symm ∘ Φ) (Φ.symm z) a)
        (mfderiv I K' (Ψ.symm ∘ Φ) (Φ.symm z) b) = g.inner (Φ.symm z) a b)
    (v w : TangentSpace J z) :
    (characteristicPartialImageMetric Φ g).inner ⟨z, hzΦ⟩ v w =
      (characteristicPartialImageMetric Ψ h).inner ⟨z, hzΨ⟩ v w := by
  have point : Φ (Φ.symm z) = z := Φ.right_inv' hzΦ
  have forward : MDifferentiableAt I J Φ (Φ.symm z) :=
    (Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds (Φ.map_target' hzΦ))).mdifferentiableAt (by simp)
  have backward : MDifferentiableAt J K' Ψ.symm (Φ (Φ.symm z)) :=
    (Ψ.contMDiffOn_invFun.contMDiffAt
      (Ψ.open_target.mem_nhds (by rw [point]; exact hzΨ))).mdifferentiableAt
      (by simp)
  have computed (u : TangentSpace J z) :
      mfderiv I K' (Ψ.symm ∘ Φ) (Φ.symm z) (mfderiv J I Φ.symm z u) =
        mfderiv J K' Ψ.symm z u := by
    rw [mfderiv_comp (Φ.symm z) backward forward]
    change mfderiv J K' Ψ.symm (Φ (Φ.symm z))
      (mfderiv I J Φ (Φ.symm z) (mfderiv J I Φ.symm z u)) = _
    rw [partial_inverse_derivative Φ z hzΦ u, point]
  have equality := compatible (mfderiv J I Φ.symm z v) (mfderiv J I Φ.symm z w)
  rw [computed v, computed w, point] at equality
  simp only [characteristicPartialImageMetric_inner]
  have left := congrArg₂ (fun a b => g.inner (Φ.symm z) a b)
    (inverse_on_image_derivative Φ ⟨z, hzΦ⟩ v) (inverse_on_image_derivative Φ ⟨z, hzΦ⟩ w)
  have right := congrArg₂ (fun a b => h.inner (Ψ.symm z) a b)
    (inverse_on_image_derivative Ψ ⟨z, hzΨ⟩ v) (inverse_on_image_derivative Ψ ⟨z, hzΨ⟩ w)
  exact left.trans (equality.symm.trans right.symm)

end RicciFlow.VolumeDichotomy
