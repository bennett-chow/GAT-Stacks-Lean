import IndexTheory.Algebra.ExteriorHodgeContraction
import IndexTheory.Geometry.OddSignatureOperator3

/-! # Actual metric Hodge star as a finite contraction, in every degree -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem metricExteriorVolume_cast {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (v : Fin n → TangentSpace I x) :
    (o.dimension_eq.symm ▸ (metricExteriorVolume g o x).toLinearMap)
      (exteriorPower.ιMulti ℝ n v) = metricVolumeFormAt g o x v := by
  have hn := o.dimension_eq
  subst n
  exact metricExteriorVolume_ιMulti g o x v

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual Hodge star is the normalized contraction of the input with the
actual metric volume form. The orthonormal basis is arbitrary, need not be
positively oriented, and may be empty in dimension zero. -/
theorem metricHodgeStarAt_contraction {n k l : ℕ} (hkl : k + l = n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → TangentSpace I x) :
    metricHodgeStarAt hkl g o x α v = (k.factorial : ℝ)⁻¹ *
      ∑ j : Fin k → Fin n, α (fun i => b (j i)) *
        metricVolumeFormAt g o x (Fin.append (fun i => b (j i)) v ∘ finCongr hkl.symm) := by
  subst n
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  have hB : Function.Bijective (innerₗ (TangentSpace I x)) := by
    have hi : Function.Injective (innerₗ (TangentSpace I x)) := by
      intro u v h
      apply ext_inner_right ℝ
      intro w
      exact congrArg (fun f : TangentSpace I x →ₗ[ℝ] ℝ => f w) h
    exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left
  change exteriorPower.musicalEquiv l
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) hB
      (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv k).symm α)) v = _
  erw [exteriorPower.musical_hodgeStar_contraction e hB
    (metricExteriorVolume g o x) o.dimension_eq.symm (metricVolumeFormAt g o x)
    (metricExteriorVolume_cast g o x)]
  simp [e]

end IndexTheory
