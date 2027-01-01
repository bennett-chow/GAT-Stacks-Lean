import Continuation.SignatureMetricHodge.VolumeOrientation

/-! Reversing the actual volume reverses the actual exterior Hodge operator. -/

noncomputable section

namespace exteriorPower

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem cast_volume_neg {d n : ℕ} (h : d = n)
    (v w : (⋀[R]^n V) →ₗ[R] R) (hw : w = -v) :
    (h ▸ w : (⋀[R]^d V) →ₗ[R] R) =
      -(h ▸ v : (⋀[R]^d V) →ₗ[R] R) := by
  cases h
  exact hw

/-- Negating the volume map negates the actual wedge pairing in complementary degrees. -/
theorem wedgePairing_eq_neg_of_volume_eq_neg
    (v w : (⋀[R]^(Module.finrank R V) V) ≃ₗ[R] R)
    (hw : w.toLinearMap = -v.toLinearMap) {k l : ℕ}
    (h : k + l = Module.finrank R V) :
    wedgePairing w h = -wedgePairing v h := by
  have hc := cast_volume_neg h v.toLinearMap w.toLinearMap hw
  change (wedge R V k l).compr₂ (h ▸ w.toLinearMap) =
    -(wedge R V k l).compr₂ (h ▸ v.toLinearMap)
  rw [hc]
  rfl

/-- Negating volume negates the actual Hodge linear map for a fixed nondegenerate pairing. -/
theorem hodgeStar_eq_neg_of_volume_eq_neg [Module.Finite R V] [Module.Free R V]
    (B : LinearMap.BilinForm R V) (hB : Function.Bijective B)
    (v w : (⋀[R]^(Module.finrank R V) V) ≃ₗ[R] R)
    (hw : w.toLinearMap = -v.toLinearMap) {k l : ℕ}
    (h : k + l = Module.finrank R V) :
    (hodgeStar B hB w h).toLinearMap = -(hodgeStar B hB v h).toLinearMap := by
  apply LinearMap.ext
  intro u
  change hodgeStar B hB w h u = -hodgeStar B hB v h u
  apply (B.bijective_exteriorPower l hB).injective
  simp [hodgeStar, wedgePairing_eq_neg_of_volume_eq_neg v w hw h]

end exteriorPower

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reversing the original manifold orientation negates its actual tangent Hodge operator. -/
theorem metric_hodgeStar_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o.opposite x)
      o.dimension_eq.symm).toLinearMap =
      -(exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
        o.dimension_eq.symm).toLinearMap :=
  exteriorPower.hodgeStar_eq_neg_of_volume_eq_neg _ _ _ _
    (metricExteriorVolume_opposite g o x) _

end IndexTheory
