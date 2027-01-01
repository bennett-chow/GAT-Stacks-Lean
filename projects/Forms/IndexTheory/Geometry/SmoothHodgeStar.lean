import IndexTheory.Tensor.AlternatingPartialEvaluation
import IndexTheory.Tensor.AlternatingBlockSwap
import IndexTheory.Geometry.LocalFormPairing
import IndexTheory.Geometry.MetricHodgeStarContraction
import IndexTheory.Geometry.MetricHodgeStarIdentities
import IndexTheory.Integration.MetricVolumeFormRegularity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! # The actual smooth Hodge star in every finite dimension and degree

Smoothness follows from local frame coefficients, partial evaluation of the
actual smooth metric volume form, and the canonical exterior metric pairing.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff BigOperators Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem metricHodgeStarAt_eq_pairing_partialLeft {k l : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (k+l))
    (x : M) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → TangentSpace I x) :
    metricHodgeStarAt rfl g o x α v = (-1 : ℝ)^(k*l) * metricExteriorInnerAt g x α
      (ContinuousAlternatingMap.partialLeftFin k l (metricVolumeFormAt g o x) v) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hn : Module.finrank ℝ (TangentSpace I x) = k+l := o.dimension_eq
  let b' := b.reindex (finCongr hn)
  have hb' (i j : Fin (k+l)) : g.inner x (b' i) (b' j) = if i=j then 1 else 0 := by
    simpa [b'] using hb ((finCongr hn).symm i) ((finCongr hn).symm j)
  rw [metricHodgeStarAt_contraction rfl g o x b' hb']
  change (k.factorial : ℝ)⁻¹ *
    (∑ j : Fin k → Fin (k+l), α (fun i => b' (j i)) *
      metricVolumeFormAt g o x (Fin.append (fun i => b' (j i)) v)) = _
  simp_rw [ContinuousAlternatingMap.apply_append_comm (metricVolumeFormAt g o x),
    ← ContinuousAlternatingMap.partialLeftFin_apply]
  simp_rw [mul_left_comm _ ((-1 : ℝ)^(k*l)), ← Finset.mul_sum]
  rw [← factorial_mul_metricExteriorInnerAt g x b' hb']
  have hfact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- The existing pointwise metric Hodge star sends an actual smooth form to
an actual smooth form. No global frame, connectedness, or positive dimension is assumed. -/
theorem contMDiff_metricHodgeStarAt {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ) x
        (metricHodgeStarAt hkl g o x (α x))) := by
  subst n
  let S : ∀ x : M, Bundle.continuousMultilinearMap ℝ l E (TangentSpace I) x :=
    fun x => (metricHodgeStarAt rfl g o x (α x)).toContinuousMultilinearMap
  have hS : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ)) ∞
      (fun x => (⟨x, S x⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ l E (TangentSpace I)))) := by
    let b := Module.finBasis ℝ E
    apply (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b S).mpr
    intro σ x₀
    let t := trivializationAt E (TangentSpace I) x₀
    let v : Fin l → ∀ x : M, TangentSpace I x := fun i => t.localFrame b (σ i)
    have hv (i : Fin l) : ContMDiffOn I I.tangent ∞
        (fun x => TotalSpace.mk' E x (v i x)) t.baseSet :=
      t.contMDiffOn_localFrame_baseSet ∞ b (σ i)
    have hp := contMDiffOn_alternating_partialLeftFin k l
      (fun x => metricVolumeFormAt g o x) v
      (contMDiff_metricVolumeFormAt g o).contMDiffOn hv
    have hpair := contMDiffOn_metricExteriorInnerAt g (fun x => α x)
      (fun x => ContinuousAlternatingMap.partialLeftFin k l (metricVolumeFormAt g o x)
        (fun i => v i x)) α.contMDiff.contMDiffOn hp
    have hx : x₀ ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    apply ((contMDiffOn_const.mul hpair).contMDiffAt (t.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds hx] with x hxU
    simp only [continuousMultilinearMap_basis_repr]
    change S x (fun i => t.symmL ℝ x (b (σ i))) = _
    change metricHodgeStarAt rfl g o x (α x)
      (fun i => t.symmL ℝ x (b (σ i))) = _
    rw [metricHodgeStarAt_eq_pairing_partialLeft]
    congr 2
    apply congrArg (ContinuousAlternatingMap.partialLeftFin k l (metricVolumeFormAt g o x))
    funext i
    dsimp [v]
    rw [t.localFrame_apply_of_mem_baseSet b hxU]
    change t.symmL ℝ x (b (σ i)) = (t.linearEquivAt ℝ x hxU).symm (b (σ i))
    rw [t.symmL_apply hxU, t.linearEquivAt_symm_apply x hxU]
  have h := hS.multilinear_bundle_alternatization
  convert h using 1
  funext x
  apply TotalSpace.mk_inj.mpr
  exact (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap
    (metricHodgeStarAt rfl g o x (α x))).symm

/-- The smooth metric Hodge star, with both degree endpoints explicit. -/
def metricHodgeStar {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l where
  toFun α := ⟨fun x => metricHodgeStarAt hkl g o x (α x), contMDiff_metricHodgeStarAt hkl g o α⟩
  map_add' α β := by
    apply DFunLike.ext
    intro x
    exact metricHodgeStarAt_add hkl g o x (α x) (β x)
  map_smul' c α := by
    apply DFunLike.ext
    intro x
    exact metricHodgeStarAt_smul hkl g o x c (α x)

/-- The smooth operator realizes the pre-existing geometric pointwise star. -/
theorem metricHodgeStar_apply {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) (x : M) :
    metricHodgeStar hkl g o α x = metricHodgeStarAt hkl g o x (α x) := rfl

/-- The smooth Hodge star squares to the degree sign, including dimension zero. -/
theorem metricHodgeStar_sq {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    metricHodgeStar hlk g o (metricHodgeStar hkl g o α) = (-1 : ℝ)^(k*l) • α := by
  apply DFunLike.ext
  intro x
  exact metricHodgeStarAt_sq hkl hlk g o x (α x)

/-- The smooth Hodge star preserves the established pointwise exterior metric. -/
theorem metricExteriorInnerAt_metricHodgeStar {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (α β : DifferentialForm I M k) :
    metricExteriorInnerAt g x (metricHodgeStar hkl g o α x) (metricHodgeStar hkl g o β x) =
      metricExteriorInnerAt g x (α x) (β x) :=
  metricHodgeStarAt_inner hkl g o x (α x) (β x)
end IndexTheory
