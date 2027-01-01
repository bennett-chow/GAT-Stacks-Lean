import IndexTheory.Geometry.OddSignatureOperator3
import IndexTheory.Integration.VolumeFormNaturality
import DifferentialGeometry.Tensor.Exterior.Pullback
import DifferentialGeometry.Topology.Manifold.SphereIsometryOrientation
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Symmetries of the odd signature operator

Reversing the orientation changes the sign of every three-dimensional Hodge star and of the
even-form odd signature operator `B`. Pullback by an orientation-preserving local isometry
intertwines `B`; an orientation-reversing one anticommutes with it and sends `λ`-eigenforms to
`(-λ)`-eigenforms. The reflection of the round three-sphere in a coordinate hyperplane is an
orientation-reversing isometry. The eta invariant of the round sphere is not computed here.
-/
/-! # Symmetries of the even-form odd signature operator: orientation reversal, naturality -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

section Opposite
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reversing the orientation negates the star on functions. -/
theorem metricHodgeStar3Zero_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 0) :
    metricHodgeStar3Zero g o.opposite α = -metricHodgeStar3Zero g o α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [DifferentialGeometry.DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply]
  rw [metricHodgeStar3Zero_apply_apply, metricHodgeStar3Zero_apply_apply,
    metricVolumeFormAt_opposite]
  simp

/-- Reversing the orientation negates the star on one-forms. -/
theorem metricHodgeStar3One_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 1) :
    metricHodgeStar3One g o.opposite α = -metricHodgeStar3One g o α := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  ext v
  rw [DifferentialGeometry.DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply]
  rw [metricHodgeStar3One_apply_orthonormal g o.opposite α x b hb v,
    metricHodgeStar3One_apply_orthonormal g o α x b hb v, metricVolumeFormAt_opposite]
  simp [Finset.sum_neg_distrib]

/-- Reversing the orientation negates the star on two-forms. -/
theorem metricHodgeStar3Two_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 2) :
    metricHodgeStar3Two g o.opposite α = -metricHodgeStar3Two g o α := by
  apply (metricHodgeStar3One g o.opposite).injective
  rw [metricHodgeStar3One_two, map_neg, metricHodgeStar3One_opposite, neg_neg,
    metricHodgeStar3One_two]

/-- Reversing the orientation negates the star on three-forms. -/
theorem metricHodgeStar3Three_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α : DifferentialForm I M 3) :
    metricHodgeStar3Three g o.opposite α = -metricHodgeStar3Three g o α := by
  apply (metricHodgeStar3Zero g o.opposite).injective
  rw [metricHodgeStar3Zero_three, map_neg, metricHodgeStar3Zero_opposite, neg_neg,
    metricHodgeStar3Zero_three]

variable [BoundarylessManifold I M]

/-- **Orientation reversal.** `B_{g,-o} = -B_{g,o}` on `Ω⁰ × Ω²`. -/
theorem evenSignatureOperator3_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    evenSignatureOperator3 g o.opposite = -evenSignatureOperator3 g o := by
  apply LinearMap.ext
  rintro ⟨f, w⟩
  rw [LinearMap.neg_apply, evenSignatureOperator3_apply, evenSignatureOperator3_apply,
    metricHodgeStar3Three_opposite, metricHodgeStar3One_opposite, metricHodgeStar3Two_opposite]
  have hd : exteriorDerivative (-metricHodgeStar3Two g o w) =
      -exteriorDerivative (metricHodgeStar3Two g o w) :=
    map_neg (exteriorDerivativeLinearMap (IM := I) (M := M) 1) _
  rw [hd, Prod.neg_mk, neg_add]

end Opposite


section Naturality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]
  (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
  (oM : ManifoldOrientation I M 3) (oN : ManifoldOrientation I N 3)
  {φ : M → N} (hφ : ContMDiff I I ∞ φ) (hloc : IsLocalDiffeomorph I I ∞ φ)
  (hiso : ∀ x v w, gN.inner (φ x) (mfderiv I I φ x v) (mfderiv I I φ x w) = gM.inner x v w)

include hiso in
private theorem nat_volume
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (φ x)) (x : M) (v : Fin 3 → TangentSpace I x) :
    metricVolumeFormAt gN oN (φ x) (⇑(mfderiv I I φ x) ∘ v) =
      metricVolumeFormAt gM oM x v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [oM.dimension_eq]; norm_num)
  have h := metricVolumeFormAt_map gM gN oM oN x (φ x)
    ((hloc x).mfderivToContinuousLinearEquiv (by simp)) (fun v w => hiso x v w) (hor x)
  exact congrArg (fun A => A v) h

include hiso in
/-- **Naturality of the star on functions** under an orientation-preserving local isometry. -/
theorem pullback_metricHodgeStar3Zero
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (φ x)) (α : DifferentialForm I N 0) :
    pullback φ hφ (metricHodgeStar3Zero gN oN α) =
      metricHodgeStar3Zero gM oM (pullback φ hφ α) := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    metricHodgeStar3Zero_apply_apply, metricHodgeStar3Zero_apply_apply, pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    nat_volume gM gN oM oN hloc hiso hor x v]
  congr 2
  funext i
  exact i.elim0

include hiso in
/-- **Naturality of the star on one-forms** under an orientation-preserving local isometry. -/
theorem pullback_metricHodgeStar3One
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (φ x)) (α : DifferentialForm I N 1) :
    pullback φ hφ (metricHodgeStar3One gN oN α) =
      metricHodgeStar3One gM oM (pullback φ hφ α) := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gM oM x (by decide)
  let L := ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let c := b.map L
  have hc : ∀ i j, gN.inner (φ x) (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    exact (hiso x (b i) (b j)).trans (hb i j)
  ext v
  rw [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    metricHodgeStar3One_apply_orthonormal gN oN α (φ x) c hc,
    metricHodgeStar3One_apply_orthonormal gM oM _ x b hb v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← nat_volume gM gN oM oN hloc hiso hor x (Fin.cons (b i) v)]
  congr 2
  · funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl
  · funext j
    fin_cases j
    rfl

include hiso in
/-- **Naturality of the star on two-forms.** -/
theorem pullback_metricHodgeStar3Two
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (φ x)) (β : DifferentialForm I N 2) :
    pullback φ hφ (metricHodgeStar3Two gN oN β) =
      metricHodgeStar3Two gM oM (pullback φ hφ β) := by
  apply (metricHodgeStar3One gM oM).injective
  rw [← pullback_metricHodgeStar3One gM gN oM oN hφ hloc hiso hor, metricHodgeStar3One_two,
    metricHodgeStar3One_two]

include hiso in
/-- **Naturality of the star on three-forms.** -/
theorem pullback_metricHodgeStar3Three
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (φ x)) (β : DifferentialForm I N 3) :
    pullback φ hφ (metricHodgeStar3Three gN oN β) =
      metricHodgeStar3Three gM oM (pullback φ hφ β) := by
  apply (metricHodgeStar3Zero gM oM).injective
  rw [← pullback_metricHodgeStar3Zero gM gN oM oN hφ hloc hiso hor, metricHodgeStar3Zero_three,
    metricHodgeStar3Zero_three]

variable [BoundarylessManifold I M] [BoundarylessManifold I N]

include hiso in
/-- **Naturality of the odd signature operator** under an orientation-preserving local
isometry: `B_{g_M,o_M} ∘ φ^* = φ^* ∘ B_{g_N,o_N}` on `Ω⁰ × Ω²`. -/
theorem evenSignatureOperator3_pullback
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (φ x)) (u : DifferentialForm I N 0 × DifferentialForm I N 2) :
    evenSignatureOperator3 gM oM (pullback φ hφ u.1, pullback φ hφ u.2) =
      (pullback φ hφ (evenSignatureOperator3 gN oN u).1,
        pullback φ hφ (evenSignatureOperator3 gN oN u).2) := by
  obtain ⟨f, w⟩ := u
  rw [evenSignatureOperator3_apply, evenSignatureOperator3_apply]
  have hneg : pullback φ hφ (-metricHodgeStar3Three gN oN (exteriorDerivative w)) =
      -pullback φ hφ (metricHodgeStar3Three gN oN (exteriorDerivative w)) :=
    map_neg (pullbackLinearMap φ hφ 0) _
  change (_, _) = (pullback φ hφ (-metricHodgeStar3Three gN oN (exteriorDerivative w)),
    pullback φ hφ (metricHodgeStar3One gN oN (exteriorDerivative f) +
      exteriorDerivative (metricHodgeStar3Two gN oN w)))
  rw [hneg, pullback_add, pullback_metricHodgeStar3Three gM gN oM oN hφ hloc hiso hor,
    pullback_metricHodgeStar3One gM gN oM oN hφ hloc hiso hor, exteriorDerivative_pullback,
    exteriorDerivative_pullback, exteriorDerivative_pullback,
    pullback_metricHodgeStar3Two gM gN oM oN hφ hloc hiso hor]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [BoundarylessManifold I N] in
private theorem pullback_neg' {k : ℕ} (α : DifferentialForm I N k) :
    pullback φ hφ (-α) = -pullback φ hφ α :=
  map_neg (pullbackLinearMap φ hφ k) α

include hiso in
/-- **Orientation-reversing isometries anticommute with `B`:** `B ∘ φ^* = -φ^* ∘ B`. -/
theorem evenSignatureOperator3_pullback_of_reverses
    (hrev : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        -oN.orientation (φ x)) (u : DifferentialForm I N 0 × DifferentialForm I N 2) :
    evenSignatureOperator3 gM oM (pullback φ hφ u.1, pullback φ hφ u.2) =
      -(pullback φ hφ (evenSignatureOperator3 gN oN u).1,
        pullback φ hφ (evenSignatureOperator3 gN oN u).2) := by
  rw [evenSignatureOperator3_pullback gM gN oM oN.opposite hφ hloc hiso hrev,
    evenSignatureOperator3_opposite, LinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg,
    pullback_neg' hφ, pullback_neg' hφ, Prod.neg_mk]

include hiso in
/-- **Spectral symmetry.** An orientation-reversing local isometry pulls a smooth
`λ`-eigenform of `B_{g_N,o_N}` back to a `(-λ)`-eigenform of `B_{g_M,o_M}`. -/
theorem evenSignatureOperator3_pullback_eigen_of_reverses
    (hrev : ∀ x, Orientation.map (Fin 3)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        -oN.orientation (φ x)) (u : DifferentialForm I N 0 × DifferentialForm I N 2) (μ : ℝ)
    (hu : evenSignatureOperator3 gN oN u = μ • u) :
    evenSignatureOperator3 gM oM (pullback φ hφ u.1, pullback φ hφ u.2) =
      (-μ) • (pullback φ hφ u.1, pullback φ hφ u.2) := by
  rw [evenSignatureOperator3_pullback_of_reverses gM gN oM oN hφ hloc hiso hrev, hu]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, pullback_smul, neg_smul]

end Naturality


section RoundSphere

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1
private instance symFact : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The reflection of `ℝ⁴` through the line spanned by the first basis vector
(`x ↦ (x₀, -x₁, -x₂, -x₃)`); its determinant is `-1`. -/
def lineReflection4 : E4 ≃ₗᵢ[ℝ] E4 :=
  (ℝ ∙ (EuclideanSpace.single 0 1 : E4)).reflection

theorem det_lineReflection4 :
    LinearMap.det (lineReflection4.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ (EuclideanSpace.single 0 1 : E4))
  have hv : (EuclideanSpace.single 0 1 : E4) ≠ 0 := by
    intro h0
    have := congrArg (fun y : E4 => y 0) h0
    simp at this
  rw [Submodule.finrank_orthogonal_span_singleton (n := 3) hv] at h
  rw [show (lineReflection4.toLinearEquiv : E4 →ₗ[ℝ] E4) =
      (ℝ ∙ (EuclideanSpace.single 0 1 : E4)).reflection.toLinearMap from rfl, h]
  norm_num

/-- The induced reflection of the round three-sphere. -/
def sphereReflection : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
  DifferentialGeometry.Geometry.sphereDiffeo (n := 3) lineReflection4

/-- The sphere reflection is an isometry of the round metric. -/
theorem sphereReflection_isometry (x : S3) (v w : TangentSpace (𝓡 3) x) :
    (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3)).inner (sphereReflection x)
        (mfderiv (𝓡 3) (𝓡 3) sphereReflection x v) (mfderiv (𝓡 3) (𝓡 3) sphereReflection x w) =
      (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3)).inner x v w := by
  rw [← Diffeomorph.pullbackMetric_inner]
  unfold sphereReflection
  rw [DifferentialGeometry.Geometry.pullbackMetric_round_eq (n := 3) lineReflection4]

/-- **The sphere reflection reverses the outward orientation of the round three-sphere.** -/
theorem sphereReflection_reverses (x : S3) :
    Orientation.map (Fin 3)
      ((sphereReflection.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv ((sphereOrientation 3 (by decide)).orientation x) =
      -(sphereOrientation 3 (by decide)).orientation (sphereReflection x) := by
  set o := sphereOrientation 3 (by decide)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace (𝓡 3) x) := by
    change 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp
  set b := (o.orientation x).someBasis hcard
  have hb : b.orientation = o.orientation x := Orientation.someBasis_orientation _ _
  have hpos : 0 < sphereOutwardDeterminant 3 x b :=
    (sphereOrientation_characterization 3 (by decide) x b).mp hb
  let Ld := ((DifferentialGeometry.Geometry.sphereDiffeo (n := 3) lineReflection4).mfderivToContinuousLinearEquiv
    (by simp) x).toLinearEquiv
  have hdet := sphereOutwardDeterminant_sphereDiffeo lineReflection4 x b
  rw [det_lineReflection4] at hdet
  have hne : (b.map Ld).orientation ≠ o.orientation (sphereReflection x) := by
    intro h
    have := (sphereOrientation_characterization 3 (by decide) _ (b.map Ld)).mp h
    change 0 < sphereOutwardDeterminant 3
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) lineReflection4 x) (b.map Ld) at this
    rw [hdet] at this
    linarith
  have hL : ((sphereReflection.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv = Ld := LinearEquiv.ext fun _ => rfl
  rw [← hb, ← Module.Basis.orientation_map, hL]
  rcases (b.map Ld).orientation_eq_or_eq_neg (o.orientation (sphereReflection x)) with h | h
  · exact absurd h.symm hne
  · rw [h]
    exact (neg_neg (b.map Ld).orientation).symm

/-- **Spectral symmetry of the round three-sphere.** The reflection pulls a smooth
`λ`-eigenform of `B` (round metric, outward orientation) back to a `(-λ)`-eigenform. -/
theorem evenSignatureOperator3_roundSphere_reflection_eigen
    (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) (μ : ℝ)
    (hu : evenSignatureOperator3 (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
      (sphereOrientation 3 (by decide)) u = μ • u) :
    evenSignatureOperator3 (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
        (sphereOrientation 3 (by decide))
        (pullback sphereReflection sphereReflection.contMDiff u.1,
          pullback sphereReflection sphereReflection.contMDiff u.2) =
      (-μ) • (pullback sphereReflection sphereReflection.contMDiff u.1,
        pullback sphereReflection sphereReflection.contMDiff u.2) :=
  evenSignatureOperator3_pullback_eigen_of_reverses _ _ _ _ sphereReflection.contMDiff
    sphereReflection.isLocalDiffeomorph sphereReflection_isometry sphereReflection_reverses u μ hu

end RoundSphere

end IndexTheory
