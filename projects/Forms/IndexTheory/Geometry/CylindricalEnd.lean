import IndexTheory.Geometry.CollarProductStar
import IndexTheory.Integration.VolumeFormNaturality

/-!
# Manifolds with a cylindrical end (APS elongation setting, layer E0a)

* `pullback_metricHodgeStarTwoForm_apply`: the four-dimensional Hodge star on two-forms commutes
  with pullback at every point where the differential is an orientation-preserving isometry
  (no assumption on the model spaces).
* `CylindricalEnd`: a Riemannian oriented four-manifold `(U, ĝ, o)` with a smooth open embedding
  `e : Y × ℝ → U` of the product with a closed oriented Riemannian three-manifold `(Y, h)`, which is
  an orientation-preserving isometry from `h + du²` (time-first orientation) on `u ≥ 0`, and whose
  end `e(Y × (0, ∞))` has compact complement and closed far parts `e(Y × [T, ∞))`.
* `CylindricalEnd.star_pullback`: on the end, pullback by `e` commutes with the star.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Set
open scoped Manifold ContDiff Topology

namespace IndexTheory

section StarNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **Pointwise naturality of the four-dimensional star on two-forms.** If at `x` the
differential of `φ` is an isometry `L` carrying `oM` to `oN`, then
`(φ^* ⋆β)(x) = (⋆ φ^*β)(x)`. -/
theorem pullback_metricHodgeStarTwoForm_apply (gM : SmoothRiemannianMetric I M)
    (gN : SmoothRiemannianMetric J N) (oM : ManifoldOrientation I M 4)
    (oN : ManifoldOrientation J N 4) (φ : M → N) (hφ : ContMDiff I J ∞ φ) (x : M)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace J (φ x)) (hL : ∀ v, L v = mfderiv I J φ x v)
    (hiso : ∀ v w, gN.inner (φ x) (L v) (L w) = gM.inner x v w)
    (hor : Orientation.map (Fin 4) L.toLinearEquiv (oM.orientation x) = oN.orientation (φ x))
    (β : DifferentialForm J N 2) :
    pullback φ hφ (metricHodgeStarTwoForm gN oN β) x =
      metricHodgeStarTwoForm gM oM (pullback φ hφ β) x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [oM.dimension_eq]; norm_num)
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gM oM x (by norm_num)
  let c := b.map L.toLinearEquiv
  have hc : ∀ i j, gN.inner (φ x) (c i) (c j) = if i = j then 1 else 0 := fun i j =>
    (hiso (b i) (b j)).trans (hb i j)
  have hvol := metricVolumeFormAt_map gM gN oM oN x (φ x) L hiso hor
  have hmf : (mfderiv I J φ x : TangentSpace I x → TangentSpace J (φ x)) = L := by
    funext v
    exact (hL v).symm
  ext v
  rw [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    metricHodgeStarTwoForm_apply_orthonormal gN oN β (φ x) c hc,
    metricHodgeStarTwoForm_apply_orthonormal gM oM _ x b hb v]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : metricVolumeFormAt gN oN (φ x) ![(mfderiv I J φ x) (v 0), (mfderiv I J φ x) (v 1),
      c i, c j] = metricVolumeFormAt gM oM x ![v 0, v 1, b i, b j] := by
    rw [← hvol, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    fin_cases k <;> simp [c, hL]
  have h2 : (⇑(mfderiv I J φ x) ∘ ![b i, b j]) = ![c i, c j] := by
    funext k
    fin_cases k <;> simp [c, hL]
  simp only [Function.comp_apply] at h1 ⊢
  rw [h1, h2]

end StarNaturality

section CylindricalEnd

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

variable (U Y) in
/-- **A cylindrical end.** `e : Y × ℝ → U` is a smooth open embedding which, on `u ≥ 0`, is an
isometry from `h + du²` to `ĝ` carrying the time-first orientation to `o`; the end
`e(Y × (0, ∞))` has compact complement, and every far part `e(Y × [T, ∞))` is closed. -/
structure CylindricalEnd (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) where
  toFun : Y × ℝ → U
  contMDiff : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ toFun
  isOpenEmbedding : Topology.IsOpenEmbedding toFun
  deriv : ∀ p : Y × ℝ, TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p ≃L[ℝ]
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (toFun p)
  deriv_apply : ∀ p v, deriv p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    toFun p v
  isometry : ∀ p : Y × ℝ, 0 ≤ p.2 → ∀ v w,
    g.inner (toFun p) (deriv p v) (deriv p w) = (Collar.productMetric h).inner p v w
  orientation : ∀ p : Y × ℝ, 0 ≤ p.2 →
    Orientation.map (Fin 4) (deriv p).toLinearEquiv
      ((timeFirstOrientation h oY).orientation p) = o.orientation (toFun p)
  isCompact_compl : IsCompact (toFun '' {p | 0 < p.2})ᶜ
  isClosed_image_Ici : ∀ T : ℝ, IsClosed (toFun '' {p | T ≤ p.2})

namespace CylindricalEnd

variable {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- Pulling a two-form back to the end commutes with the star on `u ≥ 0`. -/
theorem star_pullback (C : CylindricalEnd U Y g o h oY) (β : DifferentialForm
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2) (p : Y × ℝ) (hp : 0 ≤ p.2) :
    pullback C.toFun C.contMDiff (metricHodgeStarTwoForm g o β) p =
      metricHodgeStarTwoForm (Collar.productMetric h) (timeFirstOrientation h oY)
        (pullback C.toFun C.contMDiff β) p :=
  pullback_metricHodgeStarTwoForm_apply _ g _ o C.toFun C.contMDiff p (C.deriv p)
    (C.deriv_apply p) (C.isometry p hp) (C.orientation p hp) β

/-- Self-dual forms pull back to forms that are self-dual on `u ≥ 0` (and likewise for any
eigenvalue of the star). -/
theorem star_pullback_eq_smul (C : CylindricalEnd U Y g o h oY) (β : DifferentialForm
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2) (c : ℝ) (hβ : metricHodgeStarTwoForm g o β = c • β)
    (p : Y × ℝ) (hp : 0 ≤ p.2) :
    metricHodgeStarTwoForm (Collar.productMetric h) (timeFirstOrientation h oY)
        (pullback C.toFun C.contMDiff β) p = c • pullback C.toFun C.contMDiff β p := by
  rw [← C.star_pullback β p hp, hβ, pullback_smul]
  rfl

end CylindricalEnd

end CylindricalEnd

end IndexTheory
