import IndexTheory.Geometry.SignatureCurvatureDensity4
import IndexTheory.Geometry.WeylNormSplitting4
import IndexTheory.Geometry.MetricCurvatureCoordinates4
import IndexTheory.Algebra.CurvatureBounds4
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Integration.FiniteExteriorEulerIntegralLimit

/-! # Signature density: pointwise Weyl bound, integrability, and ALE exhaustion -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators Matrix

namespace IndexTheory

namespace CurvatureCoordinates4

/-- **Orthogonal Weyl decomposition (dimension four).** With full four-index norms,
`|W|² = |Rm|² - 2 |Ric|² + s²/3`. -/
theorem four_mul_sum_weylMatrix_sq (c : Coefficients) :
    4 * ∑ p : Fin 6, ∑ q : Fin 6, weylMatrix c p q ^ 2 =
      fullTensorNormSq c - 2 * CurvatureCoordinates4.ricciNormSq c + scalar c ^ 2 / 3 := by
  simp only [weylMatrix, matrix, twoFormActionMatrix, ricciMatrix_eq, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp [fullTensorNormSq, CurvatureCoordinates4.ricciNormSq, scalar]
  ring

/-- The full Weyl norm is bounded by the full curvature norm. -/
theorem four_mul_sum_weylMatrix_sq_le (c : Coefficients) :
    4 * ∑ p : Fin 6, ∑ q : Fin 6, weylMatrix c p q ^ 2 ≤ fullTensorNormSq c := by
  rw [four_mul_sum_weylMatrix_sq]
  nlinarith [scalar_sq_le_four_ricciNormSq c, sq_nonneg (scalar c)]

end CurvatureCoordinates4

open CurvatureCoordinates4 MetricCurvature4

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _

omit [T2Space M] in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
private theorem exists_metricOrthonormalBasis4
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x),
      ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) = 4 :=
    finrank_euclideanSpace_fin
  let ori : Orientation ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) (Fin 4) :=
    (Module.finBasisOfFinrankEq ℝ _ hdim).orientation
  let b := ori.finOrthonormalBasis (by decide) hdim
  refine ⟨b.toBasis, fun i j => ?_⟩
  change inner ℝ (b i) (b j) = _
  exact b.inner_eq_ite i j

/-- The actual Weyl norm is bounded by the full curvature energy density. -/
theorem metricWeylNormSq4_le_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    metricWeylNormSq4 g x ≤ riemannNormSq g x := by
  obtain ⟨b, hON⟩ := exists_metricOrthonormalBasis4 g x
  rw [metricWeylNormSq4_eq_matrix_sum g x b hON, riemannNormSq_eq_coordinates g x b hON]
  exact four_mul_sum_weylMatrix_sq_le _

/-- **Pointwise signature-density bound.** `|L₁| ≤ |W|²/(48π²)`, with the full
four-index Weyl norm. -/
theorem abs_metricSignatureDensity4_le_metricWeylNormSq4
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    |metricSignatureDensity4 g o x| ≤ metricWeylNormSq4 g x / (48 * Real.pi ^ 2) := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  rw [metricSignatureDensity4_eq_weyl_norm g o x b hON hpos,
    metricWeylNormSq4_eq_hodge_blocks g x b hON, frobenius_norm_sq_eq_sum,
    frobenius_norm_sq_eq_sum]
  set P := ∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock (coefficients g x b) i j ^ 2
  set N := ∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock (coefficients g x b) i j ^ 2
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 < 12 * Real.pi ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (12 * Real.pi ^ 2))]
  have habs : |P - N| ≤ P + N := abs_le.mpr ⟨by linarith, by linarith⟩
  calc 1 / (12 * Real.pi ^ 2) * |P - N| ≤ 1 / (12 * Real.pi ^ 2) * (P + N) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 4 * (P + N) / (48 * Real.pi ^ 2) := by field_simp; ring

/-- **Pointwise signature-density bound by curvature energy.** -/
theorem abs_metricSignatureDensity4_le_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    |metricSignatureDensity4 g o x| ≤ (1 / (48 * Real.pi ^ 2)) * riemannNormSq g x := by
  have h1 := abs_metricSignatureDensity4_le_metricWeylNormSq4 g o x
  have h2 := metricWeylNormSq4_le_riemannNormSq g x
  have hc : 0 < 48 * Real.pi ^ 2 := by positivity
  calc |metricSignatureDensity4 g o x| ≤ metricWeylNormSq4 g x / (48 * Real.pi ^ 2) := h1
    _ ≤ riemannNormSq g x / (48 * Real.pi ^ 2) := div_le_div_of_nonneg_right h2 hc.le
    _ = (1 / (48 * Real.pi ^ 2)) * riemannNormSq g x := by ring

/-- Finite full curvature energy implies absolute signature-density integrability, for any
measure. -/
theorem integrable_metricSignatureDensity4_of_riemannNormSq [MeasurableSpace M] [BorelSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) {μ : Measure M}
    (hRm : Integrable (riemannNormSq g) μ) :
    Integrable (metricSignatureDensity4 g o) μ := by
  apply (hRm.const_mul (1 / (48 * Real.pi ^ 2))).mono'
    (metricSignatureDensity4_contMDiff g o).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_metricSignatureDensity4_le_riemannNormSq g o x

section ALE

local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {J : Type} [Finite J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {N : Type} [TopologicalSpace N] [ChartedSpace E4 N]
  [IsManifold (𝓡 4) ∞ N] [T2Space N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j))) (isOpen_Ioi.preimage continuous_norm))

/-- **Signature density on finitely many actual ALE ends.** Under the end hypotheses of
`chernGaussBonnet_ale_finite_ends` (independent positive C² decay of the lifted end metrics), the
signature density `metricSignatureDensity4 g o` (the `L₁ = p₁/3` density, normalized by
`(‖W⁺‖² - ‖W⁻‖²)/(12π²)`) is absolutely integrable, and its integrals over the common-core collar
truncations converge to the integral over the whole manifold. The empty end set is included. -/
theorem integrable_metricSignatureDensity4_and_tendsto_of_finite_orthogonal_exterior_decay
    {K : Set N} (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (g : SmoothRiemannianMetric (𝓡 4) N)
    (o : ManifoldOrientation (𝓡 4) N 4)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) N ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : N))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace N := sigmaCompactSpace_of_exterior_collar hK e
    Integrable (metricSignatureDensity4 g o)
      (riemannianVolumeMeasure (I := 𝓡 4) (M := N) g) ∧
    Tendsto (fun T : ℝ => ∫ x in exteriorCollarTruncation e T, metricSignatureDensity4 g o x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := N) g) atTop
      (𝓝 (∫ x : N, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := N) g)) := by
  let : SigmaCompactSpace N := sigmaCompactSpace_of_exterior_collar hK e
  have hRm := integrable_riemannNormSq_of_finite_orthogonal_exterior_decay
    ρ hdet hfree R₀ hR₀ hK e g p hsource hp hC hτ hdecay
  have hSig := integrable_metricSignatureDensity4_of_riemannNormSq g o hRm
  exact ⟨hSig, tendsto_integral_exteriorCollarTruncation hK e _ hSig⟩

end ALE

section QuotientOrientation

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1

variable {Γ' : Type*} [Group Γ'] [Finite Γ']

/-- **The quotient orientation is outward-normal-first.** For the actual oriented round quotient
`S³/ρΓ`, a frame `b` at `x ∈ S³` is carried by the covering projection to a positive frame of the
quotient iff `det (x, b₁, b₂, b₃) > 0` in the standard oriented coordinates of `ℝ⁴`
(`sphereOutwardDeterminant`), i.e. iff the outward unit normal `x` of the unit ball followed by
`b` is positively oriented. -/
theorem orthogonalSphereQuotient_orientation_iff_outwardDeterminant
    (ρ : Γ' →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ', ∀ x : S3, ρ a (x : E4) = x → a = 1) (x : S3)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) :
    (b.map ((orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).mfderivToContinuousLinearEquiv
        (by simp) x).toLinearEquiv).orientation =
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.orientation
        (orthogonalSphereProjection ρ hdet hfree x) ↔
      0 < sphereOutwardDeterminant 3 x b := by
  rw [← orthogonalSphereProjection_positive ρ hdet hfree x, Module.Basis.orientation_map,
    (Orientation.map (Fin 3) _).injective.eq_iff]
  exact sphereOrientation_characterization 3 (by decide) x b

end QuotientOrientation

end IndexTheory
