import IndexTheory.Geometry.CollarCylinderH4
import IndexTheory.Geometry.CollarModeColumnData
import IndexTheory.Geometry.CollarPullDirac
import IndexTheory.Geometry.CollarHalfStokes
import IndexTheory.Geometry.CollarHalfBoundary
import IndexTheory.Geometry.CollarNormSplit
import IndexTheory.Hodge.CollarModeSeries
import IndexTheory.Geometry.CylinderEndTwoForms

/-!
# Pairings of positive collar forms through slices

On the product, the pairing of two forms in the positive signature complex is twice the sum of the
pairings of their slices; smooth pairs on the boundary equal their pointwise eigen-expansions; and
the extraction covectors and pullback isometry give the paired expansions.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section PlusPairingSplit

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
private theorem pp_polar {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {k : ℕ} (g : SmoothRiemannianMetric I' N) (x : N)
    (u v : TangentSpace I' x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x u v = (metricExteriorInnerAt g x (u + v) (u + v) -
      metricExteriorInnerAt g x u u - metricExteriorInnerAt g x v v) / 2 := by
  have h1 := metricExteriorInnerAt_add_left g x u v (u + v)
  have h2 := metricExteriorInnerAt_add_left g x u v u
  have h3 := metricExteriorInnerAt_add_left g x u v v
  have s1 := metricExteriorInnerAt_symm g x u (u + v)
  have s2 := metricExteriorInnerAt_symm g x v (u + v)
  have s3 := metricExteriorInnerAt_symm g x v u
  linarith

include oY in
/-- **The product pairing splits** into tangential and normal pairings. -/
theorem metricExteriorInnerAt_eq_slice_add_normal {n : ℕ}
    (w w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (n + 1)) (y : Y) (t : ℝ) :
    metricExteriorInnerAt (productMetric h) (y, t) (w (y, t)) (w' (y, t)) =
      metricExteriorInnerAt h y (slice t w y) (slice t w' y) +
        metricExteriorInnerAt h y (slice t (normal w) y) (slice t (normal w') y) := by
  have a := normSq_eq_slice_add_normal h oY w y t
  have b := normSq_eq_slice_add_normal h oY w' y t
  have c := normSq_eq_slice_add_normal h oY (w + w') y t
  rw [DifferentialForm.add_apply, slice_add, normal_add, slice_add, DifferentialForm.add_apply,
    DifferentialForm.add_apply] at c
  rw [pp_polar (productMetric h) (y, t) (w (y, t)), pp_polar h y (slice t w y),
    pp_polar h y (slice t (normal w) y), c, a, b]
  ring

include oY in
/-- **The product pairing of functions** is the pairing of their slices. -/
theorem metricExteriorInnerAt_eq_slice_zero
    (w w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) (y : Y) (t : ℝ) :
    metricExteriorInnerAt (productMetric h) (y, t) (w (y, t)) (w' (y, t)) =
      metricExteriorInnerAt h y (slice t w y) (slice t w' y) := by
  have a := normSq_eq_slice_zero h oY w y t
  have b := normSq_eq_slice_zero h oY w' y t
  have c := normSq_eq_slice_zero h oY (w + w') y t
  rw [DifferentialForm.add_apply, slice_add, DifferentialForm.add_apply] at c
  rw [pp_polar (productMetric h) (y, t) (w (y, t)), pp_polar h y (slice t w y), c, a, b]

private theorem pp_neg_neg {k : ℕ} (x : Y × ℝ)
    (u v : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    metricExteriorInnerAt (productMetric h) x ((-u) x) ((-v) x) =
      metricExteriorInnerAt (productMetric h) x (u x) (v x) := by
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply, metricExteriorInnerAt_smul_left,
    metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
  ring

omit [T2Space Y] in
private theorem pp_neg_neg3 {k : ℕ} (y : Y) (u v : DifferentialForm (𝓡 3) Y k) :
    metricExteriorInnerAt h y ((-u) y) ((-v) y) = metricExteriorInnerAt h y (u y) (v y) := by
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply, metricExteriorInnerAt_smul_left,
    metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
  ring

/-- **Pairing of two `Ω⁺` tuples on the product = twice the pairing of their slices**:
`⟪A, B⟫_{(y,t)} = 2 Σₖ₌₀³ ⟪Aₖ|_t, Bₖ|_t⟫_y`. -/
theorem tupleInnerAt_plus_eq_slices
    {A B : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hA : A ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hB : B ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (y : Y) (t : ℝ) :
    tupleInnerAt (productMetric h) (y, t) A B =
      2 * (metricExteriorInnerAt h y (slice t A.1 y) (slice t B.1 y) +
        metricExteriorInnerAt h y (slice t A.2.1 y) (slice t B.2.1 y) +
        metricExteriorInnerAt h y (slice t A.2.2.1 y) (slice t B.2.2.1 y) +
        metricExteriorInnerAt h y (slice t A.2.2.2.1 y) (slice t B.2.2.2.1 y)) := by
  obtain ⟨a, b, c, e, f⟩ := A
  obtain ⟨a', b', c', e', f'⟩ := B
  rw [mem_signatureComplex4_plus] at hA hB
  obtain ⟨-, -, hC, hD, hE⟩ := hA
  obtain ⟨-, -, hC', hD', hE'⟩ := hB
  set P := productMetric h
  set O := timeFirstOrientation h oY
  unfold tupleInnerAt
  dsimp only
  -- `f = -⋆a`, `e = -⋆b`
  rw [← hE, ← hE', pp_neg_neg, metricExteriorInnerAt_hodgeStarZeroForm4, ← hD, ← hD', pp_neg_neg,
    metricExteriorInnerAt_hodgeStarOneForm]
  -- split the product pairings
  rw [metricExteriorInnerAt_eq_slice_zero h oY, metricExteriorInnerAt_eq_slice_add_normal h oY (n := 0) b b',
    metricExteriorInnerAt_eq_slice_add_normal h oY (n := 1) c c']
  -- normal parts through the stars
  have hb : metricExteriorInnerAt h y (slice t (normal b) y) (slice t (normal b') y) =
      metricExteriorInnerAt h y (slice t (-metricHodgeStarOneForm P O b) y)
        (slice t (-metricHodgeStarOneForm P O b') y) := by
    rw [slice_neg, slice_neg, pp_neg_neg3, slice_hodgeStarOneForm_product,
      slice_hodgeStarOneForm_product, metricExteriorInnerAt_metricHodgeStar3Zero]
  have hc : metricExteriorInnerAt h y (slice t (normal c) y) (slice t (normal c') y) =
      metricExteriorInnerAt h y (slice t c y) (slice t c' y) := by
    conv_lhs => rw [← hC, ← hC']
    rw [slice_normal_hodgeStarTwoForm_product, slice_normal_hodgeStarTwoForm_product,
      metricExteriorInnerAt_metricHodgeStar3Two]
  rw [hb, hc]
  ring

end PlusPairingSplit

end Collar

namespace Collar

section PointwiseExpansion

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- Constant coefficients with rapid decay are `CoeffRapid`. -/
theorem coeffRapid_const (c : evenSigIdx h oY → ℝ)
    (hc : ∀ N : ℕ, Summable fun i => |c i| * (1 + |evenSigEigenvalue h oY i|) ^ N) :
    CoeffRapid (fun i (_ : ℝ) => c i) (evenSigEigenvalue h oY) univ := by
  intro m N L _ _
  refine ⟨fun i => |c i|, hc N, fun i u _ => ?_⟩
  rcases m with _ | m
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    exact abs_nonneg _

/-- **Pointwise eigen-expansion of a smooth even pair**:
`X(y) = Σᵢ ⟨ξᵢ, X⟩ ξᵢ(y)` (both components). -/
theorem hasSum_evenSigForm_apply (X : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (y : Y) :
    HasSum (fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h X) • (evenSigForm h oY i).1 y)
        (X.1 y) ∧
      HasSum (fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h X) • (evenSigForm h oY i).2 y)
        (X.2 y) := by
  set c : evenSigIdx h oY → ℝ := fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h X)
  have hra := coeffRapid_const h oY c (summable_evenCoef_mul_pow h oY X)
  have hrb := coeffRapid_const h oY (fun (_ : evenSigIdx h oY) => (0 : ℝ)) fun (N : ℕ) => by simp
  have ha : ∀ i : evenSigIdx h oY, ContDiff ℝ ∞ (fun (_ : ℝ) => c i) := fun _ => contDiff_const
  have hb : ∀ i : evenSigIdx h oY, ContDiff ℝ ∞ (fun (_ : ℝ) => (0 : ℝ)) := fun _ => contDiff_const
  set W := eoTuple h oY ha hra hb hrb
  have hcoef := fun j => eoTuple_evenCoef h oY ha hra hb hrb j 0
  have hX : (slice 0 W.1, slice 0 W.2.2.1) = X := by
    rw [← sub_eq_zero]
    refine eq_zero_of_evenCoef_eq_zero h oY _ fun i => ?_
    rw [map_sub, inner_sub_right, hcoef]
    exact sub_self _
  refine ⟨?_, ?_⟩
  · have e := hasSum_slice_modeSeriesForm h (fun i => (evenSigForm h oY i).1) (evenSigEigenvalue h oY)
      (jetPolyBounded_evenSig_fst h oY) (fun i _ => c i) ha hra 0 y
    rw [show X.1 = slice 0 W.1 from (congrArg Prod.fst hX).symm]
    exact e
  · have e := hasSum_slice_modeSeriesForm h (fun i => (evenSigForm h oY i).2) (evenSigEigenvalue h oY)
      (jetPolyBounded_evenSig_snd h oY) (fun i _ => c i) ha hra 0 y
    rw [show X.2 = slice 0 W.2.2.1 from (congrArg Prod.snd hX).symm]
    exact e

/-- **Pointwise eigen-expansion of a smooth odd pair** in the odd basis `S ξᵢ`:
`Z(y) = Σᵢ ⟨ξᵢ, S⁻¹Z⟩ (S ξᵢ)(y)`. -/
theorem hasSum_oddSigForm_apply (Z : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3)
    (y : Y) :
    HasSum (fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm Z)) •
        (evenOddStar h oY (evenSigForm h oY i)).1 y) (Z.1 y) ∧
      HasSum (fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm Z)) •
        (evenOddStar h oY (evenSigForm h oY i)).2 y) (Z.2 y) := by
  set c : evenSigIdx h oY → ℝ := fun i =>
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm Z))
  have hrb := coeffRapid_const h oY c (summable_evenCoef_mul_pow h oY _)
  have hra := coeffRapid_const h oY (fun (_ : evenSigIdx h oY) => (0 : ℝ)) fun (N : ℕ) => by simp
  have ha : ∀ i : evenSigIdx h oY, ContDiff ℝ ∞ (fun (_ : ℝ) => (0 : ℝ)) := fun _ => contDiff_const
  have hb : ∀ i : evenSigIdx h oY, ContDiff ℝ ∞ (fun (_ : ℝ) => c i) := fun _ => contDiff_const
  set W := eoTuple h oY ha hra hb hrb
  have hcoef := fun j => eoTuple_oddCoef h oY ha hra hb hrb j 0
  have hZ' : (evenOddStar h oY).symm (slice 0 W.2.1, slice 0 W.2.2.2) =
      (evenOddStar h oY).symm Z := by
    rw [← sub_eq_zero]
    refine eq_zero_of_evenCoef_eq_zero h oY _ fun i => ?_
    rw [map_sub, inner_sub_right, hcoef]
    exact sub_self _
  have hZ : (slice 0 W.2.1, slice 0 W.2.2.2) = Z := (evenOddStar h oY).symm.injective hZ'
  refine ⟨?_, ?_⟩
  · have e := hasSum_slice_modeSeriesForm h (fun i => (evenOddStar h oY (evenSigForm h oY i)).1)
      (evenSigEigenvalue h oY) (jetPolyBounded_oddSig_fst h oY) (fun i _ => c i) hb hrb 0 y
    rw [show Z.1 = slice 0 W.2.1 from (congrArg Prod.fst hZ).symm]
    exact e
  · have e := hasSum_slice_modeSeriesForm h (fun i => (evenOddStar h oY (evenSigForm h oY i)).2)
      (evenSigEigenvalue h oY) (jetPolyBounded_oddSig_snd h oY) (fun i _ => c i) hb hrb 0 y
    rw [show Z.2 = slice 0 W.2.2.2 from (congrArg Prod.snd hZ).symm]
    exact e

end PointwiseExpansion

end Collar

namespace Collar

section DeltaLimitValue

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

omit [CompactSpace Y] [T2Space Y] [T2Space M] [FiniteDimensional ℝ EM] in
/-- **Neck slices of a Whitney value through the cut-off pullback**: where `χ = 1`,
`ι^M(α(c p)) ∘ N_s(p) = ι^Y((χ c^*α)|_t (y))`. -/
theorem neckSpace_formVec_collarPull {k : ℕ} (α : DifferentialForm 𝓘(ℝ, EM) M k) {y : Y} {t : ℝ}
    (hp : ((y, t) : Y × ℝ) ∈ c.source) (hχ1 : χ (y, t) = 1) :
    (WM.ι k (c (y, t)) (α (c (y, t)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y, t)) =
      WY.formVec k (slice t (collarPull c χ hχ α)) y := by
  set L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hp).mfderivToContinuousLinearEquiv
    (by simp)
  refine (neck_slice_eq WY WM c c.open_source c.contMDiffOn hp rfl L (fun v => rfl)
    (α (c (y, t)))).trans ?_
  unfold Whitney.Data.formVec
  congr 1
  rw [slice_apply_eq_comp, collarPull_apply_of_mem c χ hχ α hp, hχ1, one_smul]
  rfl

omit [CompactSpace Y] [T2Space M] in
/-- **Pairing of two cut-off pullbacks** where `χ = 1`: `⟪χc^*B, χc^*φ⟫_p = ⟪B, φ⟫_{c p}`. -/
theorem tupleInnerAt_collarPullT_collarPullT (hc : IsometricNeckOn c h oY g o V)
    (B φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {p : Y × ℝ} (hpS : p ∈ c.source) (hpV : p ∈ V)
    (hχ1 : χ p = 1) :
    tupleInnerAt (productMetric h) p (collarPullT c χ hχ B) (collarPullT c χ hχ φ) =
      tupleInnerAt g (c p) B φ := by
  set L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hpS).mfderivToContinuousLinearEquiv
    (by simp)
  have key : ∀ {k : ℕ} (β β' : DifferentialForm 𝓘(ℝ, EM) M k),
      metricExteriorInnerAt (productMetric h) p (collarPull c χ hχ β p) (collarPull c χ hχ β' p) =
        metricExteriorInnerAt g (c p) (β (c p)) (β' (c p)) := fun β β' => by
    rw [collarPull_apply_of_mem c χ hχ β hpS, collarPull_apply_of_mem c χ hχ β' hpS, hχ1, one_smul,
      one_smul]
    exact metricExteriorInnerAt_comp_isometry' (n := 3) (productMetric h) g
      (timeFirstOrientation h oY) p (c p) L (hc.iso p hpV) _ _
  unfold tupleInnerAt collarPullT
  dsimp only
  rw [key, key, key, key, key]

private local instance dv_finDim (k : ℕ) (y : Y) :
    FiniteDimensional ℝ (TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)))).finiteDimensional_of_finite

omit [CompactSpace Y] [T2Space Y] in
/-- Pairing against a fixed covector at `y`, as a continuous linear map. -/
def pairCLM {k : ℕ} (y : Y) (w : TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) :
    (TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => metricExteriorInnerAt h y v w
      map_add' := fun u v => metricExteriorInnerAt_add_left h y u v w
      map_smul' := fun r v => by
        rw [RingHom.id_apply, smul_eq_mul]
        exact metricExteriorInnerAt_smul_left h y r v w }

omit [CompactSpace Y] [T2Space Y] in
theorem pairCLM_apply {k : ℕ} (y : Y) (w v : TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) :
    pairCLM (h := h) y w v = metricExteriorInnerAt h y v w := rfl

omit [CompactSpace Y] [T2Space Y] [T2Space M] [FiniteDimensional ℝ EM] in
/-- The even covector of a pair on `Extr⁺` of a Whitney value, through the cut-off pullback. -/
theorem pairCovec_extrEven_formVec4
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (B : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {y' : Y} {s₀ : ℝ}
    (hpS : ((y', s₀) : Y × ℝ) ∈ c.source) (hχ1 : χ (y', s₀) = 1) :
    WY.pairCovec h ξ y' (extrEven WY WM c (y', s₀) (formVec4 WM B (c (y', s₀)))) =
      metricExteriorInnerAt h y' (ξ.1 y') (slice s₀ (collarPull c χ hχ B.1) y') +
        metricExteriorInnerAt h y' (ξ.2 y') (slice s₀ (collarPull c χ hχ B.2.2.1) y') := by
  rw [extrEven_apply]
  show WY.formCovec h 0 ξ.1 y'
      ((WM.ι 0 (c (y', s₀)) (B.1 (c (y', s₀)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y', s₀))) +
    WY.formCovec h 2 ξ.2 y'
      ((WM.ι 2 (c (y', s₀)) (B.2.2.1 (c (y', s₀)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y', s₀))) = _
  rw [neckSpace_formVec_collarPull WY WM (hχ := hχ) _ hpS hχ1,
    neckSpace_formVec_collarPull WY WM (hχ := hχ) _ hpS hχ1,
    Whitney.Data.formCovec_apply, Whitney.Data.formCovec_apply]
  unfold Whitney.Data.formVec
  erw [WY.ρ_ι, WY.ρ_ι]

omit [CompactSpace Y] [T2Space Y] [T2Space M] [FiniteDimensional ℝ EM] in
/-- The odd covector of a pair on `Extr⁺` of a Whitney value, through the cut-off pullback. -/
theorem oddPairCovec_extrOdd_formVec4
    (ζ : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3)
    (B : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {y' : Y} {s₀ : ℝ}
    (hpS : ((y', s₀) : Y × ℝ) ∈ c.source) (hχ1 : χ (y', s₀) = 1) :
    WY.oddPairCovec h ζ y' (extrOdd WY WM c (y', s₀) (formVec4 WM B (c (y', s₀)))) =
      metricExteriorInnerAt h y' (ζ.1 y') (slice s₀ (collarPull c χ hχ B.2.1) y') +
        metricExteriorInnerAt h y' (ζ.2 y') (-slice s₀ (collarPull c χ hχ B.2.2.2.1) y') := by
  rw [extrOdd_apply]
  show WY.formCovec h 1 ζ.1 y'
      ((WM.ι 1 (c (y', s₀)) (B.2.1 (c (y', s₀)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y', s₀))) +
    WY.formCovec h 3 ζ.2 y'
      (-(WM.ι 3 (c (y', s₀)) (B.2.2.2.1 (c (y', s₀)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y', s₀))) = _
  rw [neckSpace_formVec_collarPull WY WM (hχ := hχ) _ hpS hχ1,
    neckSpace_formVec_collarPull WY WM (hχ := hχ) _ hpS hχ1,
    Whitney.Data.formCovec_apply, Whitney.Data.formCovec_apply]
  unfold Whitney.Data.formVec
  erw [WY.ρ_ι, map_neg, WY.ρ_ι]
  rfl

/-- **Even expansion paired**: `Σᵢ ⟨ξᵢ, X⟩ (⟪ξᵢ₀, w₀⟫ + ⟪ξᵢ₂, w₂⟫)_y = ⟪X₀, w₀⟫_y + ⟪X₂, w₂⟫_y`. -/
theorem hasSum_evenCoef_pairing (X : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (y : Y) (w₀ : TangentSpace (𝓡 3) y [⋀^Fin 0]→L[ℝ] ℝ)
    (w₂ : TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ) :
    HasSum (fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h X) *
        (metricExteriorInnerAt h y ((evenSigForm h oY i).1 y) w₀ +
          metricExteriorInnerAt h y ((evenSigForm h oY i).2 y) w₂))
      (metricExteriorInnerAt h y (X.1 y) w₀ + metricExteriorInnerAt h y (X.2 y) w₂) := by
  obtain ⟨h1, h2⟩ := hasSum_evenSigForm_apply h oY X y
  have e := ((pairCLM (h := h) y w₀).hasSum h1).add ((pairCLM (h := h) y w₂).hasSum h2)
  simp only [map_smul, smul_eq_mul, pairCLM_apply] at e
  convert e using 1
  funext i
  ring

/-- **Odd expansion paired**, in the odd basis `S ξᵢ`. -/
theorem hasSum_oddCoef_pairing (Z : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3)
    (y : Y) (w₁ : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (w₃ : TangentSpace (𝓡 3) y [⋀^Fin 3]→L[ℝ] ℝ) :
    HasSum (fun i => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm Z)) *
        (metricExteriorInnerAt h y ((evenOddStar h oY (evenSigForm h oY i)).1 y) w₁ +
          metricExteriorInnerAt h y ((evenOddStar h oY (evenSigForm h oY i)).2 y) w₃))
      (metricExteriorInnerAt h y (Z.1 y) w₁ + metricExteriorInnerAt h y (Z.2 y) w₃) := by
  obtain ⟨h1, h2⟩ := hasSum_oddSigForm_apply h oY Z y
  have e := ((pairCLM (h := h) y w₁).hasSum h1).add ((pairCLM (h := h) y w₃).hasSum h2)
  simp only [map_smul, smul_eq_mul, pairCLM_apply] at e
  convert e using 1
  funext i
  ring

end DeltaLimitValue

end Collar

end IndexTheory
