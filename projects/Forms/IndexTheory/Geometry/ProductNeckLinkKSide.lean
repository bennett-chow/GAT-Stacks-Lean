import IndexTheory.Hodge.CollarGluingPlus
import IndexTheory.Geometry.CompactProductCollarAssembly
import IndexTheory.EllReg.WeylLocal

/-!
# K6: B08's link from the K-side dimensions

* `aps_plus_iff_opposite`: the `Ω⁺` APS condition in the `oY` boundary basis (`λ ≥ 0` modes killed) is
  the condition in the `oY.opposite` basis (`λ' ≤ 0` killed); via `B_ev(-oY) = -B_ev(oY)` and the
  orthogonality of eigenforms with different eigenvalues.
* `exists_partialDiffeomorph_lift`: lifting a partial diffeomorphism through an injective local
  diffeomorphism.
* `exists_idElongation_of_neck` (K6a): the product-neck data of B08 give an `IdElongation E g₀` for
  every isometric elongation `(ĝ, E)`, `g₀` the original metric pulled back to `int K`.
* `IdElongation.reverseOf`; **`B08.hIn_of_kside`**: B08's named LDU input `hIn` (Weyl for both
  orientations, `indHeatAt = apsIndexEnd` for `o` and `−o`) follows from K5, i.e. from
  `dim Fix(P^±_τ) = dim kerAPSPlus / kerAPSMinus`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section APSBasisBridge

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- The basis coefficients of `B v` are `λ_i` times those of `v`. -/
theorem inner_evenSigBasis_sigOp (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h oY)
    (v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (evenSignatureOperator3 h oY v)) =
      evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h v) := by
  have hspec := evenSigEigenvalue_spec h oY
  have hsym : inner ℝ (evenFormToL2 h (evenSignatureOperator3 h oY (evenSigForm h oY i)))
      (evenFormToL2 h v) = inner ℝ (evenFormToL2 h (evenSigForm h oY i))
        (evenFormToL2 h (evenSignatureOperator3 h oY v)) := by
    rw [inner_evenFormToL2, inner_evenFormToL2]
    exact evenSignatureOperator3_symmetric h oY _ v
  rw [← hspec.1 i, ← hsym, hspec.2.1 i, map_smul]
  exact real_inner_smul_left (evenFormToL2 h (evenSigForm h oY i)) (evenFormToL2 h v) _

/-- Eigenforms of `B₁` and of `B₂ = -B₁` are orthogonal unless `λ¹ = -λ²`. -/
theorem inner_evenSigBasis_eq_zero_of_neg (h : SmoothRiemannianMetric (𝓡 3) Y)
    {o₁ o₂ : ManifoldOrientation (𝓡 3) Y 3}
    (hB : evenSignatureOperator3 h o₂ = -evenSignatureOperator3 h o₁)
    (i : evenSigIdx h o₁) (j : evenSigIdx h o₂)
    (hne : evenSigEigenvalue h o₁ i ≠ -evenSigEigenvalue h o₂ j) :
    inner ℝ (evenSigBasis h o₁ i) (evenSigBasis h o₂ j) = 0 := by
  have hspec := evenSigEigenvalue_spec h o₂
  have hBj : evenSignatureOperator3 h o₁ (evenSigForm h o₂ j) =
      (-evenSigEigenvalue h o₂ j) • evenSigForm h o₂ j := by
    have := hspec.2.1 j
    rw [hB, LinearMap.neg_apply] at this
    rw [neg_smul, ← this, neg_neg]
  have e := inner_evenSigBasis_sigOp h o₁ i (evenSigForm h o₂ j)
  have hsm : inner ℝ (evenSigBasis h o₁ i) (evenFormToL2 h
      ((-evenSigEigenvalue h o₂ j) • evenSigForm h o₂ j)) =
      (-evenSigEigenvalue h o₂ j) * inner ℝ (evenSigBasis h o₁ i)
        (evenFormToL2 h (evenSigForm h o₂ j)) :=
    (map_smul ((innerₛₗ ℝ (evenSigBasis h o₁ i)).comp (evenFormToL2 h)) _ _).trans
      (smul_eq_mul _ _)
  rw [hBj, hsm, hspec.1 j] at e
  have : (evenSigEigenvalue h o₁ i - -evenSigEigenvalue h o₂ j) *
      inner ℝ (evenSigBasis h o₁ i) (evenSigBasis h o₂ j) = 0 := by
    rw [sub_mul, ← e]
    ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hne
  · exact h1

/-- **Transfer of spectral conditions between `B` and `-B`**: if `x` is orthogonal to the
eigenvectors of `B₁` with eigenvalue in `T`, it is orthogonal to those of `B₂ = -B₁` with
eigenvalue in `-T`. -/
theorem inner_evenSigBasis_eq_zero_of_neg_set (h : SmoothRiemannianMetric (𝓡 3) Y)
    {o₁ o₂ : ManifoldOrientation (𝓡 3) Y 3}
    (hB : evenSignatureOperator3 h o₂ = -evenSignatureOperator3 h o₁) (T : Set ℝ)
    (x : evenFormL2 h) (hx : ∀ i, evenSigEigenvalue h o₁ i ∈ T → inner ℝ (evenSigBasis h o₁ i) x = 0)
    (j : evenSigIdx h o₂) (hj : -evenSigEigenvalue h o₂ j ∈ T) :
    inner ℝ (evenSigBasis h o₂ j) x = 0 := by
  rw [← (evenSigBasis h o₁).tsum_inner_mul_inner (evenSigBasis h o₂ j) x]
  have hz : ∀ i, inner ℝ (evenSigBasis h o₂ j) (evenSigBasis h o₁ i) *
      inner ℝ (evenSigBasis h o₁ i) x = 0 := by
    intro i
    by_cases hi : evenSigEigenvalue h o₁ i ∈ T
    · rw [hx i hi, mul_zero]
    · have hne : evenSigEigenvalue h o₁ i ≠ -evenSigEigenvalue h o₂ j := fun e => hi (e ▸ hj)
      rw [real_inner_comm, inner_evenSigBasis_eq_zero_of_neg h hB i j hne, zero_mul]
  simp only [hz, tsum_zero]

variable [BoundarylessManifold (𝓡 3) Y]

/-- **The `Ω⁺` APS condition in the two boundary bases**: orthogonality to the `B`-eigenvectors with
`λ ≥ 0` (orientation `oY`) is orthogonality to the `B`-eigenvectors with `λ ≤ 0` for `oY.opposite`. -/
theorem aps_plus_iff_opposite (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (x : evenFormL2 h) :
    (∀ i, 0 ≤ evenSigEigenvalue h oY i → inner ℝ (evenSigBasis h oY i) x = 0) ↔
      ∀ j, evenSigEigenvalue h oY.opposite j ≤ 0 →
        inner ℝ (evenSigBasis h oY.opposite j) x = 0 := by
  have hB : evenSignatureOperator3 h oY.opposite = -evenSignatureOperator3 h oY :=
    evenSignatureOperator3_opposite h oY
  have hB' : evenSignatureOperator3 h oY = -evenSignatureOperator3 h oY.opposite := by
    rw [hB, neg_neg]
  constructor
  · intro hx j hj
    exact inner_evenSigBasis_eq_zero_of_neg_set h hB {μ | 0 ≤ μ} x hx j
      (show 0 ≤ -evenSigEigenvalue h oY.opposite j by linarith)
  · intro hx i hi
    exact inner_evenSigBasis_eq_zero_of_neg_set h hB' {μ | μ ≤ 0} x hx i
      (show -evenSigEigenvalue h oY i ≤ 0 by linarith)

end APSBasisBridge

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section PartialLift

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]

/-- **Lifting a partial diffeomorphism through an open embedding**: if `ι : U → M` is an injective
local diffeomorphism and `c` maps an open part `s` of its source into `range ι`, there is a partial
diffeomorphism `c' : A → U` with source `s` and `ι ∘ c' = c` on `s` (`dflt` only supplies values
off `s`). -/
theorem exists_partialDiffeomorph_lift (ι : U → M) (hι : IsLocalDiffeomorph IU IM ∞ ι)
    (hinj : Function.Injective ι) (c : PartialDiffeomorph IA IM A M ∞) {s : Set A} (hs : IsOpen s)
    (hsc : s ⊆ c.source) (hsι : ∀ q ∈ s, c q ∈ Set.range ι) (dflt : A → U) :
    ∃ c' : PartialDiffeomorph IA IU A U ∞, c'.source = s ∧ ∀ q ∈ s, ι (c' q) = c q := by
  classical
  set d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage ι hι hinj with hd
  have himg : ((hι.image : TopologicalSpace.Opens M) : Set M) = Set.range ι := hι.image_coe
  have hmemO : ∀ x : U, ι x ∈ (hι.image : TopologicalSpace.Opens M) := fun x => by
    show ι x ∈ ((hι.image : TopologicalSpace.Opens M) : Set M)
    rw [himg]
    exact ⟨x, rfl⟩
  have hmemR : ∀ y : M, y ∈ Set.range ι → y ∈ (hι.image : TopologicalSpace.Opens M) := fun y hy => by
    show y ∈ ((hι.image : TopologicalSpace.Opens M) : Set M)
    rw [himg]
    exact hy
  let cod : A → (hι.image : TopologicalSpace.Opens M) := fun q =>
    if hq : c q ∈ Set.range ι then ⟨c q, hmemR _ hq⟩ else ⟨ι (dflt q), hmemO _⟩
  have hcod : ∀ q ∈ s, (cod q : M) = c q := fun q hq => by
    show ((if hq' : c q ∈ Set.range ι then (⟨c q, hmemR _ hq'⟩ : (hι.image : TopologicalSpace.Opens M))
      else ⟨ι (dflt q), hmemO _⟩ : (hι.image : TopologicalSpace.Opens M)) : M) = c q
    rw [dite_eq_left (hsι q hq)]
  let f : A → U := fun q => d.symm (cod q)
  have hιf : ∀ q ∈ s, ι (f q) = c q := fun q hq =>
    (DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage_symm_apply ι hι hinj (cod q)).trans
      (hcod q hq)
  have hcs : ∀ q ∈ s, c q ∈ c.target := fun q hq => c.map_source (hsc hq)
  have hT : IsOpen (ι ⁻¹' (c '' s)) :=
    (c.toOpenPartialHomeomorph.isOpen_image_of_subset_source hs hsc).preimage
      hι.contMDiff.continuous
  have hfs : ContMDiffOn IA IU ∞ f s := by
    have h1 : ContMDiffOn IA IM ∞ (Subtype.val ∘ cod) s :=
      (c.contMDiffOn_toFun.mono hsc).congr fun q hq => hcod q hq
    have h2 := (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff _ cod s).mp h1
    exact d.symm.contMDiff.comp_contMDiffOn h2
  have hinvs : ContMDiffOn IU IA ∞ (fun x => c.invFun (ι x)) (ι ⁻¹' (c '' s)) := by
    refine c.contMDiffOn_invFun.comp hι.contMDiff.contMDiffOn ?_
    rintro x ⟨q, hq, hqx⟩
    show ι x ∈ c.target
    rw [← hqx]
    exact hcs q hq
  refine ⟨{ toFun := f
            invFun := fun x => c.invFun (ι x)
            source := s
            target := ι ⁻¹' (c '' s)
            map_source' := fun q hq => ⟨q, hq, (hιf q hq).symm⟩
            map_target' := fun x hx => by
              obtain ⟨q, hq, hqx⟩ := hx
              show c.invFun (ι x) ∈ s
              rw [← hqx, c.left_inv' (hsc hq)]
              exact hq
            left_inv' := fun q hq => by
              show c.invFun (ι (f q)) = q
              rw [hιf q hq, c.left_inv' (hsc hq)]
            right_inv' := fun x hx => by
              obtain ⟨q, hq, hqx⟩ := hx
              have hq' : c.invFun (ι x) = q := by rw [← hqx, c.left_inv' (hsc hq)]
              show f (c.invFun (ι x)) = x
              rw [hq']
              exact hinj ((hιf q hq).trans hqx)
            open_source := hs
            open_target := hT
            contMDiffOn_toFun := hfs
            contMDiffOn_invFun := hinvs }, rfl, fun q hq => hιf q hq⟩

end PartialLift

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Set

section IdElongationOfNeck

open DeRham IndexTheory.Topology DifferentialGeometry.Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **K6a: the product-neck data give an `IdElongation`.** For the original metric pulled back to
`int K` (`g₀`), every isometric elongation `(ĝ, E)` of `exists_cylindricalEnd_interior_iso` (the
data quantified in B08's `hIn`) is an `IdElongation E g₀`, with the inner half of the neck lifted to
`int K`. The returned neck is tied to the original chart by the ambient inclusion. -/
theorem exists_idElongation_lifting_neck
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∃ g₀ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)),
      (∀ x v w, g₀.inner x v w =
        g.inner x.val.val
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) ∧
      ∀ (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
        (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
          (interiorOrientation (C.orientation o)) h oY),
        (∀ p, (E.toFun p).val.val = c (p.1, neckReparam ε p.2)) →
        (∀ x, x ∉ E.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w, ĝ.inner x v w =
          g.inner x.val.val
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
        ∃ S : IdElongation E g₀, S.ε = ε ∧
          ∀ q ∈ (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)), (S.c q).val.val = c q := by
  intro _ _ _ _
  have hfront := frontier_productNeckDomain c hε hsrc hK hside hfr
  have hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := fun x => by
    rw [hfront]
    exact hC x
  have hin : ∀ z t, t ∈ Ioo (-ε) 0 → c (z, t) ∈ interior K := by
    intro z t ht
    have hV : IsOpen (c '' (univ ×ˢ Ioo (-ε) 0)) :=
      c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
        (fun w hw => hsrc ⟨mem_univ _, hw.2.1, lt_trans hw.2.2 hε⟩)
    have hVK : c '' (univ ×ˢ Ioo (-ε) 0) ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hside w.1 w.2 ⟨hw.2.1, lt_trans hw.2.2 hε⟩).mpr hw.2.2.le
    exact interior_maximal hVK hV ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hι := isLocalDiffeomorph_interiorOpens_val C hzero
  have hιinj : Function.Injective (fun y : interiorOpens (n := 3) (M := K) => y.val.val) := fun a b hab =>
    Subtype.val_injective (Subtype.val_injective hab)
  let g₀ := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g
    (fun y : interiorOpens (n := 3) (M := K) => y.val.val) hι hιinj
  have hg0 : ∀ (x : interiorOpens (n := 3) (M := K)) (v w : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x), g₀.inner x v w =
        g.inner x.val.val (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w) := fun x v w =>
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner g
      (fun y : interiorOpens (n := 3) (M := K) => y.val.val) hι hιinj x v w
  refine ⟨g₀, hg0, fun ĝ E hE hagree => ?_⟩
  have hs : IsOpen (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hsc : (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)) ⊆ c.source := fun q hq =>
    hsrc ⟨mem_univ _, hq.2.1, lt_trans hq.2.2 hε⟩
  have hsι : ∀ q ∈ (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)), c q ∈ range (fun y : interiorOpens (n := 3) (M := K) => y.val.val) := by
    intro q hq
    have hq' := hin q.1 q.2 hq.2
    exact ⟨⟨⟨c q, interior_subset hq'⟩, (mem_interiorOpens_iff_of_atlas C hzero _).mpr hq'⟩, rfl⟩
  obtain ⟨c', hsrc', hιc⟩ := exists_partialDiffeomorph_lift (fun y : interiorOpens (n := 3) (M := K) => y.val.val) hι hιinj c hs hsc hsι
    (fun q => E.toFun q)
  have hmemφ : ∀ p : Y × ℝ, (p.1, neckReparam ε p.2) ∈ (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)) :=
    fun p => ⟨mem_univ _, neckReparam_mem hε p.2⟩
  have hcomp : ∀ p, E.toFun p = c' (p.1, neckReparam ε p.2) := fun p =>
    hιinj ((hE p).trans (hιc _ (hmemφ p)).symm)
  have hc'md : ∀ q ∈ (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)),
      MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c' q := by
    intro q hq
    have hq' : q ∈ c'.source := by rw [hsrc']; exact hq
    exact (c'.contMDiffOn_toFun.contMDiffAt (c'.open_source.mem_nhds hq')).mdifferentiableAt
      (by simp)
  -- `dι ∘ dc' = dc` on the inner half of the neck
  have hkey : ∀ q ∈ (univ ×ˢ Ioo (-ε) 0 : Set (Y × ℝ)), ∀ v,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (c' q)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c' q v) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c q v := by
    intro q hq v
    have hιmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
        (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (c' q) :=
      (hι (c' q)).contMDiffAt.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp q hιmd (hc'md q hq)
    have h2 : (fun y : interiorOpens (n := 3) (M := K) => y.val.val) ∘ c' =ᶠ[nhds q] c :=
      Filter.eventually_of_mem (hs.mem_nhds hq) fun r hr => hιc r hr
    rw [h2.mfderiv_eq] at h1
    exact (congrArg (fun L => L v) h1).symm
  have hfun : E.toFun = c' ∘ Prod.map (id : Y → Y) (neckReparam ε) := funext hcomp
  refine ⟨{ ε := ε
            ε_pos := hε
            isom := fun x hx v w => (hg0 x v w).trans (hagree x hx v w).symm
            c := c'
            src := by rw [hsrc']
            neck := ?_
            comp := hcomp
            comp_deriv := ?_ }, rfl, hιc⟩
  · refine { iso := fun q hq v w => ?_, orient := fun q hq hqV => ?_ }
    · rw [hg0, hkey q hq v, hkey q hq w, hιc q hq]
      exact hiso q ⟨mem_univ _, hq.2.1, lt_trans hq.2.2 hε⟩ v w
    · obtain ⟨y, t⟩ := q
      obtain ⟨u, rfl⟩ := neckReparam_surjOn (t := t) hε hqV.2
      have hd := neckReparamDeriv_pos hε u
      have hO := neckEnd_orientation_iso C c hε hsrc o h oY hor E.toFun hE
        (fun p => E.isLocalDiffeomorph p) (y, u)
      have hch := mfderiv_comp (y, u) (hc'md _ (hmemφ (y, u)))
        ((contMDiff_neckReparamMap hε (y, u)).mdifferentiableAt (by simp))
      rw [← hfun] at hch
      let L := (timeScaleEquiv (neckReparamDeriv ε u) hd.ne').toLinearEquiv
      have htrans : ((E.isLocalDiffeomorph (y, u)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv = L.trans ((c'.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ hq).mfderivToContinuousLinearEquiv
              (by simp)).toLinearEquiv := by
        apply LinearEquiv.ext
        intro v
        show mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) E.toFun (y, u) v =
          mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c' (y, neckReparam ε u)
            (timeScaleEquiv _ hd.ne' v)
        rw [hch]
        exact congrArg _ (mfderiv_neckReparamMap hε (y, u) v)
      have s1 := timeFirstOrientation_map_timeScale h oY (y, u) (neckReparam ε u) hd L
        (fun v => rfl)
      have e1 := congrArg (Orientation.map (Fin 4) ((c'.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ hq).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv) s1.symm
      have e2 : Orientation.map (Fin 4) ((c'.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ hq).mfderivToContinuousLinearEquiv
            (by simp)).toLinearEquiv
          (Orientation.map (Fin 4) L ((timeFirstOrientation h oY).orientation (y, u))) =
          Orientation.map (Fin 4) (L.trans ((c'.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ hq).mfderivToContinuousLinearEquiv
              (by simp)).toLinearEquiv) ((timeFirstOrientation h oY).orientation (y, u)) :=
        (orientation_map_trans _ _ _).symm
      have e3 := congrArg (fun Lx => Orientation.map (Fin 4) Lx
        ((timeFirstOrientation h oY).orientation (y, u))) htrans.symm
      have e4 : (interiorOrientation (C.orientation o)).orientation (E.toFun (y, u)) =
          (interiorOrientation (C.orientation o)).orientation (c' (y, neckReparam ε u)) := by
        rw [hcomp]
      exact e1.trans (e2.trans (e3.trans (hO.trans e4)))
  · intro p v
    have hch := mfderiv_comp p (hc'md _ (hmemφ p))
      ((contMDiff_neckReparamMap hε p).mdifferentiableAt (by simp))
    rw [← hfun] at hch
    rw [E.deriv_apply, hch]
    exact congrArg _ (mfderiv_neckReparamMap hε p v)


/-- **K6a: the product-neck data give an `IdElongation`.** For the original metric pulled back to
`int K` (`g₀`), every isometric elongation `(ĝ, E)` of `exists_cylindricalEnd_interior_iso` (the
data quantified in B08's `hIn`) is an `IdElongation E g₀`, with the inner half of the neck lifted to
`int K`. -/
theorem exists_idElongation_of_neck
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∃ g₀ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)),
      (∀ x v w, g₀.inner x v w =
        g.inner x.val.val
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) ∧
      ∀ (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
        (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
          (interiorOrientation (C.orientation o)) h oY),
        (∀ p, (E.toFun p).val.val = c (p.1, neckReparam ε p.2)) →
        (∀ x, x ∉ E.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w, ĝ.inner x v w =
          g.inner x.val.val
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
        ∃ S : IdElongation E g₀, S.ε = ε := by
  intro _ _ _ _
  obtain ⟨g₀, hg₀, hE⟩ := exists_idElongation_lifting_neck c hε hsrc hK hside hfr C hC
    g o h oY hor hiso
  refine ⟨g₀, hg₀, fun ĝ E he hagree => ?_⟩
  obtain ⟨S, hS, _⟩ := hE ĝ E he hagree
  exact ⟨S, hS⟩

end IdElongationOfNeck

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Set

section IdReverseOf

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

namespace IdElongation

/-- **The elongation for any reversed orientation** `o'` (`o' = -o` pointwise) of `U`. -/
def reverseOf (S : IdElongation C g') (o' : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)
    (ho' : ∀ x, o'.orientation x = -oU.orientation x) :
    IdElongation (C.reverse o' ho') g' where
  ε := S.ε
  ε_pos := S.ε_pos
  isom := S.isom
  c := S.c
  src := S.src
  neck :=
    { iso := S.neck.iso
      orient := fun p hp hpV => by
        rw [timeFirstOrientation_opposite_orientation, Orientation.map_neg,
          S.neck.orient p hp hpV, ho'] }
  comp := S.comp
  comp_deriv := S.comp_deriv

end IdElongation

end IdReverseOf

namespace B08

section LinkFromKSide

open DeRham IndexTheory.Topology DifferentialGeometry.Topology MeasureTheory

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {K : Set M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

attribute [local instance] DeRham.interiorOpens_sigmaCompactSig

theorem HeatSide.indHeatAt_eq_of_finrank (Hs : HeatSide X μ) {τ : ℝ} (hτT : τ ∈ Ioo 0 Hs.T)
    {a b : ℕ}
    (h1 : Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μ Hs.hP₁ Hs.H₁ hτT).toLinearMap 1) =
      a)
    (h2 : Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μ Hs.hP₂ Hs.H₂ hτT).toLinearMap 1) =
      b) :
    (Hs.indHeatAt hτT : ℤ) = (a : ℤ) - b := by
  unfold HeatSide.indHeatAt LeviMcKeanSinger.indHeat
  rw [h1, h2]

/-- **K6: B08's link from the K-side dimensions.** If, for the original metric pulled back to
`int K` and every isometric elongation, the fixed spaces of `P⁺_τ` and `P⁻_τ` have the dimensions
of the K-side spaces `kerAPSPlus` and `kerAPSMinus` (K5), then B08's named LDU input holds: Weyl's
lemma for both orientations and `indHeatAt = apsIndexEnd` for `o` and for `−o`. -/
theorem hIn_of_kside
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (Hs Hs' : HeatSide X μ) {τ : ℝ} (hτT : τ ∈ Ioo 0 Hs.T) (hτT' : τ ∈ Ioo 0 Hs'.T) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    (∀ (g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
      (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
      (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
        (interiorOrientation (C.orientation o)) h oY) (S : IdElongation E g'),
      (∀ x v w, g'.inner x v w = g.inner x.val.val
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
      Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μ Hs.hP₁ Hs.H₁ hτT).toLinearMap 1) =
          Module.finrank ℝ S.kerAPSPlus ∧
        Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μ Hs.hP₂ Hs.H₂ hτT).toLinearMap 1) =
          Module.finrank ℝ S.kerAPSMinus) →
    (∀ (g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
      (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
      (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
        (interiorOrientation (C.orientation o)) h oY)
      (S : IdElongation (E.reverse (interiorOrientation (C.orientation o).opposite)
        (fun _ => rfl)) g'),
      (∀ x v w, g'.inner x v w = g.inner x.val.val
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
            (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
      Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μ Hs'.hP₁ Hs'.H₁ hτT').toLinearMap 1) =
          Module.finrank ℝ S.kerAPSPlus ∧
        Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μ Hs'.hP₂ Hs'.H₂ hτT').toLinearMap 1) =
          Module.finrank ℝ S.kerAPSMinus) →
    ∀ (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
      (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
        (interiorOrientation (C.orientation o)) h oY),
      (∀ p, (E.toFun p).val.val = c (p.1, neckReparam ε p.2)) →
      (∀ x, x ∉ E.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w, ĝ.inner x v w =
          g.inner x.val.val
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
      WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation (C.orientation o)) ∧
      WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation (C.orientation o).opposite) ∧
      (Hs.indHeatAt hτT : ℤ) = E.apsIndexEnd ∧
      (Hs'.indHeatAt hτT' : ℤ) =
        (E.reverse (interiorOrientation (C.orientation o).opposite) (fun _ => rfl)).apsIndexEnd := by
  intro _ _ _ _ _ hK5 hK5' ĝ E hE hagree
  obtain ⟨g₀, hg0, hS⟩ := exists_idElongation_of_neck c hε hsrc hK hside hfr C hC g o h oY hor hiso
  obtain ⟨S, -⟩ := hS ĝ E hE hagree
  have S' := S.reverseOf (interiorOrientation (C.orientation o).opposite) (fun _ => rfl)
  obtain ⟨d1, d2⟩ := hK5 g₀ ĝ E S hg0
  obtain ⟨d1', d2'⟩ := hK5' g₀ ĝ E S' hg0
  exact ⟨EllReg.weakHarmonicTwoFormsSmooth_ellreg ĝ _,
    EllReg.weakHarmonicTwoFormsSmooth_ellreg ĝ _,
    (Hs.indHeatAt_eq_of_finrank hτT d1 d2).trans S.apsIndexEnd_eq_finrank.symm,
    (Hs'.indHeatAt_eq_of_finrank hτT' d1' d2').trans S'.apsIndexEnd_eq_finrank.symm⟩

end LinkFromKSide

end B08

end IndexTheory

end
