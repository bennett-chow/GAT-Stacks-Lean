import IndexTheory.DeRham.RelativeWedgeCup
import IndexTheory.Topology.OrientedBallInterior
import IndexTheory.DeRham.OrientedBallIntegral
import IndexTheory.DeRham.OrientedBallExistence
import IndexTheory.Geometry.ALECanonicalTruncationClass
import DifferentialGeometry.Topology.Homology.Naturality

/-!
# Integration against the relative fundamental class

* `relDeRhamEquiv_pullback`: the relative de Rham isomorphism is natural in the subspace.
* `relDeRhamEquiv_eval_simplex`, `relDeRhamEquiv_pairing_ball`: a relative de Rham class of a
  form vanishing outside a small oriented ball, paired with the ball class, is the integral over
  the oriented test simplex.
* `relDeRhamEquiv_pairing_eq_integral`: open-pair version on a boundaryless σ-compact oriented
  manifold, by a partition of unity.
* `interiorOrientation`, `OrientedBallParam.toBoundary`: the induced orientation of `int K` and
  transport of oriented balls of `int K` to `K`.
* `pairing_relFundClass_eq_integral` (dimension four): for a top form `γ` on `int K` supported
  away from an open neighbourhood `B` of `∂K`, the class in `H⁴(K, ∂K; ℝ)` coming from the
  relative de Rham class of `γ` evaluates on `[K, ∂K]` to `∫_{int K} γ`;
  `bijective_pullback_interiorIncl` gives existence and uniqueness of the class in `H⁴(K, B; ℝ)`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

section BallPairing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {m : ℕ}
  {o : ManifoldOrientation I M (m + 1)}

/-- The image of the ball class in the simplicial-pair model is the class of the oriented test
simplex. -/
theorem ballClass_singularPair (ψ : OrientedBallParam m o) (r : ℝ)
    (hr : r < 1 / ((m : ℝ) + 1)) :
    ∃ hc : ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) ψ.simplex.toSingularChain ∈
      complexCycles ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (m + 1),
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1)).hom.hom
          (ψ.singularLocalClass r hr) = complexCycleClass _ (m + 1) ⟨_, hc⟩ := by
  have hπ : ((DifferentialGeometry.Homology.relativeChainComplexSingularPairIso (TopCat.of M)
      (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ))).hom.f (m + 1)).hom
        (((DifferentialGeometry.Homology.relativeProjection (TopCat.of M) (ψ.ballImage r)ᶜ
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1)).hom ψ.simplex.toSingularChain) =
      ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) ψ.simplex.toSingularChain :=
    congrArg (fun φ : (TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ)) ⟶ (pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplex
          (ModuleCat.of ℝ (ULift.{0} ℝ)) => (φ.f (m + 1)).hom ψ.simplex.toSingularChain)
      (DifferentialGeometry.Homology.relativeProjection_singularPairIso_hom (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)))
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hd := IndexTheory.DeRham.singularRelativeProjection_mem_cycles'
    (⟨(ψ.ballImage r)ᶜ, (ψ.isCompact_ballImage hr1).isClosed.isOpen_compl⟩ : Opens M) (m + 1)
    ⟨Finsupp.single ψ.simplex 1, ψ.simplex_mem_locRelCycles hr⟩
  simp only [Opens.coe_mk, smoothToSingularChain_single, one_smul] at hd
  have hc : ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) ψ.simplex.toSingularChain ∈
      complexCycles ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (m + 1) := by
    rw [← hπ]
    exact complexCycles_map _ (m + 1) hd
  refine ⟨hc, ?_⟩
  have h1 := homologyMap_complexCycleClass
    (DifferentialGeometry.Homology.relativeChainComplexSingularPairIso (TopCat.of M)
      (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ))).hom (m + 1) ⟨_, hd⟩
  refine h1.trans ?_
  congr 1
  exact Subtype.ext hπ

omit [T2Space M] in
/-- Evaluation of a relative singular class on the class of the oriented test simplex. -/
theorem ssetRelativeKroneckerPairing_ballClass (ψ : OrientedBallParam m o) (r : ℝ)
    (f : (ssetRelativeCoboundary (pair (TopCat.of M) (ψ.ballImage r)ᶜ) (m + 1)).ker)
    (hc : ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) ψ.simplex.toSingularChain ∈
      complexCycles ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (m + 1)) :
    ssetRelativeKroneckerPairing (pair (TopCat.of M) (ψ.ballImage r)ᶜ) (m + 1)
        (ssetRelativeCocycleClass _ (m + 1) f) (complexCycleClass _ (m + 1) ⟨_, hc⟩) =
      f.1.1 ψ.simplex.toSingularSimplex := by
  rw [ssetRelativeKroneckerPairing_apply]
  change ssetRelativeKronecker _ (m + 1) f.1
    (((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) ψ.simplex.toSingularChain) = _
  refine (ssetRelativeKronecker_projection (pair (TopCat.of M) (ψ.ballImage r)ᶜ) (m + 1)
    f.1 _).trans ?_
  exact (ssetKronecker_ι (m + 1) f.1.1 ψ.simplex.toSingularSimplex 1).trans (one_mul _)

end BallPairing

section RelNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem relCochains_mono {A A' : Set M} (h : A ⊆ A') {k : ℕ} {f : SmoothCochain I M k}
    (hf : f ∈ relCochains I A' k) : f ∈ relCochains I A k :=
  fun σ hσ => hf σ fun x => h (hσ x)

variable (M) in
/-- Inclusion of relative cochains `C(M, A') → C(M, A)` for `A ⊆ A'`. -/
def relCochainIncl {A A' : Set M} (h : A ⊆ A') :
    relCochainComplex I M A' ⟶ relCochainComplex I M A where
  f k := ModuleCat.ofHom (LinearMap.codRestrict (relCochains I A k)
    (relCochains I A' k).subtype (fun f => relCochains_mono I h f.2))
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [relCochainComplex_d, relCochainComplex_d]
    rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem pullback_singularToSmoothRelHom (A A' : Opens M) (h : (A : Set M) ⊆ A') :
    ssetRelativeCochainMap (pairMap (𝟙 (TopCat.of M)) (show MapsTo (𝟙 (TopCat.of M)) (A : Set M)
        (A' : Set M) from fun _ hx => h hx)) ≫ singularToSmoothRelHom I M A =
      singularToSmoothRelHom I M A' ≫ relCochainIncl I M h := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  rfl

/-- **Naturality of the relative de Rham isomorphism** in the subspace, on forms vanishing on
the larger subspace. -/
theorem relDeRhamEquiv_pullback (A A' : Opens M) (h : (A : Set M) ⊆ A') (k : ℕ)
    (w : DifferentialForm I M k)
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) k)
    (hvan : ∀ x : M, x ∈ A' → w x = 0) :
    relDeRhamEquiv I A k (cocomplexCycleClass _ k
        ⟨_, relCone_mem_cocycles_of_vanish I A k w hw (fun x hx => hvan x (h hx))⟩) =
      ssetRelativeCohomologyPullback (pairMap (𝟙 (TopCat.of M))
        (show MapsTo (𝟙 (TopCat.of M)) (A : Set M) (A' : Set M) from fun _ hx => h hx)) k
        (relDeRhamEquiv I A' k (cocomplexCycleClass _ k
          ⟨_, relCone_mem_cocycles_of_vanish I A' k w hw hvan⟩)) := by
  have hw0 := (mem_cocycles_deRham_iff I w).mp hw
  apply (singularToSmoothRelHom_bijective I A k).1
  rw [singularToSmoothRelHom_relDeRhamEquiv I A k w hw (fun x hx => hvan x (h hx))
    (deRhamCochainMap_mem_relCocycles I A w hw0 (fun x hx => hvan x (h hx)))]
  change _ = (HomologicalComplex.homologyMap (singularToSmoothRelHom I M A) k).hom
    ((HomologicalComplex.homologyMap (ssetRelativeCochainMap (pairMap (𝟙 (TopCat.of M))
      (show MapsTo (𝟙 (TopCat.of M)) (A : Set M) (A' : Set M) from fun _ hx => h hx))) k).hom _)
  refine Eq.trans ?_ (homologyMap_comp_apply' _ _ k _)
  rw [pullback_singularToSmoothRelHom I A A' h]
  refine Eq.trans ?_ (homologyMap_comp_apply' _ _ k _).symm
  rw [singularToSmoothRelHom_relDeRhamEquiv I A' k w hw hvan
      (deRhamCochainMap_mem_relCocycles I A' w hw0 hvan), homologyMap_cocomplexCycleClass]
  rfl

/-- **Evaluation of the relative de Rham isomorphism on a simplex with faces in `A`**: any
singular cocycle representing the class of a closed form `w` vanishing on `A` takes the value
`∫_σ w` on a smooth simplex `σ` whose faces lie in `A`. -/
theorem relDeRhamEquiv_eval_simplex (A : Opens M) (k : ℕ) (w : DifferentialForm I M (k + 1))
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) (k + 1))
    (hvan : ∀ x : M, x ∈ A → w x = 0)
    (f : (ssetRelativeCoboundary (pair (TopCat.of M) (A : Set M)) (k + 1)).ker)
    (hfe : ssetRelativeCocycleClass _ (k + 1) f = relDeRhamEquiv I A (k + 1)
      (cocomplexCycleClass _ (k + 1) ⟨_, relCone_mem_cocycles_of_vanish I A (k + 1) w hw hvan⟩))
    (σ : SmoothSimplex I M (k + 1)) (hσ : ∀ i x, (σ.face i).1 x ∈ A) :
    f.1.1 σ.toSingularSimplex = integralSimplex w σ := by
  have hw0 := (mem_cocycles_deRham_iff I w).mp hw
  have hf' : f.1 ∈ cocomplexCycles (ssetRelativeCochainComplex
      (pair (TopCat.of M) (A : Set M))) (k + 1) := by
    change ((ssetRelativeCochainComplex _).d (k + 1) (k + 1 + 1)).hom f.1 = 0
    rw [ssetRelativeCochainComplex_d]
    exact f.2
  have hfe' : cocomplexCycleClass _ (k + 1) ⟨f.1, hf'⟩ = relDeRhamEquiv I A (k + 1)
      (cocomplexCycleClass _ (k + 1) ⟨_, relCone_mem_cocycles_of_vanish I A (k + 1) w hw hvan⟩) :=
    hfe
  have h1 := congrArg
    (HomologicalComplex.homologyMap (singularToSmoothRelHom I M A) (k + 1)).hom hfe'
  rw [singularToSmoothRelHom_relDeRhamEquiv I A (k + 1) w hw hvan
    (deRhamCochainMap_mem_relCocycles I A w hw0 hvan), homologyMap_cocomplexCycleClass] at h1
  obtain ⟨T, hT, hTe⟩ := exists_rel_primitive I A _ _ _ _ h1
  have h2 := congrFun hTe σ
  rw [smoothCoboundary_apply,
    Finset.sum_eq_zero fun i _ => by rw [hT _ (hσ i), mul_zero]] at h2
  exact sub_eq_zero.mp h2

/-- **The relative de Rham class of a form supported in a small ball, paired with the ball
class, is the integral over the oriented test simplex.** -/
theorem relDeRhamEquiv_pairing_ball {m : ℕ} {o : ManifoldOrientation I M (m + 1)}
    (ψ : OrientedBallParam m o) (r : ℝ) (hr : r < 1 / ((m : ℝ) + 1)) (A : Opens M)
    (hA : (A : Set M) = (ψ.ballImage r)ᶜ) (w : DifferentialForm I M (m + 1))
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) (m + 1))
    (hvan : ∀ x : M, x ∈ A → w x = 0) :
    ssetRelativeKroneckerPairing (pair (TopCat.of M) (A : Set M)) (m + 1)
        (relDeRhamEquiv I A (m + 1) (cocomplexCycleClass _ (m + 1)
          ⟨_, relCone_mem_cocycles_of_vanish I A (m + 1) w hw hvan⟩))
        ((DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
          (A : Set M) (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1)).hom.hom
            (cast (by rw [hA]) (ψ.singularLocalClass r hr))) =
      integralSimplex w ψ.simplex := by
  obtain ⟨s, hs⟩ := A
  simp only [Opens.coe_mk] at hA
  subst hA
  obtain ⟨hc, hcl⟩ := ballClass_singularPair ψ r hr
  obtain ⟨f, hf⟩ := ssetRelativeCocycleClass_surjective (pair (TopCat.of M) (ψ.ballImage r)ᶜ)
    (m + 1) (relDeRhamEquiv I ⟨(ψ.ballImage r)ᶜ, hs⟩ (m + 1) (cocomplexCycleClass _ (m + 1)
      ⟨_, relCone_mem_cocycles_of_vanish I ⟨(ψ.ballImage r)ᶜ, hs⟩ (m + 1) w hw hvan⟩))
  change ssetRelativeKroneckerPairing _ (m + 1) _
    ((DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
      (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1)).hom.hom
        (ψ.singularLocalClass r hr)) = _
  rw [hcl, ← hf, ssetRelativeKroneckerPairing_ballClass]
  exact relDeRhamEquiv_eval_simplex I ⟨(ψ.ballImage r)ᶜ, hs⟩ m w hw hvan f hf ψ.simplex
    (fun i x => ψ.simplex_face_not_mem hr i x)

end RelNaturality

section OpenPairIntegral

open MeasureTheory DifferentialGeometry.Integral.Measure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {m : ℕ}

omit [I.Boundaryless] in
/-- Finite additivity of the top-form integral on forms supported in a fixed compact set. -/
theorem integralTopForm_sum_of_support (g : SmoothRiemannianMetric I M) {n : ℕ}
    (o : ManifoldOrientation I M n) {ι : Type} (T : Finset ι) (β : ι → DifferentialForm I M n)
    {C : Set M} (hC : IsCompact C) (hβ : ∀ i ∈ T, formTSupport (β i) ⊆ C) :
    integralTopForm g o (∑ i ∈ T, β i) = ∑ i ∈ T, integralTopForm g o (β i) := by
  classical
  let _ : MeasurableSpace M := borel M
  have hint : ∀ α : DifferentialForm I M n, formTSupport α ⊆ C →
      Integrable (topFormDensity g o α) (riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun α hα => (integrableOn_topFormDensity_of_isCompact g o α hC).integrable_of_forall_notMem_eq_zero
      fun x hx => topFormDensity_eq_of_eq_smul g o α x 0 (by
        rw [zero_smul]
        exact eq_zero_of_not_mem_formTSupport fun h => hx (hα h))
  induction T using Finset.induction_on with
  | empty =>
    simp
  | insert a T ha ih =>
    have hT : ∀ i ∈ T, formTSupport (β i) ⊆ C := fun i hi => hβ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integralTopForm_add g o _ _ (hint _ (hβ a (Finset.mem_insert_self a T)))
        (hint _ ((formsSupportedIn I M n C).sum_mem fun i hi => hT i hi)), ih hT]

variable (I) in
/-- The relative de Rham class `[(w, 0)]` of a top form whose closed support avoids `A`. -/
def topRelClass (o : ManifoldOrientation I M (m + 1)) (A : Opens M) (w : DifferentialForm I M (m + 1))
    (hw : formTSupport w ⊆ (A : Set M)ᶜ) : (relCone (formRestrictHom I M A)).homology (m + 1) :=
  cocomplexCycleClass _ (m + 1) ⟨(w, 0), relCone_mem_cocycles_of_vanish I A (m + 1) w
    ((mem_cocycles_deRham_iff I w).mpr (exteriorDerivative_eq_zero_of_top o w))
    (fun _ hx => eq_zero_of_not_mem_formTSupport fun h => hw h hx)⟩

omit [Nontrivial E] [T2Space M] [SigmaCompactSpace M] in
theorem topRelClass_congr (o : ManifoldOrientation I M (m + 1)) (A : Opens M)
    {w w' : DifferentialForm I M (m + 1)} (h : w = w') (hw : formTSupport w ⊆ (A : Set M)ᶜ)
    (hw' : formTSupport w' ⊆ (A : Set M)ᶜ) : topRelClass I o A w hw = topRelClass I o A w' hw' := by
  subst h
  rfl

omit [Nontrivial E] [T2Space M] [SigmaCompactSpace M] in
theorem topRelClass_sum (o : ManifoldOrientation I M (m + 1)) (A : Opens M) {ι : Type}
    (T : Finset ι) (β : ι → DifferentialForm I M (m + 1))
    (hβ : ∀ i, formTSupport (β i) ⊆ (A : Set M)ᶜ)
    (hs : formTSupport (∑ i ∈ T, β i) ⊆ (A : Set M)ᶜ) :
    topRelClass I o A (∑ i ∈ T, β i) hs = ∑ i ∈ T, topRelClass I o A (β i) (hβ i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine (topRelClass_congr o A Finset.sum_empty hs
      (formsSupportedIn I M (m + 1) (A : Set M)ᶜ).zero_mem).trans ?_
    rw [Finset.sum_empty]
    unfold topRelClass
    exact (congrArg _ (Subtype.ext rfl)).trans (map_zero _)
  | insert a T ha ih =>
    have hsT : formTSupport (∑ i ∈ T, β i) ⊆ (A : Set M)ᶜ :=
      (formsSupportedIn I M (m + 1) (A : Set M)ᶜ).sum_mem fun i _ => hβ i
    refine (topRelClass_congr o A (Finset.sum_insert ha) hs
      ((formsSupportedIn I M (m + 1) (A : Set M)ᶜ).add_mem (hβ a) hsT)).trans ?_
    rw [Finset.sum_insert ha, ← ih hsT]
    unfold topRelClass
    rw [← map_add]
    congr 1
    exact Subtype.ext (Prod.ext rfl (add_zero _).symm)

/-- **Local normalization ⟹ integration, open-pair version.** Let `μ` be a relative class of
`(M, A)` whose image in `H(M, M ∖ ψ(B̄(0, r)))` is the oriented ball class for every oriented
ball `ψ` lying outside `closure A` (with `r` the standard bump radius). Then pairing `μ` with the
relative de Rham class of a top form `w`, supported in a compact set disjoint from
`closure A`, gives `∫_M w`. -/
theorem relDeRhamEquiv_pairing_eq_integral (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) (A : Opens M)
    (μ : (pair (TopCat.of M) (A : Set M)).homology (C := ModuleCat.{0} ℝ)
      (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1))
    (hμ : ∀ (ψ : OrientedBallParam m o), ψ.toFun '' ψ.domain ⊆ (closure (A : Set M))ᶜ →
      ∀ (h : (A : Set M) ⊆ (ψ.ballImage (bumpRadius m))ᶜ),
      SSetPair.homologyMap (pairMap (𝟙 (TopCat.of M))
          (show MapsTo (𝟙 (TopCat.of M)) (A : Set M) (ψ.ballImage (bumpRadius m))ᶜ from
            fun _ hx => h hx))
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1) μ =
        (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
          (ψ.ballImage (bumpRadius m))ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1)).hom.hom
          (ψ.singularLocalClass (bumpRadius m) (bumpRadius_lt m)))
    (w : DifferentialForm I M (m + 1)) {C : Set M} (hC : IsCompact C)
    (hCA : Disjoint C (closure (A : Set M))) (hwC : formTSupport w ⊆ C)
    (hw : formTSupport w ⊆ (A : Set M)ᶜ) :
    ssetRelativeKroneckerPairing (pair (TopCat.of M) (A : Set M)) (m + 1)
        (relDeRhamEquiv I A (m + 1) (topRelClass I o A w hw)) μ = integralTopForm g o w := by
  classical
  let r := bumpRadius m
  have hr : r < 1 / ((m : ℝ) + 1) := bumpRadius_lt m
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  -- one oriented ball around each point outside `closure A`
  have hex : ∀ p : ((closure (A : Set M))ᶜ : Set M), ∃ ψ : OrientedBallParam m o,
      ∃ _ : ψ.toFun 0 = p.1, ψ.toFun '' ψ.domain ⊆ (closure (A : Set M))ᶜ := fun p => by
    obtain ⟨ψ, h0, hs⟩ :=
      exists_orientedBallParam_subset o p.1 (isClosed_closure.isOpen_compl.mem_nhds p.2)
    exact ⟨ψ, h0, hs⟩
  choose ψ hψ0 hψsub using hex
  let U : ((closure (A : Set M))ᶜ : Set M) → Set M := fun p => (ψ p).toFun '' Metric.ball 0 r
  have hUo (p) : IsOpen (U p) :=
    (ψ p).isOpen_image _ (fun y hy => (ψ p).closedBall_subset
      (Metric.closedBall_subset_closedBall hr1 (Metric.ball_subset_closedBall hy)))
      Metric.isOpen_ball
  have hball (p) : (ψ p).ballImage r ⊆ (closure (A : Set M))ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact hψsub p ⟨y, (ψ p).closedBall_subset (Metric.closedBall_subset_closedBall hr1 hy), rfl⟩
  have hUball (p) : U p ⊆ (ψ p).ballImage r :=
    image_mono Metric.ball_subset_closedBall
  have hcov : C ⊆ ⋃ p, U p := by
    intro x hx
    have hxA : x ∈ (closure (A : Set M))ᶜ := fun h => Set.disjoint_left.mp hCA hx h
    exact mem_iUnion.mpr ⟨⟨x, hxA⟩, 0, Metric.mem_ball_self (bumpRadius_pos m), hψ0 _⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hC.isClosed U hUo hcov
  set T := (ρ.locallyFinite.finite_nonempty_inter_compact hC).toFinset
  let β : ((closure (A : Set M))ᶜ : Set M) → DifferentialForm I M (m + 1) :=
    fun p => smoothScaleForm (ρ p) (ρ p).contMDiff w
  have hβU (p) : formTSupport (β p) ⊆ U p :=
    (formTSupport_smoothScaleForm_subset _ _ _).trans (hρ p)
  have hβA (p) : formTSupport (β p) ⊆ (A : Set M)ᶜ := fun x hx hxA =>
    hball p (hUball p (hβU p hx)) (subset_closure hxA)
  have hβC (p) : formTSupport (β p) ⊆ C :=
    (closure_mono (s := {x | β p x ≠ 0}) (t := {x | w x ≠ 0}) fun x (hx : β p x ≠ 0)
      (h0 : w x = 0) => hx (show (ρ p) x • w x = 0 by rw [h0, smul_zero])).trans hwC
  have hdecomp : w = ∑ p ∈ T, β p := by
    apply ContMDiffSection.ext
    intro x
    rw [differentialForm_finset_sum_apply]
    simp only [β, smoothScaleForm_apply]
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ C
    · have h1 : ∑ p ∈ T, ρ p x = 1 := by
        rw [← finsum_eq_sum_of_support_subset (fun p => ρ p x)]
        · exact ρ.sum_eq_one hx
        · intro p hp
          rw [Set.Finite.coe_toFinset]
          exact ⟨x, hp, hx⟩
      rw [h1, one_smul]
    · rw [eq_zero_of_not_mem_formTSupport fun h => hx (hwC h), smul_zero]
  have hsA : formTSupport (∑ p ∈ T, β p) ⊆ (A : Set M)ᶜ :=
    (formsSupportedIn I M (m + 1) (A : Set M)ᶜ).sum_mem fun p _ => hβA p
  -- each piece
  have hpiece (p) : ssetRelativeKroneckerPairing (pair (TopCat.of M) (A : Set M)) (m + 1)
      (relDeRhamEquiv I A (m + 1) (topRelClass I o A (β p) (hβA p))) μ =
        integralTopForm g o (β p) := by
    have hAB : (A : Set M) ⊆ ((ψ p).ballImage r)ᶜ := fun x hx hxB =>
      hball p hxB (subset_closure hx)
    let B : Opens M := ⟨((ψ p).ballImage r)ᶜ, ((ψ p).isCompact_ballImage hr1).isClosed.isOpen_compl⟩
    have hvanB : ∀ x : M, x ∈ B → β p x = 0 := fun x hx =>
      eq_zero_of_not_mem_formTSupport fun h => hx (hUball p (hβU p h))
    have hwc := (mem_cocycles_deRham_iff I (β p)).mpr (exteriorDerivative_eq_zero_of_top o (β p))
    have h1 := relDeRhamEquiv_pullback I A B hAB (m + 1) (β p) hwc hvanB
    change ssetRelativeKroneckerPairing _ (m + 1) (relDeRhamEquiv I A (m + 1)
      (cocomplexCycleClass _ (m + 1) ⟨_, relCone_mem_cocycles_of_vanish I A (m + 1) (β p) hwc
        (fun x hx => hvanB x (hAB hx))⟩)) μ = _
    rw [h1, ssetRelativeKroneckerPairing_pullback, hμ (ψ p) (hψsub p) hAB]
    have h2 := relDeRhamEquiv_pairing_ball (I := I) (ψ p) r hr B rfl (β p) hwc hvanB
    rw [cast_eq] at h2
    refine h2.trans ?_
    exact ((ψ p).integralTopForm_eq_integralSimplex g hr.le (β p) (hβU p)).symm
  rw [topRelClass_congr o A hdecomp hw hsA, topRelClass_sum o A T β hβA hsA, map_sum, map_sum,
    LinearMap.sum_apply]
  conv_rhs => rw [hdecomp]
  rw [integralTopForm_sum_of_support g o T β hC (fun p _ => hβC p)]
  exact Finset.sum_congr rfl fun p _ => hpiece p

end OpenPairIntegral

end IndexTheory.DeRham

open Set TopologicalSpace
open scoped Manifold ContDiff Topology Simplicial


namespace IndexTheory.Topology

open DifferentialGeometry IndexTheory.DeRham

section InteriorBalls

variable {n : ℕ} {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace (n + 1)) K]
  [IsManifold (𝓡∂ (n + 1)) ∞ K]

attribute [local instance] interiorOpensChartedSpace

local instance interiorOpens_isManifold' :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (interiorOpens (n := n) (M := K)) :=
  DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞

theorem tangentChartEquiv_interiorOpens (p x : interiorOpens (n := n) (M := K))
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).baseSet)
    (hx' : x.val ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) p.val).baseSet) :
    tangentChartEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (interiorOpens (n := n) (M := K)) p x hx =
      tangentChartEquiv (𝓡∂ (n + 1)) K p.val x.val hx' := by
  apply LinearEquiv.ext
  intro v
  exact trivializationAt_interiorOpens_snd p x v

theorem mem_baseSet_val_interiorOpens (p x : interiorOpens (n := n) (M := K))
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).baseSet) :
    x.val ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) p.val).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet] at hx ⊢
  have h := hx.1
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at h
  exact h

/-- The orientation of the interior `int K` (with its model-vector-space atlas) induced by an
orientation of the manifold with boundary `K`. -/
def interiorOrientation (o : ManifoldOrientation (𝓡∂ (n + 1)) K (n + 1)) :
    ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (interiorOpens (n := n) (M := K))
      (n + 1) where
  dimension_eq := o.dimension_eq
  orientation x := o.orientation x.val
  locally_constant p x hx := by
    obtain ⟨W, hWo, hxW, hWs, hW⟩ := o.locally_constant p.val x.val (mem_baseSet_val_interiorOpens p x hx)
    refine ⟨Subtype.val ⁻¹' W ∩ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).baseSet,
      (hWo.preimage continuous_subtype_val).inter (Bundle.Trivialization.open_baseSet _),
      ⟨hxW, hx⟩, inter_subset_right, fun y hy => ?_⟩
    rw [tangentChartEquiv_interiorOpens p y hy.2 (mem_baseSet_val_interiorOpens p y hy.2),
      tangentChartEquiv_interiorOpens p x hx (mem_baseSet_val_interiorOpens p x hx)]
    exact hW y.val hy.1

/-- The inclusion `int K → K` (model-space atlas on the interior) has derivative the identity. -/
theorem hasMFDerivAt_val_interiorOpens (x : interiorOpens (n := n) (M := K)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1))
      (Subtype.val : interiorOpens (n := n) (M := K) → K) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
  have hnhds : range (𝓡∂ (n + 1)) ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) :=
    mem_interior_iff_mem_nhds.mp (isInteriorPoint_interiorOpens_val x)
  have ht : (extChartAt (𝓡∂ (n + 1)) x).target ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x
    rwa [nhdsWithin_eq_nhds.mpr hnhds] at h
  refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
  filter_upwards [ht] with z hz
  change (extChartAt (𝓡∂ (n + 1)) x) ((extChartAt (𝓡∂ (n + 1)) x).symm z) = z
  exact (extChartAt (𝓡∂ (n + 1)) x).right_inv hz

theorem contMDiff_val_interiorOpens :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞
      (Subtype.val : interiorOpens (n := n) (M := K) → K) :=
  (contMDiff_subtype_val (I := 𝓡∂ (n + 1)) (U := interiorOpens (n := n) (M := K))).comp
    (DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id (𝓡∂ (n + 1)) ∞)

/-- An oriented ball of the interior `int K` is an oriented ball of `K`. -/
def _root_.IndexTheory.DeRham.OrientedBallParam.toBoundary {o : ManifoldOrientation (𝓡∂ (n + 1)) K (n + 1)}
    (ψ : OrientedBallParam n (interiorOrientation o)) : OrientedBallParam n o where
  domain := ψ.domain
  isOpen_domain := ψ.isOpen_domain
  closedBall_subset := ψ.closedBall_subset
  tauMap_mem := ψ.tauMap_mem
  toFun := Subtype.val ∘ ψ.toFun
  contMDiffOn := contMDiff_val_interiorOpens.comp_contMDiffOn ψ.contMDiffOn
  injOn := Subtype.val_injective.comp_injOn ψ.injOn
  isOpen_image V hV hVo := by
    rw [image_comp]
    exact (interiorOpens (n := n) (M := K)).isOpen.isOpenMap_subtype_val _
      (ψ.isOpen_image V hV hVo)
  orientation_eq y hy := by
    obtain ⟨e, he, ho⟩ := ψ.orientation_eq y hy
    refine ⟨e, fun v => ?_, ho⟩
    have hψ : MDifferentiableAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ψ.toFun y :=
      (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [((hasMFDerivAt_val_interiorOpens (ψ.toFun y)).comp y hψ.hasMFDerivAt).mfderiv]
    exact he v

theorem _root_.IndexTheory.DeRham.OrientedBallParam.toBoundary_ballImage {o : ManifoldOrientation (𝓡∂ (n + 1)) K (n + 1)}
    (ψ : OrientedBallParam n (interiorOrientation o)) (r : ℝ) :
    ψ.toBoundary.ballImage r = Subtype.val '' ψ.ballImage r :=
  image_comp Subtype.val ψ.toFun (Metric.closedBall 0 r)

theorem _root_.IndexTheory.DeRham.OrientedBallParam.toBoundary_simplex {o : ManifoldOrientation (𝓡∂ (n + 1)) K (n + 1)}
    (ψ : OrientedBallParam n (interiorOrientation o)) :
    ψ.toBoundary.simplex.toSingularSimplex =
      (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(interiorOpens (n := n) (M := K), K)))).app (Opposite.op ⦋n + 1⦌)
        ψ.simplex.toSingularSimplex :=
  rfl

end InteriorBalls

end IndexTheory.Topology

namespace IndexTheory.DeRham

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair IndexTheory.Topology
open scoped Manifold ContDiff Simplicial _root_.Topology

section PairMapApply

theorem pairHomologyMap_comp_apply {X Y W : TopCat.{0}} {A : Set X} {B : Set Y} {D : Set W}
    (f : X ⟶ Y) (g : Y ⟶ W) (hf : MapsTo f A B) (hg : MapsTo g B D) (hfg : MapsTo (f ≫ g) A D)
    (k : ℕ) (x : (pair X A).homology (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) k) :
    SSetPair.homologyMap (pairMap (f ≫ g) hfg) (ModuleCat.of ℝ (ULift.{0} ℝ)) k x =
      SSetPair.homologyMap (pairMap g hg) (ModuleCat.of ℝ (ULift.{0} ℝ)) k
        (SSetPair.homologyMap (pairMap f hf) (ModuleCat.of ℝ (ULift.{0} ℝ)) k x) := by
  rw [pairMap_comp f g hf hg hfg, SSetPair.homologyMap_comp]
  rfl

end PairMapApply

section BoundaryIntegral

variable {n : ℕ} {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace (n + 1)) K]
  [IsManifold (𝓡∂ (n + 1)) ∞ K] [T2Space K]

attribute [local instance] interiorOpensChartedSpace

local instance interiorOpens_isManifold'' :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (interiorOpens (n := n) (M := K)) :=
  DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞

/-- The inclusion `int K → K` as a map of topological spaces. -/
abbrev interiorIncl : TopCat.of (interiorOpens (n := n) (M := K)) ⟶ TopCat.of K :=
  TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := K), K))

/-- **Transport of the ball class from `int K` to `K`.** -/
theorem interiorIncl_ballClass
    {o : ManifoldOrientation (𝓡∂ (n + 1)) K (n + 1)}
    (ψ : OrientedBallParam n (interiorOrientation o)) (r : ℝ) (hr : r < 1 / ((n : ℝ) + 1))
    (hf : MapsTo (interiorIncl (n := n) (K := K)) (ψ.ballImage r)ᶜ (ψ.toBoundary.ballImage r)ᶜ) :
    SSetPair.homologyMap (pairMap (interiorIncl (n := n) (K := K)) hf)
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1)
        ((DifferentialGeometry.Homology.relativeHomologySingularPairIso
          (TopCat.of (interiorOpens (n := n) (M := K))) (ψ.ballImage r)ᶜ
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1)).hom.hom (ψ.singularLocalClass r hr)) =
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of K)
        (ψ.toBoundary.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1)).hom.hom
        (ψ.toBoundary.singularLocalClass r hr) := by
  obtain ⟨hcU, hU⟩ := ballClass_singularPair ψ r hr
  obtain ⟨hcK, hK⟩ := ballClass_singularPair ψ.toBoundary r hr
  rw [hU, hK]
  refine (homologyMap_complexCycleClass _ (n + 1) _).trans ?_
  congr 1
  apply Subtype.ext
  have hnat := congrArg (fun F => (F.f (n + 1)).hom ψ.simplex.toSingularChain)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℝ)).app
      (ModuleCat.of ℝ (ULift.{0} ℝ))).naturality (pairMap (interiorIncl (n := n) (K := K)) hf))
  change ((pair (TopCat.of K) (ψ.toBoundary.ballImage r)ᶜ).chainComplexπ
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (n + 1)
      ((SSet.chainComplexMap (TopCat.toSSet.map (interiorIncl (n := n) (K := K)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (n + 1) ψ.simplex.toSingularChain) =
    (SSetPair.chainComplexMap (pairMap (interiorIncl (n := n) (K := K)) hf)
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (n + 1)
      (((pair (TopCat.of (interiorOpens (n := n) (M := K))) (ψ.ballImage r)ᶜ).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (n + 1) ψ.simplex.toSingularChain) at hnat
  refine hnat.symm.trans ?_
  congr 1
  have h := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (interiorIncl (n := n) (K := K)))
    (ModuleCat.of ℝ (ULift.{0} ℝ)) ψ.simplex.toSingularSimplex
  exact congrArg (fun F => F.hom (ULift.up (1 : ℝ))) h

omit [IsManifold (𝓡∂ (n + 1)) ∞ K] [T2Space K] in
theorem pairMap_congr {X Y : TopCat.{0}} {A : Set X} {B : Set Y} {f f' : X ⟶ Y} (h : f = f')
    (hf : MapsTo f A B) (hf' : MapsTo f' A B) : pairMap f hf = pairMap f' hf' := by
  subst h
  rfl

omit [T2Space K] in
/-- **Excision for the interior.** If `t` is open and `int K ∪ t = K`, then including
`(int K, int K ∩ t)` into `(K, t)` is an isomorphism on relative homology. -/
theorem bijective_homologyMap_interiorIncl (T : Set (interiorOpens (n := n) (M := K)))
    (t : Set K) (ht : IsOpen t)
    (hcov : ((interiorOpens (n := n) (M := K) : Opens K) : Set K) ∪ t = univ)
    (hT : T = Subtype.val ⁻¹' t) (hf : MapsTo (interiorIncl (n := n) (K := K)) T t) (k : ℕ) :
    Function.Bijective (SSetPair.homologyMap (pairMap (interiorIncl (n := n) (K := K)) hf)
      (ModuleCat.of ℝ (ULift.{0} ℝ)) k) := by
  subst hT
  exact bijective_pairHomologyMap_of_bijective (ModuleCat.of ℝ (ULift.{0} ℝ)) _ _ k
    (bijective_relativeHomologyMap_subtype_of_openCover (ModuleCat.of ℝ (ULift.{0} ℝ))
      (interiorOpens (n := n) (M := K)).isOpen ht hcov k)

variable (n) in
/-- The trace `int K ∩ B` of a subset `B ⊆ K` on the interior, as an open set of `int K`. -/
def interiorPreimageOpens {B : Set K} (hB : IsOpen B) : Opens (interiorOpens (n := n) (M := K)) :=
  ⟨Subtype.val ⁻¹' B, hB.preimage continuous_subtype_val⟩

omit [T2Space K] in
/-- Restriction `H^k(K, B; ℝ) → H^k(int K, int K ∩ B; ℝ)` is bijective for an open neighbourhood
`B` of the boundary (excision), so the class `x` in
`pairing_relFundClass_eq_integral` exists and is unique. -/
theorem bijective_pullback_interiorIncl {B : Set K} (hB : IsOpen B)
    (hbd : (𝓡∂ (n + 1)).boundary K ⊆ B) (k : ℕ) :
    Function.Bijective (ssetRelativeCohomologyPullback (pairMap (interiorIncl (n := n) (K := K))
      (show MapsTo (interiorIncl (n := n) (K := K))
        ((interiorPreimageOpens n hB : Opens _) : Set _) B from fun _ h => h)) k) :=
  bijective_ssetRelativeCohomologyPullback_of_bijective _ k
    (bijective_homologyMap_interiorIncl _ B hB (eq_univ_of_forall fun y => by
      by_cases hy : y ∈ (𝓡∂ (n + 1)).boundary K
      · exact Or.inr (hbd hy)
      · exact Or.inl hy) rfl _ k)

end BoundaryIntegral

section BoundaryIntegralFour

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]

attribute [local instance] interiorOpensChartedSpace

local instance interiorOpens_isManifold4 :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
  DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞

local instance interiorOpens_sigmaCompact4 :
    SigmaCompactSpace (interiorOpens (n := 3) (M := K)) :=
  sigmaCompactSpace_opens (𝓡∂ 4) _

/-- **C2: integration against the relative fundamental class (dimension four).** Let `K` be a
compact oriented 4-manifold with boundary, `U = int K` with its induced orientation, `B ⊆ K` an
open neighbourhood of `∂K`, and `γ` a top form on `U` supported in a compact set `C` disjoint
from the closure of `U ∩ B`. If a relative class `x ∈ H⁴(K, B; ℝ)` restricts on `(U, U ∩ B)` to
the relative de Rham class of `(γ, 0)`, then its image in `H⁴(K, ∂K; ℝ)` evaluates on the real
relative fundamental class `[K, ∂K]` to `∫_U γ`. -/
theorem pairing_relFundClass_eq_integral (o : ManifoldOrientation (𝓡∂ 4) K 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
    {B : Set K} (hBo : IsOpen B) (hbd : (𝓡∂ 4).boundary K ⊆ B)
    (γ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) (3 + 1))
    {C : Set (interiorOpens (n := 3) (M := K))} (hC : IsCompact C)
    (hCB : Disjoint C (closure (Subtype.val ⁻¹' B))) (hγC : formTSupport γ ⊆ C)
    (x : ssetRelativeCohomology (pair (TopCat.of K) B) (3 + 1))
    (hx : ssetRelativeCohomologyPullback (pairMap (interiorIncl (n := 3) (K := K))
        (show MapsTo (interiorIncl (n := 3) (K := K))
          ((interiorPreimageOpens 3 hBo : Opens _) : Set _) B from fun _ h => h)) (3 + 1) x =
      relDeRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorPreimageOpens 3 hBo) (3 + 1)
        (topRelClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOrientation o)
          (interiorPreimageOpens 3 hBo) γ
          (fun _ hy hyB => Set.disjoint_left.mp hCB (hγC hy) (subset_closure hyB)))) :
    ssetRelativeKroneckerPairing (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (3 + 1)
        (ssetRelativeCohomologyPullback (pairMap (𝟙 (TopCat.of K))
          (show MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ 4).boundary K) B from fun _ h => hbd h)) (3 + 1) x)
        (realRelativeFundamentalClass (n := 3) o) =
      integralTopForm g (interiorOrientation o) γ := by
  classical
  have hcov (t : Set K) (ht : (𝓡∂ 4).boundary K ⊆ t) :
      ((interiorOpens (n := 3) (M := K) : Opens K) : Set K) ∪ t = univ :=
    eq_univ_of_forall fun y => by
      by_cases hy : y ∈ (𝓡∂ 4).boundary K
      · exact Or.inr (ht hy)
      · exact Or.inl hy
  have hbij := bijective_homologyMap_interiorIncl
    ((interiorPreimageOpens 3 hBo : Opens _) : Set _) B hBo (hcov B hbd) rfl
    (fun _ h => h) (3 + 1)
  obtain ⟨μ, hμ⟩ := hbij.2 (SSetPair.homologyMap (pairMap (𝟙 (TopCat.of K))
    (show MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ 4).boundary K) B from fun _ h => hbd h))
    (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (realRelativeFundamentalClass (n := 3) o))
  rw [ssetRelativeKroneckerPairing_pullback, ← hμ, ← ssetRelativeKroneckerPairing_pullback, hx]
  refine relDeRhamEquiv_pairing_eq_integral g (interiorOrientation o)
    (interiorPreimageOpens 3 hBo) μ ?_ γ hC hCB hγC _
  intro ψ _ h
  have hr := bumpRadius_lt 3
  have hr1 : bumpRadius 3 ≤ 1 := hr.le.trans (by norm_num)
  have hKc : IsClosed (ψ.toBoundary.ballImage (bumpRadius 3)) :=
    (ψ.toBoundary.isCompact_ballImage hr1).isClosed
  have hsubU : ψ.toBoundary.ballImage (bumpRadius 3) ⊆
      ((interiorOpens (n := 3) (M := K) : Opens K) : Set K) := by
    rw [OrientedBallParam.toBoundary_ballImage]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hT : (ψ.ballImage (bumpRadius 3))ᶜ =
      Subtype.val ⁻¹' (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ := by
    rw [OrientedBallParam.toBoundary_ballImage]
    ext y
    simp only [mem_compl_iff, mem_preimage, Subtype.val_injective.mem_set_image]
  have hf : MapsTo (interiorIncl (n := 3) (K := K)) (ψ.ballImage (bumpRadius 3))ᶜ
      (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ := by
    intro y hy
    rw [hT] at hy
    exact hy
  have hbt : MapsTo (𝟙 (TopCat.of K)) B (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ := by
    intro y hyB hyb
    obtain ⟨z, hz, rfl⟩ := (OrientedBallParam.toBoundary_ballImage ψ (bumpRadius 3)) ▸ hyb
    exact h hyB hz
  have hinj := (bijective_homologyMap_interiorIncl (ψ.ballImage (bumpRadius 3))ᶜ
    (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ hKc.isOpen_compl
    (hcov _ fun y hy hyb => hsubU hyb hy) hT hf (3 + 1)).1
  apply hinj
  rw [interiorIncl_ballClass ψ (bumpRadius 3) hr hf]
  have hU : MapsTo (𝟙 (TopCat.of (interiorOpens (n := 3) (M := K))))
      ((interiorPreimageOpens 3 hBo : Opens _) : Set _) (ψ.ballImage (bumpRadius 3))ᶜ :=
    fun _ hx => h hx
  have hUf : MapsTo (𝟙 (TopCat.of (interiorOpens (n := 3) (M := K))) ≫ interiorIncl)
      ((interiorPreimageOpens 3 hBo : Opens _) : Set _) (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ :=
    fun y hy => hf (h hy)
  have hIK : MapsTo (CategoryStruct.comp (interiorIncl (n := 3) (K := K)) (𝟙 (TopCat.of K)))
      ((interiorPreimageOpens 3 hBo : Opens _) : Set _) (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ :=
    fun y hy => hbt hy
  have hI : MapsTo (interiorIncl (n := 3) (K := K))
      ((interiorPreimageOpens 3 hBo : Opens _) : Set _) B := fun _ h => h
  have hbd' : MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ 4).boundary K) B := fun _ h => hbd h
  have hKK : MapsTo (𝟙 (TopCat.of K) ≫ 𝟙 (TopCat.of K)) ((𝓡∂ 4).boundary K)
      (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ := fun y hy => hbt (hbd hy)
  have hKbt : MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ 4).boundary K)
      (ψ.toBoundary.ballImage (bumpRadius 3))ᶜ := fun y hy => hbt (hbd hy)
  have e1 := pairHomologyMap_comp_apply _ _ hU hf hUf (3 + 1) μ
  have e2 := pairHomologyMap_comp_apply _ _ hI hbt hIK (3 + 1) μ
  have e3 := pairHomologyMap_comp_apply _ _ hbd' hbt hKK (3 + 1)
    (realRelativeFundamentalClass (n := 3) o)
  have c1 := congrArg (fun φ => SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) μ)
    (pairMap_congr (show 𝟙 (TopCat.of (interiorOpens (n := 3) (M := K))) ≫
      interiorIncl (n := 3) (K := K) =
      CategoryStruct.comp (interiorIncl (n := 3) (K := K)) (𝟙 (TopCat.of K)) by simp) hUf hIK)
  have c2 := congrArg (fun φ => SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)
      (realRelativeFundamentalClass (n := 3) o))
    (pairMap_congr (Category.id_comp (𝟙 (TopCat.of K))) hKK hKbt)
  have c3 := congrArg (fun z => SSetPair.homologyMap (pairMap (𝟙 (TopCat.of K)) hbt)
    (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) z) hμ
  refine e1.symm.trans (c1.trans (e2.trans (c3.trans (e3.symm.trans (c2.trans ?_)))))
  exact realRelativeFundamentalClass_ball_eq o ψ.toBoundary hr

end BoundaryIntegralFour

end IndexTheory.DeRham
