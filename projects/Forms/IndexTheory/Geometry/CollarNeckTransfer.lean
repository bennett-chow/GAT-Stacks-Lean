import IndexTheory.Geometry.CollarPullDirac
import IndexTheory.Geometry.CollarNeckVolume
import IndexTheory.Geometry.CollarHalfBoundary

/-!
# Moving weak heat identities from the collar to the manifold

A weak heat identity on a slab of the product collar transfers along an isometric neck to the
corresponding integral on the manifold.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section NeckTransfer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

omit [T2Space Y] [FiniteDimensional ℝ EM] in
private theorem tr_neckPush_eq_zero {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hw : NeckSupported c w) {x : M} (hx : x ∈ c.target → w (c.symm x) = 0) :
    neckPush c w x = 0 := by
  by_cases hxt : x ∈ c.target
  · have e := neckPush_apply_of_mem c hw ⟨x, hxt⟩
    rw [neckPull_apply] at e
    change neckPush c w x = _ at e
    rw [e]
    change (w (c.symm x)).compContinuousLinearMap _ = 0
    rw [hx hxt]
    ext v
    rfl
  · exact neckPush_apply_of_not_mem c hxt

omit [T2Space Y] in
/-- The pairing with a pushed tuple vanishes at `x` if the tuple vanishes at `c⁻¹ x`
(or `x` is off the neck). -/
theorem tupleInnerAt_neckPushT_eq_zero
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hΦ : TupleNeckSupportedIn c V Φ)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {x : M}
    (hx : x ∈ c.target → TupleVanishesOn Φ {c.symm x}) :
    tupleInnerAt g x (neckPushT c Φ) φ = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ
  have z := fun hxt : x ∈ c.target => hx hxt (c.symm x) rfl
  unfold tupleInnerAt neckPushT
  dsimp only
  rw [tr_neckPush_eq_zero h0.neckSupported fun hxt => (z hxt).1,
    tr_neckPush_eq_zero h1.neckSupported fun hxt => (z hxt).2.1,
    tr_neckPush_eq_zero h2.neckSupported fun hxt => (z hxt).2.2.1,
    tr_neckPush_eq_zero h3.neckSupported fun hxt => (z hxt).2.2.2.1,
    tr_neckPush_eq_zero h4.neckSupported fun hxt => (z hxt).2.2.2.2]
  simp only [metricExteriorInnerAt_zero_left, add_zero]

variable [SigmaCompactSpace Y] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **Transfer of a pairing from `K ⊆ M` to the collar.** Let `Φ` be a neck-supported tuple on
`Y × ℝ` and `A ⊆ W ⊆ V` (with `W` open in the neck source) a measurable set on which the cut-off
`χ` is `1`. If `c(A) ⊆ K` and `Φ` vanishes at every neck point of `K` outside `c(A)`, then
`∫_K ⟪push Φ, φ⟫ dvol_g = ∫_A ⟪Φ, χ c^*φ⟫ dvol_{h + ds²}`. -/
theorem setIntegral_tupleInnerAt_neckPushT (hc : IsometricNeckOn c h oY g o V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V) (hWs : (W : Set (Y × ℝ)) ⊆ c.source)
    {A : Set (Y × ℝ)} (hA : MeasurableSet A) (hAW : A ⊆ W) (hχA : ∀ p ∈ A, χ p = 1)
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hΦ : TupleNeckSupportedIn c V Φ)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' A ⊆ K)
    (hΦK : TupleVanishesOn Φ {p | p ∈ c.source ∧ c p ∈ K ∧ p ∉ A})
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    ∫ x in K, tupleInnerAt g x (neckPushT c Φ) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      ∫ p in A, tupleInnerAt (productMetric h) p Φ (collarPullT c χ hχ φ)
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK hAK ?_]
  · rw [setIntegral_neck_image c h g W hWs (fun p hp => hc.iso p (hWV hp)) hAW]
    refine setIntegral_congr_fun hA fun p hp => ?_
    exact (tupleInnerAt_collarPullT (hχ := hχ) hc hΦ φ (hWs (hAW hp)) (hWV (hAW hp))
      (hχA p hp)).symm
  · rintro x ⟨hxK, hxA⟩
    refine tupleInnerAt_neckPushT_eq_zero hΦ φ fun hxt => ?_
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    intro q hq
    rw [mem_singleton_iff] at hq
    subst hq
    refine hΦK _ ⟨c.toPartialEquiv.map_target hxt, by rw [hcx]; exact hxK, fun hpA => hxA ?_⟩
    exact ⟨_, hpA, hcx⟩


omit [SigmaCompactSpace Y] in
/-- Pairings only see the values at `p`. -/
theorem tupleInnerAt_congr_right_of_vanishes {p : Y × ℝ}
    {α β β' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hβ : TupleVanishesOn (β - β') {p}) :
    tupleInnerAt (productMetric h) p α β = tupleInnerAt (productMetric h) p α β' := by
  have key : ∀ {k : ℕ} (a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      (a - b) p = 0 → a p = b p := by
    intro k a b hab
    ext v
    have hv := congrArg (fun f => f v) hab
    change a p v + (-1 : ℝ) * b p v = (0 : ℝ) at hv
    linarith
  obtain ⟨e0, e1, e2, e3, e4⟩ := hβ p rfl
  unfold tupleInnerAt
  rw [key _ _ e0, key _ _ e1, key _ _ e2, key _ _ e3, key _ _ e4]

/-- **Transfer of a weak heat identity from a collar slab to `K ⊆ M`.** Let `Φ_τ` be a family of
neck-supported tuples on `Y × ℝ`, all vanishing at the neck points of `K` outside `c(A)`, where
`A ⊆ U` and the cut-off `χ` is `1` on the open set `U`. A weak heat identity on the slab `A`
against the pulled-back test `χ c^*φ` becomes the same identity on `K` against `φ`:
`d/dt ∫_K ⟪push Φ_τ, φ⟫ = -∫_K ⟪push Φ_t, D²φ⟫ - ∫_K ⟪push Ψ, φ⟫`. -/
theorem hasDerivAt_setIntegral_neckPushT (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {A : Set (Y × ℝ)} (hA : MeasurableSet A) (hAW : A ⊆ W) (hAU : A ⊆ U)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' A ⊆ K)
    {Φ : ℝ → DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hΦ : ∀ τ, TupleNeckSupportedIn c V (Φ τ))
    (hΦK : ∀ τ, TupleVanishesOn (Φ τ) {p | p ∈ c.source ∧ c p ∈ K ∧ p ∉ A})
    {Ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hΨ : TupleNeckSupportedIn c V Ψ)
    (hΨK : TupleVanishesOn Ψ {p | p ∈ c.source ∧ c p ∈ K ∧ p ∉ A})
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {t : ℝ}
    (hd : HasDerivAt (fun τ => ∫ p in A, tupleInnerAt (productMetric h) p (Φ τ)
        (collarPullT c χ hχ φ)
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))
      (-(∫ p in A, tupleInnerAt (productMetric h) p (Φ t)
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
              (collarPullT c χ hχ φ)))
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        ∫ p in A, tupleInnerAt (productMetric h) p Ψ (collarPullT c χ hχ φ)
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) t) :
    HasDerivAt (fun τ => ∫ x in K, tupleInnerAt g x (neckPushT c (Φ τ)) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (-(∫ x in K, tupleInnerAt g x (neckPushT c (Φ t))
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
        ∫ x in K, tupleInnerAt g x (neckPushT c Ψ) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t := by
  have hχA : ∀ p ∈ A, χ p = 1 := fun p hp => hχU p (hAU hp)
  have tr := fun (Θ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (hΘ : TupleNeckSupportedIn c V Θ)
      (hΘK : TupleVanishesOn Θ {p | p ∈ c.source ∧ c p ∈ K ∧ p ∉ A}) φ' =>
    setIntegral_tupleInnerAt_neckPushT (hχ := hχ) hc W hWV hWs hA hAW hχA hΘ hK hAK hΘK φ'
  have hDD := dirac_dirac_collarPullT_vanishesOn (hχ := hχ) hc hχV hU hUS hχU φ
  have e2 : ∫ p in A, tupleInnerAt (productMetric h) p (Φ t)
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            (collarPullT c χ hχ φ)))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      ∫ p in A, tupleInnerAt (productMetric h) p (Φ t)
        (collarPullT c χ hχ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
    setIntegral_congr_fun hA fun p hp => tupleInnerAt_congr_right_of_vanishes
      fun q hq => hDD q (by rw [mem_singleton_iff.mp hq]; exact hAU hp)
  rw [e2] at hd
  have hfun : (fun τ => ∫ x in K, tupleInnerAt g x (neckPushT c (Φ τ)) φ
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) = fun τ =>
      ∫ p in A, tupleInnerAt (productMetric h) p (Φ τ) (collarPullT c χ hχ φ)
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
    funext fun τ => tr (Φ τ) (hΦ τ) (hΦK τ) φ
  rw [hfun, tr (Φ t) (hΦ t) (hΦK t), tr Ψ hΨ hΨK]
  exact hd

end NeckTransfer

end Collar

end IndexTheory
