import IndexTheory.Geometry.CollarPull
import IndexTheory.Geometry.CollarHalfBoundary

/-!
# The collar pullback and the squared signature operator

The squared signature operator commutes with the cut-off collar pullback where the cutoff is one,
and the pointwise pairing is preserved between pushed-forward and pulled-back forms.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section CollarPullDirac3

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

/-- **`D` commutes with the cut-off collar pullback where the cutoff is `1`** (componentwise
at points of an open set `U` on which `χ = 1`). -/
theorem dirac_collarPullT_apply (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχ1 : ∀ p ∈ U, χ p = 1)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {p : Y × ℝ} (hp : p ∈ U) :
    TupleVanishesOn ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (collarPullT c χ hχ φ) - collarPullT c χ hχ ((signatureComplex4 g o).dirac φ)) {p} := by
  intro q hq
  rw [mem_singleton_iff] at hq
  subst hq
  have hd : ∀ {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k),
      DifferentialForm.exteriorDerivative (collarPull c χ hχ β) q =
        collarPull c χ hχ (DifferentialForm.exteriorDerivative β) q :=
    fun β => collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 β hp
  have e1 := collarPull_codifferentialOneForm_apply (hχ := hχ) hc hχV hU hUS hχ1 φ.2.1 hp
  have e2 := collarPull_codifferentialTwoForm_apply (hχ := hχ) hc hχV hU hUS hχ1 φ.2.2.1 hp
  have e3 := collarPull_codifferentialThreeForm_apply (hχ := hχ) hc hχV hU hUS hχ1 φ.2.2.2.1 hp
  have e4 := collarPull_codifferentialFourForm_apply (hχ := hχ) hc hχV hU hUS hχ1 φ.2.2.2.2 hp
  have hadd : ∀ {k : ℕ} (a b : DifferentialForm 𝓘(ℝ, EM) M k),
      collarPull c χ hχ (a + b) q = collarPull c χ hχ a q + collarPull c χ hχ b q := fun a b => by
    by_cases hq : q ∈ c.source
    · rw [collarPull_apply_of_mem c χ hχ _ hq, collarPull_apply_of_mem c χ hχ _ hq,
        collarPull_apply_of_mem c χ hχ _ hq, DifferentialForm.add_apply]
      ext v
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
      ring
    · exact absurd (hUS hp) hq
  have hz : ∀ {k : ℕ} (a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k), a q = b q →
      (a - b) q = 0 := fun a b hab => by
    rw [DifferentialForm.sub_apply, hab]
    refine ContinuousAlternatingMap.ext fun v => ?_
    change b q v + (-1 : ℝ) * b q v = 0
    ring
  simp only [signatureComplex4_dirac_apply, collarPullT, Prod.fst_sub, Prod.snd_sub]
  refine ⟨hz _ _ e1, hz _ _ ?_, hz _ _ ?_, hz _ _ ?_, hz _ _ (hd _)⟩
  · rw [DifferentialForm.add_apply, hd, e2, hadd]
  · rw [DifferentialForm.add_apply, hd, e3, hadd]
  · rw [DifferentialForm.add_apply, hd, e4, hadd]

end CollarPullDirac3

end Collar

namespace Collar

section CollarPullDirac4

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

omit [T2Space Y] in
private theorem cp_vanish_add {α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {U : Set (Y × ℝ)}
    (hα : TupleVanishesOn α U) (hβ : TupleVanishesOn β U) : TupleVanishesOn (α + β) U := by
  intro q hq
  obtain ⟨a0, a1, a2, a3, a4⟩ := hα q hq
  obtain ⟨b0, b1, b2, b3, b4⟩ := hβ q hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Prod.fst_add, DifferentialForm.add_apply, a0, b0, add_zero]
  · rw [Prod.snd_add, Prod.fst_add, DifferentialForm.add_apply, a1, b1, add_zero]
  · rw [Prod.snd_add, Prod.snd_add, Prod.fst_add, DifferentialForm.add_apply, a2, b2, add_zero]
  · rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.fst_add, DifferentialForm.add_apply, a3, b3,
      add_zero]
  · rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_add, DifferentialForm.add_apply, a4, b4,
      add_zero]

theorem dirac_collarPullT_vanishesOn (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχ1 : ∀ p ∈ U, χ p = 1)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    TupleVanishesOn ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (collarPullT c χ hχ φ) - collarPullT c χ hχ ((signatureComplex4 g o).dirac φ)) U :=
  fun q hq => dirac_collarPullT_apply hc hχV hU hUS hχ1 φ hq q rfl

/-- **`D²` commutes with the cut-off collar pullback on the open set where the cutoff is `1`.** -/
theorem dirac_dirac_collarPullT_vanishesOn (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hχ1 : ∀ p ∈ U, χ p = 1)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    TupleVanishesOn ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ)) -
      collarPullT c χ hχ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))) U := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  have h1 := (dirac_collarPullT_vanishesOn (hχ := hχ) hc hχV hU hUS hχ1 φ).dirac
    (productMetric h) (timeFirstOrientation h oY) hU
  have h2 := dirac_collarPullT_vanishesOn (hχ := hχ) hc hχV hU hUS hχ1
    ((signatureComplex4 g o).dirac φ)
  have h3 := cp_vanish_add h1 h2
  rw [map_sub] at h3
  have e : C.dirac (C.dirac (collarPullT c χ hχ φ)) -
      C.dirac (collarPullT c χ hχ ((signatureComplex4 g o).dirac φ)) +
      (C.dirac (collarPullT c χ hχ ((signatureComplex4 g o).dirac φ)) -
        collarPullT c χ hχ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))) =
      C.dirac (C.dirac (collarPullT c χ hχ φ)) -
        collarPullT c χ hχ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) := by
    abel
  rw [e] at h3
  exact h3

end CollarPullDirac4

end Collar

namespace Collar

section CollarPairing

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
/-- The value of a neck-supported form at `p` is recovered from its pushforward at `c p`. -/
theorem neckPush_comp_mfderiv {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hw : NeckSupported c w) {p : Y × ℝ} (hp : p ∈ c.source) :
    (neckPush c w (c p)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p) = w p := by
  have hx : c p ∈ c.target := c.toPartialEquiv.map_source hp
  have hσ : c.symm (c p) = p := c.toPartialEquiv.left_inv hp
  rw [neckPush_apply_of_mem c hw ⟨c p, hx⟩, neckPull_apply]
  ext v
  change (w (c.symm (c p))) (fun i => mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (c p)
    (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p (v i))) = w p v
  rw [hσ]
  congr 1
  funext i
  exact neck_mfderiv_symm_comp c hp (v i)

/-- **Pairings are preserved by push/pull along an isometric neck**: at `p` with `χ p = 1`,
`⟪Φ, χ c^*φ⟫_p = ⟪push Φ, φ⟫_{c p}`. -/
theorem tupleInnerAt_collarPullT (hc : IsometricNeckOn c h oY g o V)
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hΦ : TupleNeckSupportedIn c V Φ)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {p : Y × ℝ} (hpS : p ∈ c.source) (hpV : p ∈ V)
    (hχp : χ p = 1) :
    tupleInnerAt (productMetric h) p Φ (collarPullT c χ hχ φ) =
      tupleInnerAt g (c p) (neckPushT c Φ) φ := by
  set L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hpS).mfderivToContinuousLinearEquiv
    (by simp)
  have hL := hc.iso p hpV
  have key : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
      (β : DifferentialForm 𝓘(ℝ, EM) M k), NeckSupported c w →
      metricExteriorInnerAt (productMetric h) p (w p) (collarPull c χ hχ β p) =
        metricExteriorInnerAt g (c p) (neckPush c w (c p)) (β (c p)) := fun w β hw => by
    rw [← neckPush_comp_mfderiv hw hpS, collarPull_apply_of_mem c χ hχ β hpS, hχp, one_smul]
    exact metricExteriorInnerAt_comp_isometry' (n := 3) (productMetric h) g
      (timeFirstOrientation h oY) p (c p) L hL _ _
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ
  unfold tupleInnerAt collarPullT neckPushT
  dsimp only
  rw [key _ _ h0.neckSupported, key _ _ h1.neckSupported, key _ _ h2.neckSupported,
    key _ _ h3.neckSupported, key _ _ h4.neckSupported]

end CollarPairing

end Collar

end IndexTheory
