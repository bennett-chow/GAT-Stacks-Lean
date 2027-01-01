import IndexTheory.Geometry.CollarNeckPushDirac
import IndexTheory.DeRham.CompactSupportCutoff
import IndexTheory.Geometry.DiracPointwiseGreen

/-!
# Pulling test forms back to the collar

The cut-off pullback `χ · c^*β` of a form on the manifold to the product collar, commuting with
the Hodge stars where the neck is isometric and with `d` and the codifferentials where `χ = 1`,
and preserving the positive part of the signature complex.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Pulling test forms back to the collar (APS step A2.4, H4) -/

section CrossModelPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **Pointwise naturality of the exterior pairing** under a linear isometry `T_xM ≃ T_yN`
(different models allowed). -/
theorem metricExteriorInnerAt_comp_isometry' {n k : ℕ}
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    (oM : ManifoldOrientation I M (n + 1)) (x : M) (y : N)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace J y)
    (hL : ∀ v w, gN.inner y (L v) (L w) = gM.inner x v w)
    (α β : TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt gM x (α.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _))
        (β.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _)) =
      metricExteriorInnerAt gN y α β := by
  classical
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gM oM x (Nat.succ_pos n)
  let c := b.map L.toLinearEquiv
  have hc : ∀ i j, gN.inner y (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    change gN.inner y (L (b i)) (L (b j)) = _
    rw [hL]
    exact hb i j
  have h1 := factorial_mul_metricExteriorInnerAt gM x b hb
    (α.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _))
    (β.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _))
  have h2 := factorial_mul_metricExteriorInnerAt gN y c hc α β
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  apply mul_left_cancel₀ hk
  rw [h1, h2]
  rfl

end CrossModelPairing

namespace Collar

section CollarPull

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- The source of the neck as an open subset of `Y × ℝ`. -/
def neckSource : Opens (Y × ℝ) := ⟨c.source, c.open_source⟩

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem contMDiff_neckRestr :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ (fun q : neckSource c => c q) :=
  c.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun q => q.2

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem mfderiv_neckRestr (q : neckSource c) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (fun q : neckSource c => c q) q =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ) := by
  have h1 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ) :=
    (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds q.2)).mdifferentiableAt (by simp)
  have := h1.hasMFDerivAt.comp q
    (hasMFDerivAt_subtype_val (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (neckSource c) q)
  refine this.mfderiv.trans ?_
  ext v
  rfl

/-- Pullback of a form on `M` to the neck source. -/
def neckRestrPull {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (neckSource c) k :=
  DifferentialForm.pullback _ (contMDiff_neckRestr c) β

theorem neckRestrPull_apply {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) (q : neckSource c) :
    neckRestrPull c β q = (β (c q)).compContinuousLinearMap
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ)) := by
  unfold neckRestrPull
  rw [DifferentialForm.pullback_apply]
  congr 1
  exact mfderiv_neckRestr c q

/-- **The cut-off collar pullback** `χ · c^*β` of a form on `M`, extended by zero to `Y × ℝ`. -/
def collarPull (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
    {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k :=
  DeRham.cutoffForm _ (neckSource c) (neckRestrPull c β) χ hχ

theorem collarPull_apply_of_mem (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) {p : Y × ℝ}
    (hp : p ∈ c.source) :
    collarPull c χ hχ β p = χ p • (β (c p)).compContinuousLinearMap
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p) := by
  change χ p • DeRham.extendByZero _ (neckRestrPull c β) p = _
  rw [DeRham.extendByZero_of_mem _ _ (show p ∈ neckSource c from hp), neckRestrPull_apply]
  rfl

theorem collarPull_apply_of_eq_zero (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) {p : Y × ℝ}
    (hp : χ p = 0) : collarPull c χ hχ β p = 0 := by
  change χ p • DeRham.extendByZero _ (neckRestrPull c β) p = 0
  rw [hp, zero_smul]

end CollarPull

end Collar

namespace Collar

section CollarPullNatural

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)

/-- **Pointwise-natural operators commute with the cut-off collar pullback** where the neck is
an orientation-preserving isometry (on a set containing the support of the cutoff). -/
theorem collarPull_natural {k l : ℕ}
    (SN : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k →
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l)
    (SM : DifferentialForm 𝓘(ℝ, EM) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, EM) M l)
    (hnat : ∀ (p : Y × ℝ) (x : M)
      (L : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p ≃L[ℝ] TangentSpace 𝓘(ℝ, EM) x),
      (∀ v w, g.inner x (L v) (L w) = (productMetric h).inner p v w) →
      Orientation.map (Fin 4) L.toLinearEquiv ((timeFirstOrientation h oY).orientation p) =
        o.orientation x →
      ∀ α w, w p = (α x).compContinuousLinearMap L.toContinuousLinearMap →
        SN w p = (SM α x).compContinuousLinearMap L.toContinuousLinearMap)
    (hzN : ∀ w p, w p = 0 → SN w p = 0) {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (β : DifferentialForm 𝓘(ℝ, EM) M k) :
    collarPull c χ hχ (SM β) = SN (collarPull c χ hχ β) := by
  apply ContMDiffSection.ext
  intro p
  by_cases hp0 : χ p = 0
  · rw [collarPull_apply_of_eq_zero c χ hχ _ hp0,
      hzN _ p (collarPull_apply_of_eq_zero c χ hχ _ hp0)]
  · have hpt : p ∈ tsupport χ := subset_tsupport _ hp0
    have hpS : p ∈ c.source := hχ hpt
    have hpV : p ∈ V := hχV hpt
    let L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hpS).mfderivToContinuousLinearEquiv
      (by simp)
    have hw : collarPull c χ hχ β p = ((χ p • β) (c p)).compContinuousLinearMap L.toContinuousLinearMap := by
      rw [collarPull_apply_of_mem c χ hχ β hpS, DifferentialForm.smul_apply]
      rfl
    have key := hnat p (c p) L (hc.iso p hpV) (hc.orient p hpS hpV) (χ p • β) _ hw
    rw [key, collarPull_apply_of_mem c χ hχ (SM β) hpS, map_smul, DifferentialForm.smul_apply]
    rfl

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- `C ∘ val` on an open subset of the neck source has the derivative of `c`. -/
theorem mfderiv_restr_open (W : Opens (Y × ℝ)) (hW : (W : Set (Y × ℝ)) ⊆ c.source) (q : W) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (fun q : W => c q) q =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ) := by
  have h1 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ) :=
    (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hW q.2))).mdifferentiableAt (by simp)
  have := h1.hasMFDerivAt.comp q (hasMFDerivAt_subtype_val (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) W q)
  refine this.mfderiv.trans ?_
  ext v
  rfl

omit [T2Space Y] [FiniteDimensional ℝ EM] in
/-- **The cut-off collar pullback commutes with `d` where the cutoff is `1`.** -/
theorem collarPull_exteriorDerivative_apply {k : ℕ} {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχ1 : ∀ p ∈ U, χ p = 1) (β : DifferentialForm 𝓘(ℝ, EM) M k)
    {p : Y × ℝ} (hp : p ∈ U) :
    DifferentialForm.exteriorDerivative (collarPull c χ hχ β) p =
      collarPull c χ hχ (DifferentialForm.exteriorDerivative β) p := by
  let W : Opens (Y × ℝ) := ⟨U, hU⟩
  have hsm : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ (fun q : W => c q) :=
    c.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun q => hUS q.2
  have hres : DeRham.restrictOpens ((𝓡 3).prod 𝓘(ℝ, ℝ)) W k (collarPull c χ hχ β) =
      DifferentialForm.pullback (fun q : W => c q) hsm β := by
    apply ContMDiffSection.ext
    intro q
    rw [DeRham.restrictOpens_apply, collarPull_apply_of_mem c χ hχ β (hUS q.2), hχ1 q q.2,
      one_smul, DifferentialForm.pullback_apply, mfderiv_restr_open c W hUS q]
    rfl
  have h1 := DeRham.exteriorDerivative_restrictOpens ((𝓡 3).prod 𝓘(ℝ, ℝ)) W (collarPull c χ hχ β)
  rw [hres, ← DifferentialForm.exteriorDerivative_pullback] at h1
  have h2 := congrArg (fun γ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) W (k + 1) => γ ⟨p, hp⟩) h1
  simp only [DeRham.restrictOpens_apply, DifferentialForm.pullback_apply] at h2
  rw [← h2, collarPull_apply_of_mem c χ hχ _ (hUS hp), hχ1 p hp, one_smul,
    mfderiv_restr_open c W hUS ⟨p, hp⟩]
  rfl

end CollarPullNatural

end Collar

namespace Collar

section CollarPullDirac

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

theorem collarPull_hodgeStarZeroForm4 (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (β : DifferentialForm 𝓘(ℝ, EM) M 0) :
    collarPull c χ hχ (metricHodgeStarZeroForm4 g o β) =
      metricHodgeStarZeroForm4 (productMetric h) (timeFirstOrientation h oY) (collarPull c χ hχ β) :=
  collarPull_natural c h oY g o χ hχ _ (metricHodgeStarZeroForm4 g o)
    (fun _ _ L hL ho α w hw => metricHodgeStarZeroForm4_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarZeroForm4_apply_eq_zero _ _) hc hχV β

theorem collarPull_hodgeStarOneForm (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (β : DifferentialForm 𝓘(ℝ, EM) M 1) :
    collarPull c χ hχ (metricHodgeStarOneForm g o β) =
      metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY) (collarPull c χ hχ β) :=
  collarPull_natural c h oY g o χ hχ _ (metricHodgeStarOneForm g o).toLinearMap
    (fun _ _ L hL ho α w hw => metricHodgeStarOneForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarOneForm_apply_eq_zero _ _) hc hχV β

theorem collarPull_hodgeStarTwoForm (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (β : DifferentialForm 𝓘(ℝ, EM) M 2) :
    collarPull c χ hχ (metricHodgeStarTwoForm g o β) =
      metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) (collarPull c χ hχ β) :=
  collarPull_natural c h oY g o χ hχ _ (metricHodgeStarTwoForm g o).toLinearMap
    (fun _ _ L hL ho α w hw => metricHodgeStarTwoForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarTwoForm_apply_eq_zero _ _) hc hχV β

theorem collarPull_hodgeStarThreeForm (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (β : DifferentialForm 𝓘(ℝ, EM) M 3) :
    collarPull c χ hχ (metricHodgeStarThreeForm g o β) =
      metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) (collarPull c χ hχ β) :=
  collarPull_natural c h oY g o χ hχ _ (metricHodgeStarThreeForm g o).toLinearMap
    (fun _ _ L hL ho α w hw => metricHodgeStarThreeForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarThreeForm_apply_eq_zero _ _) hc hχV β

theorem collarPull_hodgeStarFourForm (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (β : DifferentialForm 𝓘(ℝ, EM) M 4) :
    collarPull c χ hχ (metricHodgeStarFourForm g o β) =
      metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h oY) (collarPull c χ hχ β) :=
  collarPull_natural c h oY g o χ hχ _ (metricHodgeStarFourForm g o)
    (fun _ _ L hL ho α w hw => metricHodgeStarFourForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarFourForm_apply_eq_zero _ _) hc hχV β

variable (c χ hχ) in
/-- Componentwise cut-off collar pullback of a form tuple on `M`. -/
def collarPullT (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  (collarPull c χ hχ φ.1, collarPull c χ hχ φ.2.1, collarPull c χ hχ φ.2.2.1,
    collarPull c χ hχ φ.2.2.2.1, collarPull c χ hχ φ.2.2.2.2)

omit [T2Space Y] [FiniteDimensional ℝ EM] in
private theorem cp_neg {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) :
    collarPull c χ hχ (-β) = -collarPull c χ hχ β := by
  apply ContMDiffSection.ext
  intro p
  by_cases hp : p ∈ c.source
  · rw [DifferentialForm.neg_apply, collarPull_apply_of_mem c χ hχ _ hp,
      collarPull_apply_of_mem c χ hχ _ hp, DifferentialForm.neg_apply]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul]
    ring
  · have h0 : χ p = 0 := by
      by_contra hne
      exact hp (hχ (subset_tsupport _ hne))
    rw [DifferentialForm.neg_apply, collarPull_apply_of_eq_zero c χ hχ _ h0,
      collarPull_apply_of_eq_zero c χ hχ _ h0, smul_zero]

/-- **The cut-off collar pullback maps `Ω⁺(M)` into `Ω⁺` of the product.** -/
theorem collarPullT_mem_plus (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hp : φ ∈ (signatureComplex4 g o).plus) :
    collarPullT c χ hχ φ ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus := by
  obtain ⟨a, b, e, f, k⟩ := φ
  rw [mem_signatureComplex4_plus] at hp ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show -metricHodgeStarFourForm _ _ (collarPull c χ hχ k) = collarPull c χ hχ a
    rw [← collarPull_hodgeStarFourForm hc hχV, ← cp_neg, h0]
  · show metricHodgeStarThreeForm _ _ (collarPull c χ hχ f) = collarPull c χ hχ b
    rw [← collarPull_hodgeStarThreeForm hc hχV, h1]
  · show metricHodgeStarTwoForm _ _ (collarPull c χ hχ e) = collarPull c χ hχ e
    rw [← collarPull_hodgeStarTwoForm hc hχV, h2]
  · show -metricHodgeStarOneForm _ _ (collarPull c χ hχ b) = collarPull c χ hχ f
    rw [← collarPull_hodgeStarOneForm hc hχV, ← cp_neg, h3]
  · show -metricHodgeStarZeroForm4 _ _ (collarPull c χ hχ a) = collarPull c χ hχ k
    rw [← collarPull_hodgeStarZeroForm4 hc hχV, ← cp_neg, h4]

end CollarPullDirac

end Collar

namespace Collar

section CollarPullDirac2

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
/-- A pointwise operator only sees values: equal values give equal images. -/
private theorem cp_pointwise {k l : ℕ}
    (S : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k →ₗ[ℝ]
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l)
    (hS : ∀ w p, w p = 0 → S w p = 0) {X Z : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {p : Y × ℝ} (hXZ : X p = Z p) : S X p = S Z p := by
  have h0 : (X - Z) p = 0 := by
    rw [DifferentialForm.sub_apply, hXZ]
    refine ContinuousAlternatingMap.ext fun v => ?_
    change Z p v + (-1 : ℝ) * Z p v = 0
    ring
  have h1 := hS _ p h0
  rw [map_sub, DifferentialForm.sub_apply] at h1
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h2 := congrArg (fun F => F v) h1
  change S X p v + (-1 : ℝ) * S Z p v = 0 at h2
  linarith

theorem collarPull_codifferentialOneForm_apply (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hχ1 : ∀ p ∈ U, χ p = 1) (β : DifferentialForm 𝓘(ℝ, EM) M 1) {p : Y × ℝ} (hp : p ∈ U) :
    metricCodifferentialOneForm (productMetric h) (timeFirstOrientation h oY)
        (collarPull c χ hχ β) p =
      collarPull c χ hχ (metricCodifferentialOneForm g o β) p := by
  rw [metricCodifferentialOneForm_apply, metricCodifferentialOneForm_apply, cp_neg,
    DifferentialForm.neg_apply, DifferentialForm.neg_apply, ← collarPull_hodgeStarOneForm hc hχV,
    collarPull_hodgeStarFourForm hc hχV]
  congr 1
  exact cp_pointwise _ (fun _ _ => metricHodgeStarFourForm_apply_eq_zero _ _)
    (collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 _ hp)

theorem collarPull_codifferentialTwoForm_apply (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hχ1 : ∀ p ∈ U, χ p = 1) (β : DifferentialForm 𝓘(ℝ, EM) M 2) {p : Y × ℝ} (hp : p ∈ U) :
    metricCodifferentialTwoForm (productMetric h) (timeFirstOrientation h oY)
        (collarPull c χ hχ β) p =
      collarPull c χ hχ (metricCodifferentialTwoForm g o β) p := by
  rw [metricCodifferentialTwoForm_apply, metricCodifferentialTwoForm_apply, cp_neg,
    DifferentialForm.neg_apply, DifferentialForm.neg_apply, ← collarPull_hodgeStarTwoForm hc hχV,
    collarPull_hodgeStarThreeForm hc hχV]
  congr 1
  exact cp_pointwise (metricHodgeStarThreeForm _ _).toLinearMap
    (fun _ _ => metricHodgeStarThreeForm_apply_eq_zero _ _)
    (collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 _ hp)

theorem collarPull_codifferentialThreeForm_apply (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hχ1 : ∀ p ∈ U, χ p = 1) (β : DifferentialForm 𝓘(ℝ, EM) M 3) {p : Y × ℝ} (hp : p ∈ U) :
    metricCodifferentialThreeForm (productMetric h) (timeFirstOrientation h oY)
        (collarPull c χ hχ β) p =
      collarPull c χ hχ (metricCodifferentialThreeForm g o β) p := by
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialThreeForm_apply, cp_neg,
    DifferentialForm.neg_apply, DifferentialForm.neg_apply, ← collarPull_hodgeStarThreeForm hc hχV,
    collarPull_hodgeStarTwoForm hc hχV]
  congr 1
  exact cp_pointwise (metricHodgeStarTwoForm _ _).toLinearMap
    (fun _ _ => metricHodgeStarTwoForm_apply_eq_zero _ _)
    (collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 _ hp)

theorem collarPull_codifferentialFourForm_apply (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hχ1 : ∀ p ∈ U, χ p = 1) (β : DifferentialForm 𝓘(ℝ, EM) M 4) {p : Y × ℝ} (hp : p ∈ U) :
    metricCodifferentialFourForm (productMetric h) (timeFirstOrientation h oY)
        (collarPull c χ hχ β) p =
      collarPull c χ hχ (metricCodifferentialFourForm g o β) p := by
  rw [metricCodifferentialFourForm_apply, metricCodifferentialFourForm_apply, cp_neg,
    DifferentialForm.neg_apply, DifferentialForm.neg_apply, ← collarPull_hodgeStarFourForm hc hχV,
    collarPull_hodgeStarOneForm hc hχV]
  congr 1
  exact cp_pointwise (metricHodgeStarOneForm _ _).toLinearMap
    (fun _ _ => metricHodgeStarOneForm_apply_eq_zero _ _)
    (collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 _ hp)

end CollarPullDirac2

end Collar

end IndexTheory
