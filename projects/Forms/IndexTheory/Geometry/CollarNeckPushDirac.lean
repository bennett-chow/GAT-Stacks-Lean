import IndexTheory.Geometry.CollarNeckPush

/-!
# Pushing forward commutes with the signature operator

Along a neck that is an orientation-preserving isometry from the product metric, pushforward of
collar forms commutes with all Hodge stars and codifferentials, hence with the signature
operator, and preserves the positive part of the signature complex.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section NeckPushDirac

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- `w` vanishes off a compact subset of `V ∩ c.source`. -/
def NeckSupportedIn (V : Set (Y × ℝ)) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) : Prop :=
  ∃ K : Set (Y × ℝ), IsCompact K ∧ K ⊆ c.source ∧ K ⊆ V ∧ ∀ p ∉ K, w p = 0

variable {c}

omit [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
theorem NeckSupportedIn.neckSupported {V : Set (Y × ℝ)} {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupportedIn c V w) :
    NeckSupported c w :=
  let ⟨K, hK, hKs, _, hwK⟩ := hw
  ⟨K, hK, hKs, hwK⟩

omit [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
theorem NeckSupportedIn.mem {V : Set (Y × ℝ)} {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupportedIn c V w) {p : Y × ℝ}
    (hp : w p ≠ 0) : p ∈ V := by
  obtain ⟨K, -, -, hKV, hwK⟩ := hw
  by_contra hpV
  exact hp (hwK p fun hpK => hpV (hKV hpK))

omit [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
theorem NeckSupportedIn.pointwise {V : Set (Y × ℝ)} {k l : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupportedIn c V w)
    (S : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k →
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l) (hS : ∀ p, w p = 0 → S w p = 0) :
    NeckSupportedIn c V (S w) :=
  let ⟨K, hK, hKs, hKV, hwK⟩ := hw
  ⟨K, hK, hKs, hKV, fun p hp => hS p (hwK p hp)⟩

omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
theorem NeckSupportedIn.exteriorDerivative {V : Set (Y × ℝ)} {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupportedIn c V w) :
    NeckSupportedIn c V (DifferentialForm.exteriorDerivative w) := by
  obtain ⟨K, hK, hKs, hKV, hwK⟩ := hw
  exact ⟨K, hK, hKs, hKV, fun p hp => exteriorDerivative_apply_eq_zero_of_isOpen
    hK.isClosed.isOpen_compl (fun z hz => hwK z hz) hp⟩

omit [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
theorem NeckSupportedIn.add {V : Set (Y × ℝ)} {k : ℕ}
    {a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (ha : NeckSupportedIn c V a)
    (hb : NeckSupportedIn c V b) : NeckSupportedIn c V (a + b) := by
  obtain ⟨K, hK, hKs, hKV, haK⟩ := ha
  obtain ⟨K', hK', hKs', hKV', hbK⟩ := hb
  refine ⟨K ∪ K', hK.union hK', union_subset hKs hKs', union_subset hKV hKV', fun p hp => ?_⟩
  rw [DifferentialForm.add_apply, haK p fun h => hp (Or.inl h), hbK p fun h => hp (Or.inr h),
    add_zero]

omit [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
theorem NeckSupportedIn.smul {V : Set (Y × ℝ)} {k : ℕ}
    {a : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (ha : NeckSupportedIn c V a) (r : ℝ) :
    NeckSupportedIn c V (r • a) :=
  ha.pointwise (fun w => r • w) fun p hp => by rw [DifferentialForm.smul_apply, hp, smul_zero]

omit [T2Space Y] [FiniteDimensional ℝ EM] in
theorem neckPush_add {V : Set (Y × ℝ)} {k : ℕ}
    {a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (ha : NeckSupportedIn c V a)
    (hb : NeckSupportedIn c V b) : neckPush c (a + b) = neckPush c a + neckPush c b := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.add_apply]
  by_cases hx : x ∈ c.target
  · rw [neckPush_apply_of_mem c (ha.add hb).neckSupported ⟨x, hx⟩,
      neckPush_apply_of_mem c ha.neckSupported ⟨x, hx⟩,
      neckPush_apply_of_mem c hb.neckSupported ⟨x, hx⟩, neckPull_apply, neckPull_apply,
      neckPull_apply, DifferentialForm.add_apply]
    ext v
    rfl
  · rw [neckPush_apply_of_not_mem c hx, neckPush_apply_of_not_mem c hx,
      neckPush_apply_of_not_mem c hx, add_zero]

omit [T2Space Y] [FiniteDimensional ℝ EM] in
theorem neckPush_smul {V : Set (Y × ℝ)} {k : ℕ}
    {a : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (ha : NeckSupportedIn c V a) (r : ℝ) :
    neckPush c (r • a) = r • neckPush c a := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.smul_apply]
  by_cases hx : x ∈ c.target
  · rw [neckPush_apply_of_mem c (ha.smul r).neckSupported ⟨x, hx⟩,
      neckPush_apply_of_mem c ha.neckSupported ⟨x, hx⟩, neckPull_apply, neckPull_apply,
      DifferentialForm.smul_apply]
    ext v
    rfl
  · rw [neckPush_apply_of_not_mem c hx, neckPush_apply_of_not_mem c hx, smul_zero]

omit [T2Space Y] [FiniteDimensional ℝ EM] in
theorem neckPush_neg {V : Set (Y × ℝ)} {k : ℕ}
    {a : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (ha : NeckSupportedIn c V a) :
    neckPush c (-a) = -neckPush c a := by
  rw [← neg_one_smul ℝ a, neckPush_smul ha, neg_one_smul]

end NeckPushDirac

end Collar

namespace Collar

section NeckPushDirac2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {V : Set (Y × ℝ)}

/-- The neck is an orientation-preserving isometry from `h + dt²` to `g` on `V`
(the product-metric hypothesis of the APS theorem, B08 contract). -/
structure IsometricNeckOn (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
    (V : Set (Y × ℝ)) : Prop where
  iso : ∀ p ∈ V, ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
    g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v)
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p w) = (productMetric h).inner p v w
  orient : ∀ p (hp : p ∈ c.source), p ∈ V →
    Orientation.map (Fin 4) ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞
      hp).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      ((timeFirstOrientation h oY).orientation p) = o.orientation (c p)

theorem neckPush_hodgeStarZeroForm4 (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0} (hw : NeckSupportedIn c V w) :
    neckPush c (metricHodgeStarZeroForm4 (productMetric h) (timeFirstOrientation h oY) w) =
      metricHodgeStarZeroForm4 g o (neckPush c w) :=
  neckPush_natural c h oY g o _ _
    (fun _ _ L hL ho α w hw => metricHodgeStarZeroForm4_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarZeroForm4_apply_eq_zero g o)
    (fun _ _ => metricHodgeStarZeroForm4_apply_eq_zero _ _) hc.iso hc.orient hw.neckSupported
    fun _ => hw.mem

theorem neckPush_hodgeStarOneForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1} (hw : NeckSupportedIn c V w) :
    neckPush c (metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricHodgeStarOneForm g o (neckPush c w) :=
  neckPush_natural c h oY g o _ _
    (fun _ _ L hL ho α w hw => metricHodgeStarOneForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarOneForm_apply_eq_zero g o)
    (fun _ _ => metricHodgeStarOneForm_apply_eq_zero _ _) hc.iso hc.orient hw.neckSupported
    fun _ => hw.mem

theorem neckPush_hodgeStarTwoForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2} (hw : NeckSupportedIn c V w) :
    neckPush c (metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricHodgeStarTwoForm g o (neckPush c w) :=
  neckPush_natural c h oY g o _ _
    (fun _ _ L hL ho α w hw => metricHodgeStarTwoForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarTwoForm_apply_eq_zero g o)
    (fun _ _ => metricHodgeStarTwoForm_apply_eq_zero _ _) hc.iso hc.orient hw.neckSupported
    fun _ => hw.mem

theorem neckPush_hodgeStarThreeForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3} (hw : NeckSupportedIn c V w) :
    neckPush c (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricHodgeStarThreeForm g o (neckPush c w) :=
  neckPush_natural c h oY g o _ _
    (fun _ _ L hL ho α w hw => metricHodgeStarThreeForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarThreeForm_apply_eq_zero g o)
    (fun _ _ => metricHodgeStarThreeForm_apply_eq_zero _ _) hc.iso hc.orient hw.neckSupported
    fun _ => hw.mem

theorem neckPush_hodgeStarFourForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hw : NeckSupportedIn c V w) :
    neckPush c (metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricHodgeStarFourForm g o (neckPush c w) :=
  neckPush_natural c h oY g o _ _
    (fun _ _ L hL ho α w hw => metricHodgeStarFourForm_naturalAt g _ o _ L hL ho α w hw)
    (fun _ _ => metricHodgeStarFourForm_apply_eq_zero g o)
    (fun _ _ => metricHodgeStarFourForm_apply_eq_zero _ _) hc.iso hc.orient hw.neckSupported
    fun _ => hw.mem

theorem neckPush_codifferentialOneForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1} (hw : NeckSupportedIn c V w) :
    neckPush c (metricCodifferentialOneForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricCodifferentialOneForm g o (neckPush c w) := by
  have h1 := hw.pointwise _ fun p hp => metricHodgeStarOneForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have h2 := h1.exteriorDerivative
  have h3 := h2.pointwise _ fun p hp => metricHodgeStarFourForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  rw [metricCodifferentialOneForm_apply, metricCodifferentialOneForm_apply, neckPush_neg h3,
    neckPush_hodgeStarFourForm hc h2, neckPush_exteriorDerivative c h1.neckSupported,
    neckPush_hodgeStarOneForm hc hw]

theorem neckPush_codifferentialTwoForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2} (hw : NeckSupportedIn c V w) :
    neckPush c (metricCodifferentialTwoForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricCodifferentialTwoForm g o (neckPush c w) := by
  have h1 := hw.pointwise _ fun p hp => metricHodgeStarTwoForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have h2 := h1.exteriorDerivative
  have h3 := h2.pointwise _ fun p hp => metricHodgeStarThreeForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  rw [metricCodifferentialTwoForm_apply, metricCodifferentialTwoForm_apply, neckPush_neg h3,
    neckPush_hodgeStarThreeForm hc h2, neckPush_exteriorDerivative c h1.neckSupported,
    neckPush_hodgeStarTwoForm hc hw]

theorem neckPush_codifferentialThreeForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3} (hw : NeckSupportedIn c V w) :
    neckPush c (metricCodifferentialThreeForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricCodifferentialThreeForm g o (neckPush c w) := by
  have h1 := hw.pointwise _ fun p hp => metricHodgeStarThreeForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have h2 := h1.exteriorDerivative
  have h3 := h2.pointwise _ fun p hp => metricHodgeStarTwoForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialThreeForm_apply, neckPush_neg h3,
    neckPush_hodgeStarTwoForm hc h2, neckPush_exteriorDerivative c h1.neckSupported,
    neckPush_hodgeStarThreeForm hc hw]

theorem neckPush_codifferentialFourForm (hc : IsometricNeckOn c h oY g o V)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hw : NeckSupportedIn c V w) :
    neckPush c (metricCodifferentialFourForm (productMetric h) (timeFirstOrientation h oY) w) =
      metricCodifferentialFourForm g o (neckPush c w) := by
  have h1 := hw.pointwise _ fun p hp => metricHodgeStarFourForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have h2 := h1.exteriorDerivative
  have h3 := h2.pointwise _ fun p hp => metricHodgeStarOneForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  rw [metricCodifferentialFourForm_apply, metricCodifferentialFourForm_apply, neckPush_neg h3,
    neckPush_hodgeStarOneForm hc h2, neckPush_exteriorDerivative c h1.neckSupported,
    neckPush_hodgeStarFourForm hc hw]

variable (c) in
/-- Componentwise neck pushforward of a form tuple `(φ₀, …, φ₄)`. -/
def neckPushT (φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :
    DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4 :=
  (neckPush c φ.1, neckPush c φ.2.1, neckPush c φ.2.2.1, neckPush c φ.2.2.2.1, neckPush c φ.2.2.2.2)

variable (c) in
/-- Every component of the tuple vanishes off a compact subset of `V ∩ c.source`. -/
def TupleNeckSupportedIn (V : Set (Y × ℝ))
    (φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) : Prop :=
  NeckSupportedIn c V φ.1 ∧ NeckSupportedIn c V φ.2.1 ∧ NeckSupportedIn c V φ.2.2.1 ∧
    NeckSupportedIn c V φ.2.2.2.1 ∧ NeckSupportedIn c V φ.2.2.2.2

/-- **The neck pushforward intertwines the signature operators** `D = d + δ`. -/
theorem neckPushT_dirac (hc : IsometricNeckOn c h oY g o V)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hφ : TupleNeckSupportedIn c V φ) :
    neckPushT c ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ) =
      (signatureComplex4 g o).dirac (neckPushT c φ) := by
  obtain ⟨a, b, e, f, k⟩ := φ
  obtain ⟨ha, hb, he, hf, hk⟩ := hφ
  have sb := hb.pointwise _ fun p hp => metricHodgeStarOneForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have se := he.pointwise _ fun p hp => metricHodgeStarTwoForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have sf := hf.pointwise _ fun p hp => metricHodgeStarThreeForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have sk := hk.pointwise _ fun p hp => metricHodgeStarFourForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have ce : NeckSupportedIn c V
      (metricCodifferentialTwoForm (productMetric h) (timeFirstOrientation h oY) e) := by
    have H := (se.exteriorDerivative.pointwise _ fun p hp => metricHodgeStarThreeForm_apply_eq_zero
      (productMetric h) (timeFirstOrientation h oY) hp).smul (-1)
    rwa [neg_one_smul, ← metricCodifferentialTwoForm_apply] at H
  have cf : NeckSupportedIn c V
      (metricCodifferentialThreeForm (productMetric h) (timeFirstOrientation h oY) f) := by
    have H := (sf.exteriorDerivative.pointwise _ fun p hp => metricHodgeStarTwoForm_apply_eq_zero
      (productMetric h) (timeFirstOrientation h oY) hp).smul (-1)
    rwa [neg_one_smul, ← metricCodifferentialThreeForm_apply] at H
  have ck : NeckSupportedIn c V
      (metricCodifferentialFourForm (productMetric h) (timeFirstOrientation h oY) k) := by
    have H := (sk.exteriorDerivative.pointwise _ fun p hp => metricHodgeStarOneForm_apply_eq_zero
      (productMetric h) (timeFirstOrientation h oY) hp).smul (-1)
    rwa [neg_one_smul, ← metricCodifferentialFourForm_apply] at H
  simp only [neckPushT, signatureComplex4_dirac_apply]
  rw [neckPush_codifferentialOneForm hc hb,
    neckPush_add ha.exteriorDerivative ce, neckPush_exteriorDerivative c ha.neckSupported,
    neckPush_codifferentialTwoForm hc he,
    neckPush_add hb.exteriorDerivative cf, neckPush_exteriorDerivative c hb.neckSupported,
    neckPush_codifferentialThreeForm hc hf,
    neckPush_add he.exteriorDerivative ck, neckPush_exteriorDerivative c he.neckSupported,
    neckPush_codifferentialFourForm hc hk, neckPush_exteriorDerivative c hf.neckSupported]

/-- The neck pushforward intertwines the involutions `τ`, hence maps `Ω⁺` to `Ω⁺`. -/
theorem neckPushT_mem_plus (hc : IsometricNeckOn c h oY g o V)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} (hφ : TupleNeckSupportedIn c V φ)
    (hp : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) :
    neckPushT c φ ∈ (signatureComplex4 g o).plus := by
  obtain ⟨a, b, e, f, k⟩ := φ
  obtain ⟨ha, hb, he, hf, hk⟩ := hφ
  rw [mem_signatureComplex4_plus] at hp ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  have sk := hk.pointwise _ fun p hp => metricHodgeStarFourForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have sb := hb.pointwise _ fun p hp => metricHodgeStarOneForm_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  have sa := ha.pointwise _ fun p hp => metricHodgeStarZeroForm4_apply_eq_zero (productMetric h)
    (timeFirstOrientation h oY) hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show -metricHodgeStarFourForm g o (neckPush c k) = neckPush c a
    rw [← neckPush_hodgeStarFourForm hc hk, ← neckPush_neg sk, h0]
  · show metricHodgeStarThreeForm g o (neckPush c f) = neckPush c b
    rw [← neckPush_hodgeStarThreeForm hc hf, h1]
  · show metricHodgeStarTwoForm g o (neckPush c e) = neckPush c e
    rw [← neckPush_hodgeStarTwoForm hc he, h2]
  · show -metricHodgeStarOneForm g o (neckPush c b) = neckPush c f
    rw [← neckPush_hodgeStarOneForm hc hb, ← neckPush_neg sb, h3]
  · show -metricHodgeStarZeroForm4 g o (neckPush c a) = neckPush c k
    rw [← neckPush_hodgeStarZeroForm4 hc ha, ← neckPush_neg sa, h4]

end NeckPushDirac2

end Collar

end IndexTheory
