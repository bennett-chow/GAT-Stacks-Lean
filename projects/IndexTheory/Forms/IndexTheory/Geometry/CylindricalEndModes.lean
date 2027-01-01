import IndexTheory.Geometry.CylindricalEndTransport
import IndexTheory.Geometry.CollarDiracSquare
import IndexTheory.Geometry.HalfCylinderTwoForms
import IndexTheory.Geometry.APSHalfCylinderSolutions

/-!
# Mode decay on a cylindrical end

For `ψ ∈ Ω⁻` on a manifold `U` with a cylindrical end and `Dψ = 0`, the slices of `ψ` along the end
solve `(∂_u + B) f = 0` mode by mode (no series convergence is used: each coefficient is
differentiated under the `L²(Y)` pairing, and `B` is symmetric):

* `hasDerivAt_metricFormL2Inner_slice`: `L²(Y)` pairings of slices are differentiable in `u`.
* `isHalfCylinderSolution_of_slices` / `_of_oddSlices`: from the slice equation
  `∂_u X = -B X` to the mode equation `a_λ' = -λ a_λ` (odd forms via `S = evenOddStar`).
* `minus_slices_deriv_eq` / `minus_oddSlices_deriv_eq`: the collar equations for `Ω⁻` with
  `Dψ = 0` (OSO's `collar_dirac_minus_*`).
* `CylindricalEnd.modeSolution_minus`, `CylindricalEnd.modeSolution_minus_odd`: the even and odd
  slices `(a₀, a₂)(u + 1)`, `S⁻¹(a₁, -a₃)(u + 1)` are B05 half-cylinder solutions, so
  `a_λ(u) = e^{-λu} a_λ(0)`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

section SliceL2Deriv

open Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
/-- Slices are differentiable in `t` as alternating maps, with the derivative read off
pointwise. -/
theorem hasDerivAt_slice_of_apply {k : ℕ}
    (w w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) (t : ℝ)
    (hw : ∀ u : Fin k → TangentSpace (𝓡 3) y,
      HasDerivAt (fun s => slice s w y u) (slice t w' y u) t) :
    HasDerivAt (fun r => (slice r w y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ))
      (slice t w' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) t := by
  have hd := (differentiableAt_slice w y t).hasDerivAt
  convert hd using 1
  ext u
  have h2 := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ u).hasFDerivAt.comp_hasDerivAt
    t hd
  exact (hw u).unique h2

variable [CompactSpace Y]

/-- **`L²` pairings of slices are differentiable** in `t`, with the derivative computed from the
pointwise derivative of the slices. -/
theorem hasDerivAt_metricFormL2Inner_slice (h : SmoothRiemannianMetric (𝓡 3) Y) {k : ℕ}
    (ξ : DifferentialForm (𝓡 3) Y k) (w w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
    {J : Set ℝ} (hJ : IsOpen J)
    (hd : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ))
      (slice s w' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) s)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => metricFormL2Inner h ξ (slice r w)) (metricFormL2Inner h ξ (slice t w'))
      t := by
  have hA := Analysis.hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn h (fun r => slice r w)
    (fun r => slice r w') hJ (contMDiff_sliceFamily w').contMDiffOn hd ht
  have hL := (hasDerivAt_const t (Analysis.smoothFormToAlternatingL2 h k ξ)).inner ℝ hA
  simp only [inner_zero_left, add_zero] at hL
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have e : ∀ β : DifferentialForm (𝓡 3) Y k, metricFormL2Inner h ξ β =
      (k.factorial : ℝ)⁻¹ * inner ℝ (Analysis.smoothFormToAlternatingL2 h k ξ)
        (Analysis.smoothFormToAlternatingL2 h k β) := by
    intro β
    rw [Analysis.smoothFormToAlternatingL2_inner]
    field_simp
  simp only [e]
  exact hL.const_mul _

omit [CompactSpace Y] [T2Space Y] in
/-- A slice of the normal part of a form vanishing at `(y, t)` vanishes at `y`. -/
theorem slice_normal_apply_eq_zero {k : ℕ}
    {X : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)} {y : Y} {t : ℝ}
    (hX : X ((y, t) : Y × ℝ) = 0) : slice t (normal X) y = 0 := by
  ext u
  rw [slice_apply_apply, normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [hX]
  rfl

omit [CompactSpace Y] [T2Space Y] in
theorem slice_normal_eq_zero {k : ℕ}
    {X : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)} {t : ℝ}
    (hX : ∀ y : Y, X ((y, t) : Y × ℝ) = 0) : slice t (normal X) = 0 := by
  ext y : 1
  exact slice_normal_apply_eq_zero (hX y)

end SliceL2Deriv

section EndModes

open Collar SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private theorem modes_inner_basis_B (i : evenSigIdx h oY)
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

omit [CompactSpace Y] in
private theorem modes_eq_zero_of (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {p : Y × ℝ}
    (h1 : C.PullAt w α p) (hα : α = 0) : w p = 0 := by
  rw [hα] at h1
  exact h1.eq_zero C

/-- The even slices `(a₀, a₂)(u) = ((e^*ψ₀)|_u, (e^*ψ₂)|_u)` of a form on `U` along the end. -/
def CylindricalEnd.evenSlices (C : CylindricalEnd U Y g o h oY)
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (u : ℝ) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2 :=
  (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1),
    slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))

omit [CompactSpace Y] in
private theorem modes_slice_congr (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {s : ℝ}
    (hw : ∀ y : Y, C.PullAt w α (y, s)) :
    slice s (DifferentialForm.pullback C.toFun C.contMDiff α) = slice s w := by
  ext y u
  rw [slice_apply_apply, slice_apply_apply, (C.pullAt_pullback α (y, s)), ← hw y]

/-- **Mode equation from the slice equation** (product half-cylinder, generic): if the slices of
`(w₀, w₂)` have `t`-derivative `(w₀', w₂')|_t` and `(w₀', w₂')|_t = -B_ev (w₀, w₂)|_t` for `t > 0`,
then the shifted even slices solve `(∂_u + B_ev) f = 0` mode by mode. -/
theorem isHalfCylinderSolution_of_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w₀ w₀' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (w₂ w₂' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2)
    (hd0 : ∀ s, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₀ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ))
      (slice s w₀' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) s)
    (hd2 : ∀ s, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₂ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ))
      (slice s w₂' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) s)
    (hB : ∀ s : ℝ, 0 < s → (slice s w₀', slice s w₂') =
      -evenSignatureOperator3 h oY (slice s w₀, slice s w₂)) :
    IsHalfCylinderSolution (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (fun u => evenFormToL2 h (slice (u + 1) w₀, slice (u + 1) w₂)) := by
  intro i u hu
  have hu1 : (0 : ℝ) < u + 1 := by linarith [show (0 : ℝ) ≤ u from hu]
  have hbasis : evenSigBasis h oY i = evenFormToL2 h (evenSigForm h oY i) :=
    ((evenSigEigenvalue_spec h oY).1 i).symm
  have hfun : (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h (slice (r + 1) w₀, slice (r + 1) w₂))) = fun r =>
        metricFormL2Inner h (evenSigForm h oY i).1 (slice (r + 1) w₀) +
          metricFormL2Inner h (evenSigForm h oY i).2 (slice (r + 1) w₂) := by
    funext r
    rw [hbasis, inner_evenFormToL2]
  have hJ : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have e0 := (hasDerivAt_metricFormL2Inner_slice h (evenSigForm h oY i).1 w₀ w₀' hJ
    (fun s _ y => hd0 s y) (show u + 1 ∈ Set.Ioi (0 : ℝ) from hu1)).comp u
    ((hasDerivAt_id u).add_const 1)
  have e2 := (hasDerivAt_metricFormL2Inner_slice h (evenSigForm h oY i).2 w₂ w₂' hJ
    (fun s _ y => hd2 s y) (show u + 1 ∈ Set.Ioi (0 : ℝ) from hu1)).comp u
    ((hasDerivAt_id u).add_const 1)
  have hsum : HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h (slice (r + 1) w₀, slice (r + 1) w₂)))
      (metricFormL2Inner h (evenSigForm h oY i).1 (slice (u + 1) w₀') * 1 +
        metricFormL2Inner h (evenSigForm h oY i).2 (slice (u + 1) w₂') * 1) u := by
    refine (e0.add e2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    exact congrFun hfun r
  have hBu := hB (u + 1) hu1
  have e1 : slice (u + 1) w₀' = (-evenSignatureOperator3 h oY (slice (u + 1) w₀,
      slice (u + 1) w₂)).1 := congrArg Prod.fst hBu
  have e3 : slice (u + 1) w₂' = (-evenSignatureOperator3 h oY (slice (u + 1) w₀,
      slice (u + 1) w₂)).2 := congrArg Prod.snd hBu
  have r2 := modes_inner_basis_B i (slice (u + 1) w₀, slice (u + 1) w₂)
  have r3 : inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
      (evenSignatureOperator3 h oY (slice (u + 1) w₀, slice (u + 1) w₂))) =
      metricFormL2Inner h (evenSigForm h oY i).1 (evenSignatureOperator3 h oY
        (slice (u + 1) w₀, slice (u + 1) w₂)).1 + metricFormL2Inner h (evenSigForm h oY i).2
          (evenSignatureOperator3 h oY (slice (u + 1) w₀, slice (u + 1) w₂)).2 := by
    rw [hbasis, inner_evenFormToL2]
  have hneg : ∀ {k : ℕ} (a b : DifferentialForm (𝓡 3) Y k),
      metricFormL2Inner h a (-b) = -metricFormL2Inner h a b := by
    intro k a b
    rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, metricFormL2Inner_smul_right]
    ring
  rw [e1, e3, Prod.fst_neg, Prod.snd_neg, hneg, hneg] at hsum
  refine hsum.hasDerivWithinAt.congr_deriv ?_
  linarith [r2, r3]

omit [CompactSpace Y] in
/-- **The collar equation for `Ω⁻` with `Dψ = 0` near a slice**: the `t`-derivative of the even slices
is `-B_ev` of them. -/
theorem minus_slices_deriv_eq (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hmem : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus) (s : ℝ)
    (hz : ∀ y : Y,
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.1 (y, s) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.1 (y, s)
        = 0) :
    (slice s (normal (DifferentialForm.exteriorDerivative ψ.1)),
      slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ.2.2.1))) =
      -evenSignatureOperator3 h oY (slice s ψ.1, slice s ψ.2.2.1) := by
  refine Prod.ext ?_ ?_
  · ext y u
    have hu : u = ![] := funext fun i => Fin.elim0 i
    rw [hu]
    have h1 := collar_dirac_minus_zero h oY hmem y s
    rw [slice_normal_apply_eq_zero (hz y).1] at h1
    have h3 := (hasDerivAt_slice_zero ψ.1 y s).unique h1
    rw [h3]
    show _ = (-(evenSignatureOperator3 h oY (slice s ψ.1, slice s ψ.2.2.1)).1) y ![]
    rw [DifferentialForm.neg_apply]
    simp
  · ext y u
    have h1 := collar_dirac_minus_two h oY hmem y s u
    rw [slice_normal_apply_eq_zero (hz y).2] at h1
    have h2 : HasDerivAt (fun r => slice r ψ.2.2.1 y u)
        (slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.1) +
          DifferentialForm.exteriorDerivative (normal ψ.2.2.1)) y u) s := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ.2.2.1 y s u
    have h3 := h2.unique h1
    show slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.1) +
      DifferentialForm.exteriorDerivative (normal ψ.2.2.1)) y u = _
    rw [h3]
    show _ = (-(evenSignatureOperator3 h oY (slice s ψ.1, slice s ψ.2.2.1)).2) y u
    rw [DifferentialForm.neg_apply]
    simp

/-- **Mode decay on the end (even part of `Ω⁻`).** If `ψ ∈ Ω⁻(U)` and `Dψ = 0`, then the even slices
of `ψ` along the end, shifted by one, solve `(∂_u + B_ev) f = 0` mode by mode: every coefficient
`a_λ(u) = ⟨ξ_λ, (a₀, a₂)(u + 1)⟩` satisfies `a_λ' = -λ a_λ`, so `a_λ(u) = e^{-λu} a_λ(0)`. -/
theorem CylindricalEnd.modeSolution_minus (C : CylindricalEnd U Y g o h oY)
    {ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) (hD : (signatureComplex4 g o).dirac ψ = 0) :
    IsHalfCylinderSolution (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (fun u => evenFormToL2 h (C.evenSlices ψ (u + 1))) := by
  obtain ⟨ψ', hmem, hpull, hDp⟩ := C.exists_minus_model hψ
  have hD1 : ((signatureComplex4 g o).dirac ψ).2.1 = 0 := congrArg (fun φ => φ.2.1) hD
  have hD3 : ((signatureComplex4 g o).dirac ψ).2.2.2.1 = 0 := congrArg (fun φ => φ.2.2.2.1) hD
  have hsol := isHalfCylinderSolution_of_slices h oY ψ'.1
    (normal (DifferentialForm.exteriorDerivative ψ'.1)) ψ'.2.2.1
    (normal (DifferentialForm.exteriorDerivative ψ'.2.2.1) +
      DifferentialForm.exteriorDerivative (normal ψ'.2.2.1))
    (fun s y => hasDerivAt_slice_of_apply _ _ y s fun u => by
      have hu : u = ![] := funext fun i => Fin.elim0 i
      rw [hu]
      exact hasDerivAt_slice_zero ψ'.1 y s)
    (fun s y => hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ'.2.2.1 y s u)
    (fun s hs => minus_slices_deriv_eq h oY hmem s fun y =>
      ⟨modes_eq_zero_of C (hDp (y, s) hs).2.1 hD1, modes_eq_zero_of C (hDp (y, s) hs).2.2.2.1 hD3⟩)
  have heq : ∀ u : ℝ, 0 ≤ u → C.evenSlices ψ (u + 1) = (slice (u + 1) ψ'.1, slice (u + 1) ψ'.2.2.1) :=
    fun u hu => Prod.ext (modes_slice_congr C fun y => (hpull (y, u + 1) (by linarith)).1)
      (modes_slice_congr C fun y => (hpull (y, u + 1) (by linarith)).2.2.1)
  intro i u hu
  have hu' : (0 : ℝ) ≤ u := hu
  refine ((hsol i u hu).congr (fun s hs => ?_) ?_).congr_deriv ?_
  · show inner ℝ _ (evenFormToL2 h (C.evenSlices ψ (s + 1))) = _
    rw [heq s hs]
  · show inner ℝ _ (evenFormToL2 h (C.evenSlices ψ (u + 1))) = _
    rw [heq u hu']
  · show -evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (slice (u + 1) ψ'.1, slice (u + 1) ψ'.2.2.1)) =
      -evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (C.evenSlices ψ (u + 1)))
    rw [heq u hu']

private theorem modes_star_iso (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (X : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    metricFormL2Inner h ξ.1 ((evenOddStar h oY).symm X).1 +
        metricFormL2Inner h ξ.2 ((evenOddStar h oY).symm X).2 =
      metricFormL2Inner h (evenOddStar h oY ξ).1 X.1 +
        metricFormL2Inner h (evenOddStar h oY ξ).2 X.2 := by
  obtain ⟨β, γ⟩ := X
  obtain ⟨a, c⟩ := ξ
  rw [evenOddStar_symm_apply, evenOddStar_apply]
  simp only
  have h1 : metricFormL2Inner h a (metricHodgeStar3Three h oY γ) =
      metricFormL2Inner h (metricHodgeStar3Zero h oY a) γ := by
    conv_rhs => rw [← metricHodgeStar3Zero_three h oY γ]
    simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Zero]
  have h2 : metricFormL2Inner h c (metricHodgeStar3One h oY β) =
      metricFormL2Inner h (metricHodgeStar3Two h oY c) β := by
    conv_rhs => rw [← metricHodgeStar3Two_one h oY β]
    rw [metricFormL2Inner_metricHodgeStar3Two]
  rw [h1, h2, add_comm]

/-- The odd eigenform `η_i = S ξ_i` computes the even coefficient of `S⁻¹X`. -/
private theorem modes_odd_coeff (i : evenSigIdx h oY)
    (X : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm X)) =
      metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1 X.1 +
        metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2 X.2 := by
  rw [← (evenSigEigenvalue_spec h oY).1 i, inner_evenFormToL2, modes_star_iso]

private theorem modes_odd_B (i : evenSigIdx h oY)
    (X : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1
        (oddSignatureOperator3 h oY X).1 +
      metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2
        (oddSignatureOperator3 h oY X).2 =
      evenSigEigenvalue h oY i * (metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1 X.1 +
        metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2 X.2) := by
  have hS : (evenOddStar h oY).symm (oddSignatureOperator3 h oY X) =
      evenSignatureOperator3 h oY ((evenOddStar h oY).symm X) := by
    have := oddSignatureOperator3_evenOddStar h oY ((evenOddStar h oY).symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, LinearEquiv.symm_apply_apply]
  rw [← modes_odd_coeff, ← modes_odd_coeff, hS, modes_inner_basis_B]

/-- **Mode equation for odd slices** (product half-cylinder, generic): if `X = (w₁, -w₃)|_t` has
`t`-derivative `(w₁', -w₃')|_t = -B_odd X` for `t > 0`, then `S⁻¹X` (`S` = star identification of
even and odd forms) solves `(∂_u + B_ev) f = 0` mode by mode. -/
theorem isHalfCylinderSolution_of_oddSlices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w₁ w₁' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (w₃ w₃' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (hd1 : ∀ s, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₁ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ))
      (slice s w₁' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) s)
    (hd3 : ∀ s, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₃ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ))
      (slice s w₃' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) s)
    (hB : ∀ s : ℝ, 0 < s → (slice s w₁', -slice s w₃') =
      -oddSignatureOperator3 h oY (slice s w₁, -slice s w₃)) :
    IsHalfCylinderSolution (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (fun u => evenFormToL2 h ((evenOddStar h oY).symm (slice (u + 1) w₁, -slice (u + 1) w₃))) := by
  intro i u hu
  have hu1 : (0 : ℝ) < u + 1 := by linarith [show (0 : ℝ) ≤ u from hu]
  have hneg : ∀ {k : ℕ} (a b : DifferentialForm (𝓡 3) Y k),
      metricFormL2Inner h a (-b) = -metricFormL2Inner h a b := by
    intro k a b
    rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, metricFormL2Inner_smul_right]
    ring
  have hJ : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have e1 := (hasDerivAt_metricFormL2Inner_slice h (evenOddStar h oY (evenSigForm h oY i)).1 w₁ w₁'
    hJ (fun s _ y => hd1 s y) (show u + 1 ∈ Set.Ioi (0 : ℝ) from hu1)).comp u
    ((hasDerivAt_id u).add_const 1)
  have e3 := (hasDerivAt_metricFormL2Inner_slice h (evenOddStar h oY (evenSigForm h oY i)).2 w₃ w₃'
    hJ (fun s _ y => hd3 s y) (show u + 1 ∈ Set.Ioi (0 : ℝ) from hu1)).comp u
    ((hasDerivAt_id u).add_const 1)
  have hsum : HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h ((evenOddStar h oY).symm (slice (r + 1) w₁, -slice (r + 1) w₃))))
      (metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1 (slice (u + 1) w₁') * 1 -
        metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2 (slice (u + 1) w₃') * 1) u := by
    refine (e1.sub e3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    show inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm
      (slice (r + 1) w₁, -slice (r + 1) w₃))) = _
    rw [modes_odd_coeff]
    show _ = metricFormL2Inner h _ (slice (r + 1) w₁) - metricFormL2Inner h _ (slice (r + 1) w₃)
    rw [hneg]
    ring
  refine hsum.hasDerivWithinAt.congr_deriv ?_
  have hBu := hB (u + 1) hu1
  have f1 : slice (u + 1) w₁' = (-oddSignatureOperator3 h oY
      (slice (u + 1) w₁, -slice (u + 1) w₃)).1 := congrArg Prod.fst hBu
  have f3 : slice (u + 1) w₃' = -(-oddSignatureOperator3 h oY
      (slice (u + 1) w₁, -slice (u + 1) w₃)).2 := by
    rw [← congrArg Prod.snd hBu, neg_neg]
  have r1 := modes_odd_B i (slice (u + 1) w₁, -slice (u + 1) w₃)
  have r2 := modes_odd_coeff i (slice (u + 1) w₁, -slice (u + 1) w₃)
  rw [f1, f3, Prod.fst_neg, Prod.snd_neg, neg_neg, hneg]
  show _ = -evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i)
    (evenFormToL2 h ((evenOddStar h oY).symm (slice (u + 1) w₁, -slice (u + 1) w₃)))
  rw [r2]
  linarith [r1]

omit [CompactSpace Y] in
/-- **The odd collar equation for `Ω⁻` with `Dψ = 0` near a slice.** -/
theorem minus_oddSlices_deriv_eq (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hmem : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus) (s : ℝ)
    (hz : ∀ y : Y,
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.1 (y, s) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.2 (y, s)
        = 0) :
    (slice s (normal (DifferentialForm.exteriorDerivative ψ.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ.2.1)),
      -slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ.2.2.2.1))) =
      -oddSignatureOperator3 h oY (slice s ψ.2.1, -slice s ψ.2.2.2.1) := by
  refine Prod.ext ?_ ?_
  · ext y u
    have h1 := collar_dirac_minus_one h oY hmem y s u
    rw [slice_normal_apply_eq_zero (hz y).1] at h1
    have h2 : HasDerivAt (fun r => slice r ψ.2.1 y u)
        (slice s (normal (DifferentialForm.exteriorDerivative ψ.2.1) +
          DifferentialForm.exteriorDerivative (normal ψ.2.1)) y u) s := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ.2.1 y s u
    have h3 := h2.unique h1
    show slice s (normal (DifferentialForm.exteriorDerivative ψ.2.1) +
      DifferentialForm.exteriorDerivative (normal ψ.2.1)) y u = _
    rw [h3]
    show _ = (-(oddSignatureOperator3 h oY (slice s ψ.2.1, -slice s ψ.2.2.2.1)).1) y u
    rw [DifferentialForm.neg_apply]
    simp
  · ext y u
    have h1 := collar_dirac_minus_three h oY hmem y s u
    rw [slice_normal_eq_zero (fun y => (hz y).2), neg_zero] at h1
    have h2 : HasDerivAt (fun r => (-slice r ψ.2.2.2.1) y u)
        ((-slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.2.1) +
          DifferentialForm.exteriorDerivative (normal ψ.2.2.2.1))) y u) s := by
      have h4 : HasDerivAt (fun r => slice r ψ.2.2.2.1 y u)
          (slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.2.1) +
            DifferentialForm.exteriorDerivative (normal ψ.2.2.2.1)) y u) s := by
        rw [slice_add, slice_exteriorDerivative]
        exact hasDerivAt_slice_apply ψ.2.2.2.1 y s u
      have h5 := h4.neg
      convert h5 using 1
      · funext r
        rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          Pi.neg_apply]
        ring
      · rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring
    have h3 := h2.unique h1
    show (-slice s (normal (DifferentialForm.exteriorDerivative ψ.2.2.2.1) +
      DifferentialForm.exteriorDerivative (normal ψ.2.2.2.1))) y u = _
    rw [h3]
    show _ = (-(oddSignatureOperator3 h oY (slice s ψ.2.1, -slice s ψ.2.2.2.1)).2) y u
    rw [DifferentialForm.neg_apply]
    simp

/-- The odd slices `S⁻¹((e^*ψ₁)|_u, -(e^*ψ₃)|_u)` of a form on `U` along the end, as even forms. -/
def CylindricalEnd.oddSlices (C : CylindricalEnd U Y g o h oY)
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (u : ℝ) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2 :=
  (evenOddStar h oY).symm (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1),
    -slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))

/-- **Mode decay on the end (odd part of `Ω⁻`).** If `ψ ∈ Ω⁻(U)` and `Dψ = 0`, the odd slices of `ψ`
(transported to even forms by the star identification) solve `(∂_u + B_ev) f = 0` mode by mode. -/
theorem CylindricalEnd.modeSolution_minus_odd (C : CylindricalEnd U Y g o h oY)
    {ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) (hD : (signatureComplex4 g o).dirac ψ = 0) :
    IsHalfCylinderSolution (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (fun u => evenFormToL2 h (C.oddSlices ψ (u + 1))) := by
  obtain ⟨ψ', hmem, hpull, hDp⟩ := C.exists_minus_model hψ
  have hD2 : ((signatureComplex4 g o).dirac ψ).2.2.1 = 0 := congrArg (fun φ => φ.2.2.1) hD
  have hD4 : ((signatureComplex4 g o).dirac ψ).2.2.2.2 = 0 := congrArg (fun φ => φ.2.2.2.2) hD
  have hsol := isHalfCylinderSolution_of_oddSlices h oY ψ'.2.1
    (normal (DifferentialForm.exteriorDerivative ψ'.2.1) +
      DifferentialForm.exteriorDerivative (normal ψ'.2.1)) ψ'.2.2.2.1
    (normal (DifferentialForm.exteriorDerivative ψ'.2.2.2.1) +
      DifferentialForm.exteriorDerivative (normal ψ'.2.2.2.1))
    (fun s y => hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ'.2.1 y s u)
    (fun s y => hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ'.2.2.2.1 y s u)
    (fun s hs => minus_oddSlices_deriv_eq h oY hmem s fun y =>
      ⟨modes_eq_zero_of C (hDp (y, s) hs).2.2.1 hD2,
        modes_eq_zero_of C (hDp (y, s) hs).2.2.2.2 hD4⟩)
  have heq : ∀ u : ℝ, 0 ≤ u → C.oddSlices ψ (u + 1) =
      (evenOddStar h oY).symm (slice (u + 1) ψ'.2.1, -slice (u + 1) ψ'.2.2.2.1) := by
    intro u hu
    unfold CylindricalEnd.oddSlices
    rw [modes_slice_congr C fun y => (hpull (y, u + 1) (by linarith)).2.1,
      modes_slice_congr C fun y => (hpull (y, u + 1) (by linarith)).2.2.2.1]
  intro i u hu
  have hu' : (0 : ℝ) ≤ u := hu
  refine ((hsol i u hu).congr (fun s hs => ?_) ?_).congr_deriv ?_
  · show inner ℝ _ (evenFormToL2 h (C.oddSlices ψ (s + 1))) = _
    rw [heq s hs]
  · show inner ℝ _ (evenFormToL2 h (C.oddSlices ψ (u + 1))) = _
    rw [heq u hu']
  · show -evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h ((evenOddStar h oY).symm (slice (u + 1) ψ'.2.1,
          -slice (u + 1) ψ'.2.2.2.1))) =
      -evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (C.oddSlices ψ (u + 1)))
    rw [heq u hu']

end EndModes

end IndexTheory
