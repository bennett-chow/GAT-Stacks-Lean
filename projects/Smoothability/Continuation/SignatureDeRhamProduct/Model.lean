import Continuation.SignatureUnifiedDeRham.SimplexIntegral
import Continuation.SignatureSmoothCupComparison.FourClass
import Continuation.SignatureFormCalculus.Leibniz
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

/-! Pullback, wedge and the model exterior derivative for the two integration functionals. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Model forms -/

/-- Model `p`-forms on `ℝ^n`. -/
abbrev MF (n p : ℕ) := (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin p]→L[ℝ] ℝ

/-- Pullback of a model form along a map of model spaces. -/
def pb {m n p : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (A : MF n p) : MF m p :=
  fun y => (A (f y)).compContinuousLinearMap (fderiv ℝ f y)

theorem contDiff_pb {m n p : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ ∞ f)
    {A : MF n p} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (pb f A) := by
  have hd := hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  have hc := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := Fin m → ℝ) (F := Fin n → ℝ) (G := ℝ) (ι := Fin p) ∞).comp hd
  exact hc.clm_apply (hA.comp hf)

theorem pb_comp {l m n p : ℕ} {f : (Fin l → ℝ) → (Fin m → ℝ)} {g : (Fin m → ℝ) → (Fin n → ℝ)}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (A : MF n p) :
    pb (g ∘ f) A = pb f (pb g A) := by
  funext y
  ext v
  simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    fderiv_comp y (hg (f y)) (hf y), ContinuousLinearMap.coe_comp]
  rfl

theorem pb_add {m n p : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (A A' : MF n p) :
    pb f (A + A') = pb f A + pb f A' := by
  funext y
  ext v
  rfl

theorem pb_sub {m n p : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (A A' : MF n p) :
    pb f (A - A') = pb f A - pb f A' := by
  funext y
  ext v
  rfl

theorem pb_zero {m n p : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) : pb f (0 : MF n p) = 0 := by
  funext y
  ext v
  rfl

theorem extDeriv_pb {m n p : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ ∞ f)
    {A : MF n p} (hA : ContDiff ℝ ∞ A) : extDeriv (pb f A) = pb f (extDeriv A) := by
  funext y
  exact extDeriv_pullback (hA.differentiable (by simp) (f y)) hf.contDiffAt
    (by simp [minSmoothness_of_isRCLikeNormedField])

/-- The values of a pullback on `Δ^m` only depend on the values of the form on `Δ^n`, when
`f` maps `Δ^m` into `Δ^n`. -/
theorem pb_eqOn {m n p : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)}
    (hf : Set.MapsTo f (stdSimplexAff m) (stdSimplexAff n)) {A A' : MF n p}
    (h : Set.EqOn A A' (stdSimplexAff n)) : Set.EqOn (pb f A) (pb f A') (stdSimplexAff m) :=
  fun y hy => by simp only [pb, h (hf hy)]

/-- Wedge product of model forms, landing in degree `r = p + q`. -/
def wedgeTo {n p q r : ℕ} (h : p + q = r) (A : MF n p) (B : MF n q) : MF n r :=
  fun x => ContinuousAlternatingMap.domDomCongr (finCongr h) (A x ∧[ℝ] B x)

theorem domDomCongr_finCongr_rfl {n p : ℕ} (f : (Fin n → ℝ) [⋀^Fin p]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.domDomCongr (finCongr (rfl : p = p)) f = f := by
  ext v
  rfl

theorem domDomCongr_finCongr_finCongr {n a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (f : (Fin n → ℝ) [⋀^Fin a]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.domDomCongr (finCongr h₂)
        (ContinuousAlternatingMap.domDomCongr (finCongr h₁) f) =
      ContinuousAlternatingMap.domDomCongr (finCongr (h₁.trans h₂)) f := by
  ext v
  rfl

theorem contDiff_wedgeTo {n p q r : ℕ} (h : p + q = r) {A : MF n p} {B : MF n q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (wedgeTo h A B) := by
  have hw : ContDiff ℝ ∞ (fun x => A x ∧[ℝ] B x) := by
    simp only [ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge]
    exact (contDiff_const (c := ContinuousLinearMap.mul ℝ ℝ)).pairedWedge hA hB
  subst h
  have he : wedgeTo rfl A B = fun x => A x ∧[ℝ] B x :=
    funext fun x => domDomCongr_finCongr_rfl _
  rw [he]
  exact hw

theorem pb_wedgeTo {m n p q r : ℕ} (h : p + q = r) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (A : MF n p) (B : MF n q) : pb f (wedgeTo h A B) = wedgeTo h (pb f A) (pb f B) := by
  subst r
  funext y
  simp only [pb, wedgeTo, domDomCongr_finCongr_rfl,
    ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge,
    ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]

theorem wedgeTo_add_left {n p q r : ℕ} (h : p + q = r) (A A' : MF n p) (B : MF n q) :
    wedgeTo h (A + A') B = wedgeTo h A B + wedgeTo h A' B := by
  funext x
  simp only [wedgeTo, Pi.add_apply, ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge,
    ContinuousAlternatingMap.pairedWedge_add_left,
    ContinuousAlternatingMap.domDomCongr_add]

theorem wedgeTo_add_right {n p q r : ℕ} (h : p + q = r) (A : MF n p) (B B' : MF n q) :
    wedgeTo h A (B + B') = wedgeTo h A B + wedgeTo h A B' := by
  funext x
  simp only [wedgeTo, Pi.add_apply, ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge,
    ContinuousAlternatingMap.pairedWedge_add_right,
    ContinuousAlternatingMap.domDomCongr_add]

theorem wedgeTo_eqOn {n p q r : ℕ} (h : p + q = r) {A A' : MF n p} {B B' : MF n q}
    {s : Set (Fin n → ℝ)} (hA : Set.EqOn A A' s) (hB : Set.EqOn B B' s) :
    Set.EqOn (wedgeTo h A B) (wedgeTo h A' B') s :=
  fun x hx => by simp only [wedgeTo, hA hx, hB hx]

/-- The Leibniz rule for the wedge product of model forms. -/
theorem extDeriv_wedgeTo {p q : ℕ} {n : ℕ} {A : MF n p} {B : MF n q} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (x : Fin n → ℝ) :
    extDeriv (wedgeTo rfl A B) x =
      wedgeTo (by omega : p + 1 + q = p + q + 1) (extDeriv A) B x +
        (-1 : ℝ) ^ p • wedgeTo (by omega : p + (q + 1) = p + q + 1) A (extDeriv B) x := by
  have hw : wedgeTo rfl A B = fun y => A y ∧[ℝ] B y := by
    funext y
    exact domDomCongr_finCongr_rfl _
  rw [hw]
  simp only [ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge]
  ext v
  have he := TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (hA.differentiable (by simp) x) (hB.differentiable (by simp) x) v
  simpa only [wedgeTo, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.domDomCongr_apply,
    ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge]
    using! he


end IndexTheory.DeRham
