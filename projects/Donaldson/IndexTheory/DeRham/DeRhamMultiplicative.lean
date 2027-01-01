import IndexTheory.DeRham.SimplexIntegral
import IndexTheory.DeRham.SmoothCupProduct
import IndexTheory.DeRham.PoincareLemma
import IndexTheory.Tensor.ModelForms
import DifferentialGeometry.Tensor.Exterior.Leibniz
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Multiplicativity of the de Rham homomorphism

For closed forms `α ∈ Ω^p(M)` and `β ∈ Ω^q(M)` on a boundaryless manifold,
`deRhamHom (p + q) [α ∧ β] = [∫ α] ∪ [∫ β]` (`deRhamHom_wedge`; `deRhamHom_wedge_two_two` for
`p = q = 2`).

The proof is the method of acyclic models, carried out at the level of model forms.

* **Model functionals.** For model forms `A, B` on `ℝ^n` (globally smooth maps
  `ℝ^n → Λ^p`, `ℝ^n → Λ^q`, `p + q = n`): `F(A, B) = ∫_{Δ^n} A ∧ B` (`Fop`) and
  `G(A, B) = ∫_{Δ^p} front^* A · ∫_{Δ^q} back^* B` (`Gop`), `φ = F - G` (`phi`).
  Both commute with the differential `D(A, B) = (dA, B) + (-1)^p (A, dB)` and the coboundary
  `δ` over the faces of the simplex: `Fop_D` (Leibniz rule and Stokes' theorem on the simplex),
  `Gop_D` (the Leibniz rule for the cup product, applied on the manifold `ℝ^n`).
* **Homotopy.** Families of functionals indexed by degrees (`Fam`); `cob` is `δ`, `Dc` is
  composition with `D`, `coneExt` is composition with the contracting homotopy
  `S(A, B) = (K A, B) + (π A, K B)` built from the cone operator `K` at the vertex `0` of the
  simplex (`π A = A(0)` on `0`-forms). By induction on the level,
  `hfam n = (φ_n - δ hfam_{n-1}) ∘ S` satisfies `φ = δ h + h ∘ D` (`hfam_spec`); all
  families are additive and depend only on the values of the forms on the simplex.
* **Transfer.** On a manifold, `H(α, β)(σ) = hfam(χ σ^* α, χ σ^* β)` for a cut-off `χ` near
  `Δ` of the pullback along the chosen extension of `σ` (`homotopyCochain`), and
  `I(α ∧ β) - I(α) ∪ I(β) = δ H(α, β) + H(dα, β) + (-1)^p H(α, dβ)`
  (`deRhamCochainMap_wedgeForm_sub_cupTo_succ`, `…_zero`).
-/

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
  rw [← contDiffOn_univ] at hf hA ⊢
  exact DifferentialGeometry.DifferentialForm.contDiffOn_pullback_infty f A hf hA
    (Set.mapsTo_univ _ _) isOpen_univ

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
    rw [← contDiffOn_univ] at hA hB ⊢
    exact DifferentialGeometry.DifferentialForm.contDiffOn_wedge_product_infty A B hA hB
  subst h
  have he : wedgeTo rfl A B = fun x => A x ∧[ℝ] B x :=
    funext fun x => domDomCongr_finCongr_rfl _
  rw [he]
  exact hw

theorem pb_wedgeTo {m n p q r : ℕ} (h : p + q = r) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (A : MF n p) (B : MF n q) : pb f (wedgeTo h A B) = wedgeTo h (pb f A) (pb f B) := by
  funext y
  simp only [pb, wedgeTo]
  rw [DifferentialGeometry.DifferentialForm.domDomCongr_compContinuousLinearMap,
    DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap]

theorem wedgeTo_add_left {n p q r : ℕ} (h : p + q = r) (A A' : MF n p) (B : MF n q) :
    wedgeTo h (A + A') B = wedgeTo h A B + wedgeTo h A' B := by
  funext x
  simp only [wedgeTo, Pi.add_apply, ContinuousAlternatingMap.add_wedge,
    ContinuousAlternatingMap.domDomCongr_add]

theorem wedgeTo_add_right {n p q r : ℕ} (h : p + q = r) (A : MF n p) (B B' : MF n q) :
    wedgeTo h A (B + B') = wedgeTo h A B + wedgeTo h A B' := by
  funext x
  simp only [wedgeTo, Pi.add_apply, ContinuousAlternatingMap.wedge_add,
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
  have hL := _root_.DifferentialForm.extDeriv_wedge_at A B
    (hA.differentiable (by simp) x) (hB.differentiable (by simp) x)
  have h2 := congrArg (ContinuousAlternatingMap.domDomCongr
    (finCongr (Nat.add_assoc p q 1).symm)) hL
  rw [domDomCongr_finCongr_finCongr, ContinuousAlternatingMap.domDomCongr_add,
    ContinuousAlternatingMap.domDomCongr_smul] at h2
  rw [hw]
  convert h2 using 2
  · ext v
    rfl
  · ext v
    rfl
  · rfl

/-! ### The two model functionals -/

theorem contDiff_extDeriv_model {n p : ℕ} {A : MF n p} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (extDeriv A) := by
  rw [← contDiffOn_univ] at hA ⊢
  exact DifferentialGeometry.DifferentialForm.contDiffOn_extDeriv_infty A hA isOpen_univ

/-- The model version of `∫_σ α ∧ β`: `∫_{Δ^n} A ∧ B`. -/
def Fop (n p q : ℕ) (h : p + q = n) (A : MF n p) (B : MF n q) : ℝ :=
  integralStd (wedgeTo h A B)

/-- The model version of `(∫ α ∪ ∫ β)(σ)`: `∫_{Δ^p} front^* A · ∫_{Δ^q} back^* B`. -/
def Gop (n p q : ℕ) (A : MF n p) (B : MF n q) : ℝ :=
  integralStd (pb (vertexShift 0 : (Fin p → ℝ) → (Fin n → ℝ)) A) *
    integralStd (pb (vertexShift p : (Fin q → ℝ) → (Fin n → ℝ)) B)

theorem Fop_add_left {n p q : ℕ} (h : p + q = n) {A A' : MF n p} {B : MF n q}
    (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (hB : ContDiff ℝ ∞ B) :
    Fop n p q h (A + A') B = Fop n p q h A B + Fop n p q h A' B := by
  unfold Fop
  rw [wedgeTo_add_left]
  exact integralStd_add (contDiff_wedgeTo h hA hB).continuous
    (contDiff_wedgeTo h hA' hB).continuous

theorem Fop_add_right {n p q : ℕ} (h : p + q = n) {A : MF n p} {B B' : MF n q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B') :
    Fop n p q h A (B + B') = Fop n p q h A B + Fop n p q h A B' := by
  unfold Fop
  rw [wedgeTo_add_right]
  exact integralStd_add (contDiff_wedgeTo h hA hB).continuous
    (contDiff_wedgeTo h hA hB').continuous

theorem Gop_add_left {n p q : ℕ} {A A' : MF n p} (B : MF n q)
    (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') :
    Gop n p q (A + A') B = Gop n p q A B + Gop n p q A' B := by
  unfold Gop
  rw [pb_add, integralStd_add (contDiff_pb (contDiff_vertexShift 0) hA).continuous
    (contDiff_pb (contDiff_vertexShift 0) hA').continuous, add_mul]

theorem Gop_add_right {n p q : ℕ} (A : MF n p) {B B' : MF n q}
    (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B') :
    Gop n p q A (B + B') = Gop n p q A B + Gop n p q A B' := by
  unfold Gop
  rw [pb_add, integralStd_add (contDiff_pb (contDiff_vertexShift p) hB).continuous
    (contDiff_pb (contDiff_vertexShift p) hB').continuous, mul_add]

theorem Fop_congr {n p q : ℕ} (h : p + q = n) {A A' : MF n p} {B B' : MF n q}
    (hA : Set.EqOn A A' (stdSimplexAff n)) (hB : Set.EqOn B B' (stdSimplexAff n)) :
    Fop n p q h A B = Fop n p q h A' B' :=
  integralStd_congr (wedgeTo_eqOn h hA hB)

theorem Gop_congr {n p q : ℕ} (h : p + q = n) {A A' : MF n p} {B B' : MF n q}
    (hA : Set.EqOn A A' (stdSimplexAff n)) (hB : Set.EqOn B B' (stdSimplexAff n)) :
    Gop n p q A B = Gop n p q A' B' := by
  unfold Gop
  rw [integralStd_congr (pb_eqOn (vertexShift_mapsTo 0 (by omega)) hA),
    integralStd_congr (pb_eqOn (vertexShift_mapsTo p (by omega)) hB)]

/-- `F ∘ D = δ F` at the model level (Leibniz rule and Stokes' theorem). -/
theorem Fop_D {n p q : ℕ} (h : p + q = n) {A : MF (n + 1) p} {B : MF (n + 1) q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Fop (n + 1) (p + 1) q (by omega) (extDeriv A) B +
        (-1 : ℝ) ^ p * Fop (n + 1) p (q + 1) (by omega) A (extDeriv B) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        Fop n p q h (pb (faceMap i) A) (pb (faceMap i) B) := by
  subst h
  unfold Fop
  rw [← integralStd_smul, ← integralStd_add
    (contDiff_wedgeTo _ (contDiff_extDeriv_model hA) hB).continuous
    ((contDiff_wedgeTo _ hA (contDiff_extDeriv_model hB)).continuous.const_smul _)]
  have hd : wedgeTo (by omega) (extDeriv A) B + (-1 : ℝ) ^ p • wedgeTo (by omega) A (extDeriv B) =
      extDeriv (wedgeTo rfl A B) := by
    funext x
    rw [extDeriv_wedgeTo hA hB x]
    rfl
  rw [hd, integralStd_extDeriv isOpen_univ (Set.subset_univ _) _
    ((contDiff_wedgeTo rfl hA hB).of_le (by simp)).contDiffOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact congrArg integralStd (pb_wedgeTo rfl (faceMap i) A B)

/-! ### `G ∘ D = δ G`, from the Leibniz rule for the cup product on the manifold `ℝ^N` -/

theorem pullbackModel_ofContDiff {N a p : ℕ} {A : MF N p} (hA : ContDiff ℝ ∞ A)
    (τ : (Fin a → ℝ) → (Fin N → ℝ)) :
    pullbackModel (DifferentialGeometry.DifferentialForm.ofContDiff A hA) τ = pb τ A := by
  funext y
  simp only [pullbackModel, pb, mfderiv_eq_fderiv]
  rfl

theorem deRhamCochainMap_ofContDiff {N p : ℕ} {A : MF N p} (hA : ContDiff ℝ ∞ A)
    {τ : (Fin p → ℝ) → (Fin N → ℝ)} (hτ : ContDiff ℝ ∞ τ) :
    deRhamCochainMap p (DifferentialGeometry.DifferentialForm.ofContDiff A hA)
        (SmoothSimplex.ofContMDiff τ hτ.contMDiff) = integralStd (pb τ A) := by
  rw [deRhamCochainMap_apply, integralSimplex_ofContMDiff, pullbackModel_ofContDiff]

theorem ofContDiff_extDeriv {N p : ℕ} {A : MF N p} (hA : ContDiff ℝ ∞ A) :
    DifferentialGeometry.DifferentialForm.ofContDiff (extDeriv A) (contDiff_extDeriv_model hA) =
      DifferentialGeometry.DifferentialForm.exteriorDerivative
        (DifferentialGeometry.DifferentialForm.ofContDiff A hA) :=
  ContMDiffSection.ext fun x =>
    (DifferentialGeometry.DifferentialForm.exteriorDerivative_ofContDiff_apply A hA x).symm

theorem Gop_eq_cupTo {N p q : ℕ} (h : p + q = N) {A : MF N p} {B : MF N q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Gop N p q A B =
      cupTo N h (deRhamCochainMap p (DifferentialGeometry.DifferentialForm.ofContDiff A hA))
        (deRhamCochainMap q (DifferentialGeometry.DifferentialForm.ofContDiff B hB))
        (SmoothSimplex.ofContMDiff (I := 𝓘(ℝ, Fin N → ℝ)) id contMDiff_id) := by
  rw [cupTo_apply]
  have h1 : (SmoothSimplex.ofContMDiff (I := 𝓘(ℝ, Fin N → ℝ)) id contMDiff_id).sub 0 p
      (by omega) = SmoothSimplex.ofContMDiff (vertexShift 0)
        (contDiff_vertexShift (n := ∞) 0).contMDiff :=
    SmoothSimplex.ext fun _ => rfl
  have h2 : (SmoothSimplex.ofContMDiff (I := 𝓘(ℝ, Fin N → ℝ)) id contMDiff_id).sub p q
      (by omega) = SmoothSimplex.ofContMDiff (vertexShift p)
        (contDiff_vertexShift (n := ∞) p).contMDiff :=
    SmoothSimplex.ext fun _ => rfl
  rw [h1, h2, deRhamCochainMap_ofContDiff hA (contDiff_vertexShift 0),
    deRhamCochainMap_ofContDiff hB (contDiff_vertexShift p)]
  rfl

/-- `G ∘ D = δ G` at the model level. -/
theorem Gop_D {n p q : ℕ} (h : p + q = n) {A : MF (n + 1) p} {B : MF (n + 1) q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Gop (n + 1) (p + 1) q (extDeriv A) B + (-1 : ℝ) ^ p * Gop (n + 1) p (q + 1) A (extDeriv B) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        Gop n p q (pb (faceMap i) A) (pb (faceMap i) B) := by
  rw [Gop_eq_cupTo (by omega) (contDiff_extDeriv_model hA) hB,
    Gop_eq_cupTo (by omega) hA (contDiff_extDeriv_model hB), ofContDiff_extDeriv hA,
    ofContDiff_extDeriv hB, deRhamCochainMap_exteriorDerivative,
    deRhamCochainMap_exteriorDerivative]
  have hL := congrFun (smoothCoboundary_cupTo p q n h
    (deRhamCochainMap p (DifferentialGeometry.DifferentialForm.ofContDiff A hA))
    (deRhamCochainMap q (DifferentialGeometry.DifferentialForm.ofContDiff B hB)))
    (SmoothSimplex.ofContMDiff (I := 𝓘(ℝ, Fin (n + 1) → ℝ)) id contMDiff_id)
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smoothCoboundary_apply] at hL
  rw [← hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [cupTo_apply]
  have h1 : ((SmoothSimplex.ofContMDiff (I := 𝓘(ℝ, Fin (n + 1) → ℝ)) id contMDiff_id).face
      i).sub 0 p (by omega) = SmoothSimplex.ofContMDiff (faceMap i ∘ vertexShift 0)
        ((contDiff_faceMap i).comp (contDiff_vertexShift (n := ∞) 0)).contMDiff :=
    SmoothSimplex.ext fun _ => rfl
  have h2 : ((SmoothSimplex.ofContMDiff (I := 𝓘(ℝ, Fin (n + 1) → ℝ)) id contMDiff_id).face
      i).sub p q (by omega) = SmoothSimplex.ofContMDiff (faceMap i ∘ vertexShift p)
        ((contDiff_faceMap i).comp (contDiff_vertexShift (n := ∞) p)).contMDiff :=
    SmoothSimplex.ext fun _ => rfl
  rw [h1, h2, deRhamCochainMap_ofContDiff hA ((contDiff_faceMap i).comp (contDiff_vertexShift 0)),
    deRhamCochainMap_ofContDiff hB ((contDiff_faceMap i).comp (contDiff_vertexShift p)),
    pb_comp ((contDiff_vertexShift (n := 1) 0).differentiable one_ne_zero)
      ((contDiff_faceMap (n := 1) i).differentiable one_ne_zero),
    pb_comp ((contDiff_vertexShift (n := 1) p).differentiable one_ne_zero)
      ((contDiff_faceMap (n := 1) i).differentiable one_ne_zero)]
  rfl

/-! ### The cone operator at the vertex `0` -/

theorem contDiff_coneOp_zero {n p : ℕ} {A : MF n (p + 1)} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (coneOp 0 A) := by
  rw [← contDiffOn_univ] at hA ⊢
  exact contDiffOn_coneOp isOpen_univ (starConvex_univ 0) hA

theorem extDeriv_coneOp_zero {n p : ℕ} {A : MF n (p + 1)} (hA : ContDiff ℝ ∞ A)
    (x : Fin n → ℝ) : extDeriv (coneOp 0 A) x + coneOp 0 (extDeriv A) x = A x :=
  extDeriv_coneOp_add_coneOp_extDeriv isOpen_univ (starConvex_univ 0)
    ((hA.of_le (by simp)).contDiffOn) (Set.mem_univ x)

theorem extDeriv_const_zero_form {n : ℕ} (c : (Fin n → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) :
    extDeriv (fun _ : Fin n → ℝ => c) = 0 := by
  funext x
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

/-- For a `0`-form, the cone operator inverts `d` up to the value at the apex. -/
theorem coneOp_extDeriv_zero_form {n : ℕ} {f : MF n 0} (hf : ContDiff ℝ ∞ f)
    (x : Fin n → ℝ) : coneOp 0 (extDeriv f) x = f x - f 0 := by
  ext w
  have hdiff : ∀ y, DifferentiableAt ℝ (fun z => f z w) y := fun y =>
    ((ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ w).differentiable.comp
      (hf.differentiable (by simp))) y
  have hint : ∀ t : ℝ, ((t ^ 0 • (extDeriv f (0 + t • (x - 0))).curryLeft (x - 0)) w) =
      fderiv ℝ (fun z => f z w) (t • x) x := by
    intro t
    rw [zero_add, sub_zero, pow_zero, one_smul,
      ContinuousAlternatingMap.curryLeft_apply_apply,
      extDeriv_apply ((hf.differentiable (by simp)) _), Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
    congr 2
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s • x) w)
      (fderiv ℝ (fun z => f z w) (t • x) x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t h1
  have hγ : Continuous fun t : ℝ => (0 : Fin n → ℝ) + t • (x - 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Continuous fun t : ℝ => t ^ 0 • (extDeriv f (0 + t • (x - 0))).curryLeft (x - 0) :=
    (continuous_id.pow 0).smul (((insertLeftCLM (x - 0) 0).continuous.comp
      ((contDiff_extDeriv_model hf).continuous.comp hγ)).congr
      fun _ => insertLeftCLM_apply _ _ _)
  rw [coneOp_apply, ← ContinuousAlternatingMap.apply_apply (𝕜 := ℝ),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable 0 1)]
  simp only [ContinuousAlternatingMap.apply_apply, hint]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((continuous_iff_continuousAt.2 fun t => ?_).intervalIntegrable 0 1)]
  · simp
  · have := hcont.continuousAt (x := t)
    exact ((ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ w).continuous.continuousAt.comp
      this).congr (Filter.Eventually.of_forall fun s => hint s)

theorem coneOp_zero_add {n p : ℕ} {A A' : MF n (p + 1)} (hA : ContDiff ℝ ∞ A)
    (hA' : ContDiff ℝ ∞ A') : coneOp 0 (A + A') = coneOp 0 A + coneOp 0 A' := by
  funext x
  have hγ : Continuous fun t : ℝ => (0 : Fin n → ℝ) + t • (x - 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : ∀ {B : MF n (p + 1)}, ContDiff ℝ ∞ B → Continuous fun t : ℝ =>
      t ^ p • (B (0 + t • (x - 0))).curryLeft (x - 0) := fun {B} hB =>
    (continuous_id.pow p).smul (((insertLeftCLM (x - 0) p).continuous.comp
      (hB.continuous.comp hγ)).congr fun _ => insertLeftCLM_apply _ _ _)
  rw [Pi.add_apply, coneOp_apply, coneOp_apply, coneOp_apply,
    ← intervalIntegral.integral_add ((hc hA).intervalIntegrable 0 1)
      ((hc hA').intervalIntegrable 0 1)]
  congr 1
  funext t
  simp only [Pi.add_apply, ← insertLeftCLM_apply, map_add, smul_add]

theorem coneOp_zero_eqOn {n p : ℕ} {A A' : MF n (p + 1)}
    (h : Set.EqOn A A' (stdSimplexAff n)) :
    Set.EqOn (coneOp 0 A) (coneOp 0 A') (stdSimplexAff n) := by
  intro x hx
  rw [coneOp_apply, coneOp_apply]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hmem : (0 : Fin n → ℝ) + t • (x - 0) ∈ stdSimplexAff n := by
    rw [zero_add, sub_zero]
    exact (convex_stdSimplexAff n).smul_mem_of_zero_mem (zero_mem_stdSimplexAff n) hx ht
  simp only [h hmem]

/-- The wedge product of two `0`-forms is the product. -/
theorem wedge_zero_zero_apply {n : ℕ} (a b : (Fin n → ℝ) [⋀^Fin 0]→L[ℝ] ℝ)
    (v : Fin (0 + 0) → (Fin n → ℝ)) :
    (a ∧[ℝ] b) v = a (fun i => i.elim0) * b (fun i => i.elim0) := by
  rw [ContinuousAlternatingMap.wedge_product_eq_alternatization,
    MultilinearMap.alternatization_apply,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 + 0)))
      (fun σ _ hσ => absurd (Equiv.ext fun i => (Nat.not_lt_zero _ i.2).elim) hσ) (by simp)]
  simp only [Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_smul, Equiv.Perm.sign_one,
    MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    ContinuousAlternatingMap.tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · exact congrArg a (Subsingleton.elim _ _)
  · exact congrArg b (Subsingleton.elim _ _)

/-! ### Families of model functionals and the acyclic-models induction -/

private theorem alternating_double_sum' {k : ℕ} (F : Fin (k + 3) → Fin (k + 2) → ℝ)
    (hF : ∀ i j : Fin (k + 2), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) * ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * F a b
      = 0 := by
  let t : Fin (k + 3) × Fin (k + 2) → ℝ :=
    fun p => (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * F p.1 p.2)
  have hsum : ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) *
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * F a b = ∑ p, t p := by
    rw [Fintype.sum_prod_type]
    simp only [t, Finset.mul_sum]
  rw [hsum]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter fun p => (p.1 : ℕ) ≤ p.2
  have memS : ∀ p, p ∈ S ↔ (p.1 : ℕ) ≤ p.2 := fun p => by simp [S]
  have memSc : ∀ p, p ∈ Sᶜ ↔ (p.2 : ℕ) < p.1 := fun p => by simp [S]
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, p.1.castLT (lt_of_le_of_lt ((memS p).1 hp) p.2.isLt)))
    (fun q hq => (q.2.castSucc, q.1.pred (Fin.ne_of_val_ne (by
      have := (memSc q).1 hq
      rw [Fin.val_zero]
      omega)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := (memS p).1 hp
    rw [memSc, Fin.val_succ, Fin.val_castLT]
    omega
  · intro q hq
    have := (memSc q).1 hq
    rw [memS, Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p hp
    exact Prod.ext (Fin.castSucc_castLT _ _) (Fin.pred_succ (h := Fin.succ_ne_zero _) _)
  · intro q hq
    exact Prod.ext (by simp) (Fin.castLT_castSucc _ _)
  · rintro ⟨a, b⟩ hp
    have hab : (a : ℕ) ≤ b := (memS _).1 hp
    have hle : a.castLT (lt_of_le_of_lt hab b.isLt) ≤ b := Fin.le_def.2 hab
    simp only [t]
    rw [hF _ _ hle, Fin.castSucc_castLT, Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

/-- A family of functionals on pairs of model forms on `ℝ^m` of total degree `t`. -/
abbrev Fam (m t : ℕ) := (p q : ℕ) → p + q = t → MF m p → MF m q → ℝ

/-- A family is good if it is additive in each slot (on smooth forms) and local (it only
depends on the values of the forms on the standard simplex). -/
structure FamGood {m t : ℕ} (Φ : Fam m t) : Prop where
  add_left : ∀ p q h (A A' : MF m p) (B : MF m q), ContDiff ℝ ∞ A → ContDiff ℝ ∞ A' →
    ContDiff ℝ ∞ B → Φ p q h (A + A') B = Φ p q h A B + Φ p q h A' B
  add_right : ∀ p q h (A : MF m p) (B B' : MF m q), ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
    ContDiff ℝ ∞ B' → Φ p q h A (B + B') = Φ p q h A B + Φ p q h A B'
  congr : ∀ p q h (A A' : MF m p) (B B' : MF m q), Set.EqOn A A' (stdSimplexAff m) →
    Set.EqOn B B' (stdSimplexAff m) → Φ p q h A B = Φ p q h A' B'

namespace FamGood

variable {m t : ℕ} {Φ : Fam m t}

theorem sub_left (hΦ : FamGood Φ) {p q : ℕ} (h : p + q = t) {A A' : MF m p} {B : MF m q}
    (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (hB : ContDiff ℝ ∞ B) :
    Φ p q h (A - A') B = Φ p q h A B - Φ p q h A' B := by
  have e := hΦ.add_left p q h (A - A') A' B (hA.sub hA') hA' hB
  rw [sub_add_cancel] at e
  linarith

theorem sub_right (hΦ : FamGood Φ) {p q : ℕ} (h : p + q = t) {A : MF m p} {B B' : MF m q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B') :
    Φ p q h A (B - B') = Φ p q h A B - Φ p q h A B' := by
  have e := hΦ.add_right p q h A (B - B') B' hA (hB.sub hB') hB'
  rw [sub_add_cancel] at e
  linarith

theorem zero_left (hΦ : FamGood Φ) {p q : ℕ} (h : p + q = t) {B : MF m q}
    (hB : ContDiff ℝ ∞ B) : Φ p q h 0 B = 0 := by
  have e := hΦ.add_left p q h 0 0 B contDiff_const contDiff_const hB
  rw [add_zero] at e
  linarith

theorem sub {Φ' : Fam m t} (hΦ : FamGood Φ) (hΦ' : FamGood Φ') :
    FamGood (fun p q h A B => Φ p q h A B - Φ' p q h A B) where
  add_left p q h A A' B hA hA' hB := by
    simp only [hΦ.add_left p q h A A' B hA hA' hB, hΦ'.add_left p q h A A' B hA hA' hB]
    ring
  add_right p q h A B B' hA hB hB' := by
    simp only [hΦ.add_right p q h A B B' hA hB hB', hΦ'.add_right p q h A B B' hA hB hB']
    ring
  congr p q h A A' B B' hA hB := by
    simp only [hΦ.congr p q h A A' B B' hA hB, hΦ'.congr p q h A A' B B' hA hB]

end FamGood

/-- The coboundary of a family: `(δΦ)(A, B) = ∑ᵢ (-1)^i Φ(∂ᵢ^* A, ∂ᵢ^* B)`. -/
def cob {m t : ℕ} (Φ : Fam m t) : Fam (m + 1) t := fun p q h A B =>
  ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) * Φ p q h (pb (faceMap i) A) (pb (faceMap i) B)

/-- Composition of a family with the differential `D (A, B) = (dA, B) + (-1)^p (A, dB)`. -/
def Dc {m s : ℕ} (Φ : Fam m (s + 1)) : Fam m s := fun p q h A B =>
  Φ (p + 1) q (by omega) (extDeriv A) B + (-1 : ℝ) ^ p * Φ p (q + 1) (by omega) A (extDeriv B)

/-- Composition of a family with the contracting homotopy `S (A, B) = (K A, B) + (π A, K B)`
built from the cone operator `K` at the vertex `0` (and `π A = A(0)` on `0`-forms). -/
def coneExt {m t : ℕ} (Ψ : Fam m t) : Fam m (t + 1)
  | p + 1, q, _, A, B => Ψ p q (by omega) (coneOp 0 A) B
  | 0, q + 1, _, A, B => Ψ 0 q (by omega) (fun _ => A 0) (coneOp 0 B)
  | 0, 0, _, _, _ => 0

theorem FamGood.cob {m t : ℕ} {Φ : Fam m t} (hΦ : FamGood Φ) : FamGood (cob Φ) where
  add_left p q h A A' B hA hA' hB := by
    simp only [IndexTheory.DeRham.cob, ← Finset.sum_add_distrib, ← mul_add, pb_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ.add_left p q h _ _ _ (contDiff_pb (contDiff_faceMap i) hA)
      (contDiff_pb (contDiff_faceMap i) hA') (contDiff_pb (contDiff_faceMap i) hB)]
  add_right p q h A B B' hA hB hB' := by
    simp only [IndexTheory.DeRham.cob, ← Finset.sum_add_distrib, ← mul_add, pb_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ.add_right p q h _ _ _ (contDiff_pb (contDiff_faceMap i) hA)
      (contDiff_pb (contDiff_faceMap i) hB) (contDiff_pb (contDiff_faceMap i) hB')]
  congr p q h A A' B B' hA hB := by
    simp only [IndexTheory.DeRham.cob]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ.congr p q h _ _ _ _ (pb_eqOn (mapsTo_faceMap i) hA) (pb_eqOn (mapsTo_faceMap i) hB)]

theorem FamGood.coneExt {m t : ℕ} {Ψ : Fam m t} (hΨ : FamGood Ψ) :
    FamGood (IndexTheory.DeRham.coneExt Ψ) where
  add_left p q h A A' B hA hA' hB := by
    rcases p with _ | p
    · rcases q with _ | q
      · omega
      · exact hΨ.add_left 0 q (by omega) _ _ _ contDiff_const contDiff_const
          (contDiff_coneOp_zero hB)
    · change Ψ p q _ (coneOp 0 (A + A')) B = Ψ p q _ (coneOp 0 A) B + Ψ p q _ (coneOp 0 A') B
      rw [coneOp_zero_add hA hA']
      exact hΨ.add_left p q _ _ _ _ (contDiff_coneOp_zero hA) (contDiff_coneOp_zero hA') hB
  add_right p q h A B B' hA hB hB' := by
    rcases p with _ | p
    · rcases q with _ | q
      · omega
      · change Ψ 0 q _ (fun _ => A 0) (coneOp 0 (B + B')) =
          Ψ 0 q _ (fun _ => A 0) (coneOp 0 B) + Ψ 0 q _ (fun _ => A 0) (coneOp 0 B')
        rw [coneOp_zero_add hB hB']
        exact hΨ.add_right 0 q _ _ _ _ contDiff_const (contDiff_coneOp_zero hB)
          (contDiff_coneOp_zero hB')
    · exact hΨ.add_right p q _ _ _ _ (contDiff_coneOp_zero hA) hB hB'
  congr p q h A A' B B' hA hB := by
    rcases p with _ | p
    · rcases q with _ | q
      · rfl
      · change Ψ 0 q _ (fun _ => A 0) (coneOp 0 B) = Ψ 0 q _ (fun _ => A' 0) (coneOp 0 B')
        rw [hA (zero_mem_stdSimplexAff _)]
        exact hΨ.congr 0 q _ _ _ _ _ (fun _ _ => rfl) (coneOp_zero_eqOn hB)
    · exact hΨ.congr p q _ _ _ _ _ (coneOp_zero_eqOn hA) hB

/-- `δ δ = 0` for families. -/
theorem cob_cob {m t : ℕ} (Φ : Fam m t) (p q : ℕ) (h : p + q = t) (A : MF (m + 2) p)
    (B : MF (m + 2) q) : cob (cob Φ) p q h A B = 0 := by
  have hF : ∀ i j : Fin (m + 2), i ≤ j →
      Φ p q h (pb (faceMap i) (pb (faceMap j.succ) A)) (pb (faceMap i) (pb (faceMap j.succ) B)) =
        Φ p q h (pb (faceMap j) (pb (faceMap i.castSucc) A))
          (pb (faceMap j) (pb (faceMap i.castSucc) B)) := by
    intro i j hij
    have hd : ∀ (k : ℕ) (l : Fin (k + 2)),
        Differentiable ℝ (faceMap l : (Fin k → ℝ) → (Fin (k + 1) → ℝ)) :=
      fun k l => (contDiff_faceMap (n := 1) l).differentiable one_ne_zero
    rw [← pb_comp (hd _ _) (hd _ _), ← pb_comp (hd _ _) (hd _ _), ← pb_comp (hd _ _) (hd _ _),
      ← pb_comp (hd _ _) (hd _ _), faceMap_succ_comp_faceMap hij]
  exact alternating_double_sum' (fun a b => Φ p q h (pb (faceMap b) (pb (faceMap a) A))
    (pb (faceMap b) (pb (faceMap a) B))) hF

/-- `D` commutes with the coboundary of families. -/
theorem Dc_cob {m s : ℕ} (Φ : Fam m (s + 1)) (p q : ℕ) (h : p + q = s) {A : MF (m + 1) p}
    {B : MF (m + 1) q} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Dc (cob Φ) p q h A B = cob (Dc Φ) p q h A B := by
  simp only [Dc, IndexTheory.DeRham.cob, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extDeriv_pb (contDiff_faceMap i) hA, extDeriv_pb (contDiff_faceMap i) hB]
  ring

/-- The model functional `φ = F - G`. -/
def phi (n : ℕ) : Fam n n := fun p q h A B => Fop n p q h A B - Gop n p q A B

theorem famGood_phi (n : ℕ) : FamGood (phi n) where
  add_left p q h A A' B hA hA' hB := by
    simp only [phi, Fop_add_left h hA hA' hB, Gop_add_left B hA hA']
    ring
  add_right p q h A B B' hA hB hB' := by
    simp only [phi, Fop_add_right h hA hB hB', Gop_add_right A hB hB']
    ring
  congr p q h A A' B B' hA hB := by
    simp only [phi, Fop_congr h hA hB, Gop_congr h hA hB]

theorem Dc_phi {n p q : ℕ} (h : p + q = n) {A : MF (n + 1) p} {B : MF (n + 1) q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Dc (phi (n + 1)) p q h A B = cob (phi n) p q h A B := by
  have e1 := Fop_D h hA hB
  have e2 := Gop_D h hA hB
  simp only [Dc, phi, IndexTheory.DeRham.cob, mul_sub, Finset.sum_sub_distrib]
  rw [← e1, ← e2]
  ring

/-- The cone construction inverts `D` on a family `Ψ` with `Ψ ∘ D = 0`. -/
theorem Dc_coneExt {m t : ℕ} {Ψ : Fam m t} (hΨ : FamGood Ψ)
    (hD : ∀ p q (h : p + q + 1 = t) (A : MF m p) (B : MF m q), ContDiff ℝ ∞ A →
      ContDiff ℝ ∞ B → Ψ (p + 1) q (by omega) (extDeriv A) B +
        (-1 : ℝ) ^ p * Ψ p (q + 1) (by omega) A (extDeriv B) = 0)
    (h0 : ∀ (h : 0 + 0 = t) (A B : MF m 0), Ψ 0 0 h (fun _ => A 0) (fun _ => B 0) = 0)
    (p q : ℕ) (h : p + q = t) {A : MF m p} {B : MF m q} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : Dc (coneExt Ψ) p q h A B = Ψ p q h A B := by
  rcases p with _ | p
  · have e3 : coneOp 0 (extDeriv A) = A - fun _ => A 0 :=
      funext fun x => coneOp_extDeriv_zero_form hA x
    rcases q with _ | q
    · have e4 : coneOp 0 (extDeriv B) = B - fun _ => B 0 :=
        funext fun x => coneOp_extDeriv_zero_form hB x
      change Ψ 0 0 _ (coneOp 0 (extDeriv A)) B +
          (-1 : ℝ) ^ 0 * Ψ 0 0 _ (fun _ => A 0) (coneOp 0 (extDeriv B)) = Ψ 0 0 h A B
      rw [e3, e4, hΨ.sub_left _ hA contDiff_const hB,
        hΨ.sub_right _ contDiff_const hB contDiff_const, h0]
      ring
    · have hKB := contDiff_coneOp_zero hB
      have e4 : coneOp 0 (extDeriv B) = B - extDeriv (coneOp 0 B) :=
        funext fun x => eq_sub_of_add_eq' (extDeriv_coneOp_zero hB x)
      have e5 := hD 0 q (by omega) (fun _ => A 0) (coneOp 0 B) contDiff_const hKB
      rw [extDeriv_const_zero_form, hΨ.zero_left _ hKB] at e5
      change Ψ 0 (q + 1) _ (coneOp 0 (extDeriv A)) B +
          (-1 : ℝ) ^ 0 * Ψ 0 (q + 1) _ (fun _ => A 0) (coneOp 0 (extDeriv B)) = Ψ 0 (q + 1) h A B
      rw [e3, e4, hΨ.sub_left _ hA contDiff_const hB,
        hΨ.sub_right _ contDiff_const hB (contDiff_extDeriv_model hKB)]
      linear_combination (-1 : ℝ) * e5
  · have hKA := contDiff_coneOp_zero hA
    have e2 : coneOp 0 (extDeriv A) = A - extDeriv (coneOp 0 A) :=
      funext fun x => eq_sub_of_add_eq' (extDeriv_coneOp_zero hA x)
    have e1 := hD p q (by omega) (coneOp 0 A) B hKA hB
    change Ψ (p + 1) q _ (coneOp 0 (extDeriv A)) B +
        (-1 : ℝ) ^ (p + 1) * Ψ p (q + 1) _ (coneOp 0 A) (extDeriv B) = Ψ (p + 1) q h A B
    rw [e2, hΨ.sub_left _ hA (contDiff_extDeriv_model hKA) hB, pow_succ]
    linear_combination (-1 : ℝ) * e1

private theorem integralStd_zero_mul {A B : MF 0 0} :
    Fop 0 0 0 rfl (fun _ => A 0) (fun _ => B 0) = Gop 0 0 0 (fun _ => A 0) (fun _ => B 0) := by
  have hΔ : stdSimplexAff 0 = Set.univ := Set.eq_univ_of_forall fun x =>
    show (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 from ⟨fun i => i.elim0, by simp⟩
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [measureReal_def, volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
      ENNReal.toReal_one]
  have hI : ∀ η : MF 0 0, integralStd η = η 0 (stdBasis 0) := fun η => by
    unfold integralStd
    rw [hΔ, Measure.restrict_univ, integral_unique, hvol, one_smul]
    exact congrArg (fun x => η x (stdBasis 0)) (Subsingleton.elim _ _)
  unfold Fop Gop
  rw [hI, hI, hI]
  simp only [wedgeTo, pb]
  rw [domDomCongr_finCongr_rfl, wedge_zero_zero_apply]
  congr 1
  · exact congrArg (A 0) (Subsingleton.elim _ _)
  · exact congrArg (B 0) (Subsingleton.elim _ _)

/-- The homotopy families, defined by induction on the level. -/
def hfam : (n : ℕ) → Fam n (n + 1)
  | 0 => coneExt (phi 0)
  | n + 1 => coneExt (fun p q h A B => phi (n + 1) p q h A B - cob (hfam n) p q h A B)

/-- The coboundary term of the homotopy identity at level `n`. -/
def prevFam : (n : ℕ) → Fam n n
  | 0 => fun _ _ _ _ _ => 0
  | n + 1 => cob (hfam n)

/-- **The homotopy identity** `φ = δ h + h ∘ D` at every level, and goodness of `h`. -/
theorem hfam_spec (n : ℕ) : FamGood (hfam n) ∧ ∀ p q (h : p + q = n) (A : MF n p) (B : MF n q),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      phi n p q h A B = prevFam n p q h A B + Dc (hfam n) p q h A B := by
  induction n with
  | zero =>
    refine ⟨(famGood_phi 0).coneExt, fun p q h A B hA hB => ?_⟩
    have := Dc_coneExt (famGood_phi 0) (fun p q h => by omega) (fun h A B => by
      have h' : h = rfl := rfl
      subst h'
      simp only [phi, integralStd_zero_mul, sub_self]) p q h hA hB
    simp only [prevFam, zero_add]
    exact this.symm
  | succ n ih =>
    have hgood : FamGood (fun p q h A B => phi (n + 1) p q h A B - cob (hfam n) p q h A B) :=
      (famGood_phi (n + 1)).sub ih.1.cob
    refine ⟨hgood.coneExt, fun p q h A B hA hB => ?_⟩
    have hD : ∀ p q (h : p + q + 1 = n + 1) (A : MF (n + 1) p) (B : MF (n + 1) q),
        ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
          (phi (n + 1) (p + 1) q (by omega) (extDeriv A) B -
              cob (hfam n) (p + 1) q (by omega) (extDeriv A) B) +
            (-1 : ℝ) ^ p * (phi (n + 1) p (q + 1) (by omega) A (extDeriv B) -
              cob (hfam n) p (q + 1) (by omega) A (extDeriv B)) = 0 := by
      intro p q h A B hA hB
      have e1 := Dc_phi (n := n) (by omega) hA hB
      have e2 := Dc_cob (hfam n) p q (by omega) hA hB
      simp only [Dc] at e1 e2
      have e3 : cob (phi n) p q (by omega) A B - cob (Dc (hfam n)) p q (by omega) A B = 0 := by
        simp only [IndexTheory.DeRham.cob, ← Finset.sum_sub_distrib, ← mul_sub]
        rcases n with _ | n
        · refine Finset.sum_eq_zero fun i _ => ?_
          rw [ih.2 p q (by omega) _ _ (contDiff_pb (contDiff_faceMap i) hA)
            (contDiff_pb (contDiff_faceMap i) hB)]
          simp [prevFam]
        · have e4 := cob_cob (hfam n) p q (by omega) A B
          simp only [IndexTheory.DeRham.cob] at e4
          rw [← e4]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ih.2 p q (by omega) _ _ (contDiff_pb (contDiff_faceMap i) hA)
            (contDiff_pb (contDiff_faceMap i) hB)]
          simp only [prevFam, IndexTheory.DeRham.cob, add_sub_cancel_right]
      linear_combination e1 - e2 + e3
    have := Dc_coneExt hgood hD (fun h => by omega) p q h hA hB
    change phi (n + 1) p q h A B = cob (hfam n) p q h A B + Dc (hfam (n + 1)) p q h A B
    rw [show hfam (n + 1) = coneExt _ from rfl, this]
    ring

/-! ### Cut-offs and the interior of the standard simplex -/

/-- A smooth cut-off function equal to `1` near `Δ^n` and supported in a given open
neighbourhood `W` of `Δ^n`. -/
theorem exists_cutoff_stdSimplexAff {n : ℕ} {W : Set (Fin n → ℝ)} (hW : IsOpen W)
    (hΔ : stdSimplexAff n ⊆ W) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ W ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ stdSimplexAff n ⊆ V ∧ Set.EqOn χ 1 V := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_stdSimplexAff n).exists_thickening_subset_open hW hΔ
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (Metric.isOpen_thickening (δ := δ / 2) (E := stdSimplexAff n))
    (Metric.isClosed_cthickening (δ := δ / 4) (E := stdSimplexAff n))
    (Metric.cthickening_subset_thickening' (by positivity) (by linarith) _)
  refine ⟨χ, hχ, ?_, Metric.thickening (δ / 4) (stdSimplexAff n), Metric.isOpen_thickening,
    Metric.self_subset_thickening (by positivity) _, fun x hx => ?_⟩
  · rw [tsupport, hsupp]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_subset_thickening' hδ (by linarith) _).trans hsub)
  · exact (hone x).1 (Metric.thickening_subset_cthickening _ _ hx)

/-- A cut-off of a model form smooth on an open set is globally smooth. -/
theorem contDiff_smul_of_tsupport {n p : ℕ} {W : Set (Fin n → ℝ)} (hW : IsOpen W)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ W) {A : MF n p}
    (hA : ContDiffOn ℝ ∞ A W) : ContDiff ℝ ∞ (fun x => χ x • A x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hχ.contDiffAt.smul (hA.contDiffAt (hW.mem_nhds hx))
  · have h0 : χ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    refine contDiffAt_const (c := (0 : (Fin n → ℝ) [⋀^Fin p]→L[ℝ] ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

theorem nonempty_interior_stdSimplexAff (n : ℕ) : (interior (stdSimplexAff n)).Nonempty := by
  let U : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}
  have hU : IsOpen U := by
    have h1 : IsOpen {x : Fin n → ℝ | ∀ i, 0 < x i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const)
  have hUΔ : U ⊆ stdSimplexAff n := fun x hx =>
    show (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 from ⟨fun i => (hx.1 i).le, hx.2.le⟩
  refine ⟨fun _ => 1 / (2 * (n + 1)), interior_maximal hUΔ hU ⟨fun i => by positivity, ?_⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

theorem stdSimplexAff_subset_closure_interior (n : ℕ) :
    stdSimplexAff n ⊆ closure (interior (stdSimplexAff n)) := by
  rw [(convex_stdSimplexAff n).closure_interior_eq_closure_of_nonempty_interior
    (nonempty_interior_stdSimplexAff n)]
  exact subset_closure

/-! ### Transfer to a manifold -/

local notation "dForm" => DifferentialForm.exteriorDerivative

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothSimplex

variable {n : ℕ}

/-- A chosen cut-off function for a smooth simplex: smooth, supported in the extension domain,
and equal to `1` on an open neighbourhood `σ.cutoffSet` of `Δ^n`. -/
def cutoff (σ : SmoothSimplex I M n) : (Fin n → ℝ) → ℝ :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose

/-- The open neighbourhood of `Δ^n` on which the chosen cut-off is `1`. -/
def cutoffSet (σ : SmoothSimplex I M n) : Set (Fin n → ℝ) :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose

theorem contDiff_cutoff (σ : SmoothSimplex I M n) : ContDiff ℝ ∞ σ.cutoff :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.1

theorem tsupport_cutoff_subset (σ : SmoothSimplex I M n) :
    tsupport σ.cutoff ⊆ σ.extensionDomain :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.1

theorem isOpen_cutoffSet (σ : SmoothSimplex I M n) : IsOpen σ.cutoffSet :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose_spec.1

theorem stdSimplexAff_subset_cutoffSet (σ : SmoothSimplex I M n) :
    stdSimplexAff n ⊆ σ.cutoffSet :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose_spec.2.1

theorem cutoff_eq_one (σ : SmoothSimplex I M n) {x : Fin n → ℝ} (hx : x ∈ σ.cutoffSet) :
    σ.cutoff x = 1 :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose_spec.2.2 hx

end SmoothSimplex

variable [IsManifold I ∞ M]

/-- The cut-off model pullback of a form along a smooth simplex: a globally smooth model form
equal to `pullbackModel α σ.extension` near `Δ^n`. -/
def pbCut {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n) : MF n p :=
  fun x => σ.cutoff x • pullbackModel α σ.extension x

theorem contDiff_pbCut {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n) :
    ContDiff ℝ ∞ (pbCut α σ) :=
  contDiff_smul_of_tsupport σ.isOpen_extensionDomain σ.contDiff_cutoff σ.tsupport_cutoff_subset
    (contDiffOn_pullbackModel α σ.isOpen_extensionDomain σ.contMDiffOn_extension)

theorem pbCut_eq {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n)
    {x : Fin n → ℝ} (hx : x ∈ σ.cutoffSet) : pbCut α σ x = pullbackModel α σ.extension x := by
  simp only [pbCut, σ.cutoff_eq_one hx, one_smul]

theorem pbCut_eqOn {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n) :
    Set.EqOn (pbCut α σ) (pullbackModel α σ.extension) (stdSimplexAff n) :=
  fun _ hx => pbCut_eq α σ (σ.stdSimplexAff_subset_cutoffSet hx)

theorem pbCut_zero {n p : ℕ} (σ : SmoothSimplex I M n) :
    pbCut (0 : DifferentialForm I M p) σ = 0 := by
  funext x
  ext v
  simp [pbCut, pullbackModel]
  exact Or.inr rfl

theorem integralSimplex_eq_pbCut {n : ℕ} (α : DifferentialForm I M n) (σ : SmoothSimplex I M n) :
    integralSimplex α σ = integralStd (pbCut α σ) :=
  integralStd_congr fun _ hx => (pbCut_eqOn α σ hx).symm

/-- Pullback forms along two maps smooth near `Δ^n` and agreeing on `Δ^n` agree on `Δ^n`. -/
theorem pullbackModel_eqOn_stdSimplexAff {n p : ℕ} (α : DifferentialForm I M p)
    {σ₁ σ₂ : (Fin n → ℝ) → M} {W₁ W₂ : Set (Fin n → ℝ)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΔ₁ : stdSimplexAff n ⊆ W₁) (hΔ₂ : stdSimplexAff n ⊆ W₂)
    (h₁ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ σ₁ W₁) (h₂ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ σ₂ W₂)
    (h : ∀ x ∈ stdSimplexAff n, σ₁ x = σ₂ x) :
    Set.EqOn (pullbackModel α σ₁) (pullbackModel α σ₂) (stdSimplexAff n) := by
  refine Set.EqOn.of_subset_closure (s := interior (stdSimplexAff n)) (fun x hx => ?_)
    ((contDiffOn_pullbackModel α hW₁ h₁).continuousOn.mono hΔ₁)
    ((contDiffOn_pullbackModel α hW₂ h₂).continuousOn.mono hΔ₂) interior_subset
    (stdSimplexAff_subset_closure_interior n)
  have hev : σ₁ =ᶠ[nhds x] σ₂ := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact h y (interior_subset hy)
  exact (pullbackModel_eventuallyEq α hev).self_of_nhds

/-- The cut-off pullback along a precomposed simplex `σ ∘ A` is the pullback by `A` of the
cut-off pullback along `σ`, on the standard simplex. -/
theorem pbCut_comp_eqOn {m n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n)
    {A : (Fin m → ℝ) → (Fin n → ℝ)} (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff n)) :
    Set.EqOn (pbCut α (σ.comp A hA hAΔ)) (pb A (pbCut α σ)) (stdSimplexAff m) := by
  intro y hy
  have hW' : IsOpen (A ⁻¹' σ.extensionDomain) :=
    σ.isOpen_extensionDomain.preimage hA.continuous
  have h1 := pullbackModel_eqOn_stdSimplexAff α (σ.comp A hA hAΔ).isOpen_extensionDomain hW'
    (σ.comp A hA hAΔ).stdSimplexAff_subset_extensionDomain
    (fun x hx => σ.stdSimplexAff_subset_extensionDomain (hAΔ hx))
    (σ.comp A hA hAΔ).contMDiffOn_extension
    (σ.contMDiffOn_extension.comp hA.contMDiff.contMDiffOn fun _ hx => hx)
    (fun x hx => ((σ.comp A hA hAΔ).extension_apply ⟨x, hx⟩).trans
      (σ.extension_apply ⟨A x, hAΔ hx⟩).symm) hy
  have hσ : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I σ.extension (A y) :=
    (σ.contMDiffOn_extension.contMDiffAt (σ.isOpen_extensionDomain.mem_nhds
      (σ.stdSimplexAff_subset_extensionDomain (hAΔ hy)))).mdifferentiableAt (by simp)
  rw [pbCut_eqOn α _ hy, h1, pullbackModel_comp_of_mdifferentiableAt α hσ
    ((hA.differentiable (by simp)) y)]
  exact (pb_eqOn hAΔ (pbCut_eqOn α σ) hy).symm

theorem pbCut_face_eqOn {N p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M (N + 1))
    (i : Fin (N + 2)) :
    Set.EqOn (pbCut α (σ.face i)) (pb (faceMap i) (pbCut α σ)) (stdSimplexAff N) :=
  pbCut_comp_eqOn α σ (contDiff_faceMap i) (mapsTo_faceMap i)

theorem pbCut_extDeriv_eqOn [BoundarylessManifold I M] {n p : ℕ} (α : DifferentialForm I M p)
    (σ : SmoothSimplex I M n) :
    Set.EqOn (pbCut (dForm α) σ) (extDeriv (pbCut α σ)) (stdSimplexAff n) := by
  intro x hx
  have hev : pbCut α σ =ᶠ[nhds x] pullbackModel α σ.extension := by
    filter_upwards [σ.isOpen_cutoffSet.mem_nhds (σ.stdSimplexAff_subset_cutoffSet hx)] with y hy
    exact pbCut_eq α σ hy
  rw [hev.extDeriv_eq, extDeriv_pullbackModel_of_contMDiffOn α σ.isOpen_extensionDomain
    σ.contMDiffOn_extension (σ.stdSimplexAff_subset_extensionDomain hx)]
  exact pbCut_eqOn _ σ hx

/-! ### The cochain homotopy on the manifold -/

/-- The wedge product of forms, reindexed to degree `n = p + q`. -/
def wedgeForm {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) : DifferentialForm I M n :=
  DifferentialForm.reindex (finCongr h) (DifferentialForm.wedge α β)

theorem wedgeForm_rfl {p q : ℕ} (α : DifferentialForm I M p) (β : DifferentialForm I M q) :
    wedgeForm rfl α β = DifferentialForm.wedge α β :=
  ContMDiffSection.ext fun _ => by
    ext v
    rfl

theorem pullbackModel_wedgeForm {m n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : (Fin m → ℝ) → M) :
    pullbackModel (wedgeForm h α β) σ = wedgeTo h (pullbackModel α σ) (pullbackModel β σ) := by
  funext y
  ext v
  have hw := DifferentialGeometry.DifferentialForm.wedge_product_compContinuousLinearMap
    (E := E) (E' := Fin m → ℝ) (α (σ y)) (β (σ y)) (mfderiv 𝓘(ℝ, Fin m → ℝ) I σ y)
  exact congrArg (fun F => F (v ∘ finCongr h)) hw

theorem integralSimplex_wedgeForm {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    integralSimplex (wedgeForm h α β) σ = Fop n p q h (pbCut α σ) (pbCut β σ) := by
  unfold integralSimplex
  rw [pullbackModel_wedgeForm]
  exact integralStd_congr (wedgeTo_eqOn h (pbCut_eqOn α σ).symm (pbCut_eqOn β σ).symm)

theorem cupTo_deRhamCochainMap {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    cupTo n h (deRhamCochainMap p α) (deRhamCochainMap q β) σ =
      Gop n p q (pbCut α σ) (pbCut β σ) := by
  rw [cupTo_apply, deRhamCochainMap_apply, deRhamCochainMap_apply, integralSimplex_eq_pbCut,
    integralSimplex_eq_pbCut]
  have e1 : Set.EqOn (pbCut α (σ.sub 0 p (by omega))) (pb (vertexShift 0) (pbCut α σ))
      (stdSimplexAff p) :=
    pbCut_comp_eqOn α σ (contDiff_vertexShift 0) (vertexShift_mapsTo 0 (by omega))
  have e2 : Set.EqOn (pbCut β (σ.sub p q (by omega))) (pb (vertexShift p) (pbCut β σ))
      (stdSimplexAff q) :=
    pbCut_comp_eqOn β σ (contDiff_vertexShift p) (vertexShift_mapsTo p (by omega))
  unfold Gop
  rw [integralStd_congr e1, integralStd_congr e2]

/-- The cochain homotopy `H(α, β)` on the manifold: on an `N`-simplex `σ`, the universal
homotopy `hfam N` applied to the cut-off pullbacks of `α` and `β` along `σ`. -/
def homotopyCochain (N p q : ℕ) (h : p + q = N + 1) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) : SmoothCochain I M N :=
  fun σ => hfam N p q h (pbCut α σ) (pbCut β σ)

theorem homotopyCochain_zero_left (N p q : ℕ) (h : p + q = N + 1)
    (β : DifferentialForm I M q) : homotopyCochain N p q h 0 β = 0 := by
  funext σ
  simp only [homotopyCochain, pbCut_zero, Pi.zero_apply]
  exact (hfam_spec N).1.zero_left h (contDiff_pbCut β σ)

theorem homotopyCochain_zero_right (N p q : ℕ) (h : p + q = N + 1)
    (α : DifferentialForm I M p) : homotopyCochain N p q h α 0 = 0 := by
  funext σ
  simp only [homotopyCochain, pbCut_zero, Pi.zero_apply]
  have e := (hfam_spec N).1.add_right p q h (pbCut α σ) 0 0 (contDiff_pbCut α σ)
    contDiff_const contDiff_const
  rw [add_zero] at e
  linarith

/-- The cup product of integrals as the model functional `φ = F - G`. -/
theorem deRhamCochainMap_wedgeForm_sub_cupTo {n p q : ℕ} (h : p + q = n)
    (α : DifferentialForm I M p) (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    deRhamCochainMap n (wedgeForm h α β) σ -
        cupTo n h (deRhamCochainMap p α) (deRhamCochainMap q β) σ =
      phi n p q h (pbCut α σ) (pbCut β σ) := by
  rw [deRhamCochainMap_apply, integralSimplex_wedgeForm, cupTo_deRhamCochainMap]
  rfl

variable [BoundarylessManifold I M]

/-- The `D`-part of the homotopy formula on the manifold. -/
theorem Dc_hfam_pbCut {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    Dc (hfam n) p q h (pbCut α σ) (pbCut β σ) =
      homotopyCochain n (p + 1) q (by omega) (dForm α) β σ +
        (-1 : ℝ) ^ p * homotopyCochain n p (q + 1) (by omega) α (dForm β) σ := by
  simp only [Dc, homotopyCochain]
  rw [(hfam_spec n).1.congr (p + 1) q _ _ (pbCut (dForm α) σ) _ (pbCut β σ)
      (pbCut_extDeriv_eqOn α σ).symm (fun _ _ => rfl),
    (hfam_spec n).1.congr p (q + 1) _ _ (pbCut α σ) _ (pbCut (dForm β) σ)
      (fun _ _ => rfl) (pbCut_extDeriv_eqOn β σ).symm]

/-- **Homotopy formula** (degree `0`): `I(α ∧ β) - I(α) ∪ I(β) = H(dα, β) + (-1)^p H(α, dβ)`. -/
theorem deRhamCochainMap_wedgeForm_sub_cupTo_zero {p q : ℕ} (h : p + q = 0)
    (α : DifferentialForm I M p) (β : DifferentialForm I M q) :
    deRhamCochainMap 0 (wedgeForm h α β) - cupTo 0 h (deRhamCochainMap p α) (deRhamCochainMap q β) =
      homotopyCochain 0 (p + 1) q (by omega) (dForm α) β +
        (-1 : ℝ) ^ p • homotopyCochain 0 p (q + 1) (by omega) α (dForm β) := by
  funext σ
  rw [Pi.sub_apply, deRhamCochainMap_wedgeForm_sub_cupTo,
    (hfam_spec 0).2 p q h _ _ (contDiff_pbCut α σ) (contDiff_pbCut β σ), Dc_hfam_pbCut]
  simp [prevFam]

/-- **Homotopy formula** (positive degree):
`I(α ∧ β) - I(α) ∪ I(β) = δ H(α, β) + H(dα, β) + (-1)^p H(α, dβ)`. -/
theorem deRhamCochainMap_wedgeForm_sub_cupTo_succ {N p q : ℕ} (h : p + q = N + 1)
    (α : DifferentialForm I M p) (β : DifferentialForm I M q) :
    deRhamCochainMap (N + 1) (wedgeForm h α β) -
        cupTo (N + 1) h (deRhamCochainMap p α) (deRhamCochainMap q β) =
      smoothCoboundary N (homotopyCochain N p q h α β) +
        homotopyCochain (N + 1) (p + 1) q (by omega) (dForm α) β +
        (-1 : ℝ) ^ p • homotopyCochain (N + 1) p (q + 1) (by omega) α (dForm β) := by
  funext σ
  have hs : prevFam (N + 1) p q h (pbCut α σ) (pbCut β σ) =
      smoothCoboundary N (homotopyCochain N p q h α β) σ := by
    rw [smoothCoboundary_apply]
    show (∑ i : Fin (N + 2), (-1 : ℝ) ^ (i : ℕ) *
      hfam N p q h (pb (faceMap i) (pbCut α σ)) (pb (faceMap i) (pbCut β σ))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hfam_spec N).1.congr p q h _ (pbCut α (σ.face i)) _ (pbCut β (σ.face i))
      (pbCut_face_eqOn α σ i).symm (pbCut_face_eqOn β σ i).symm]
    rfl
  rw [Pi.sub_apply, deRhamCochainMap_wedgeForm_sub_cupTo,
    (hfam_spec (N + 1)).2 p q h _ _ (contDiff_pbCut α σ) (contDiff_pbCut β σ), Dc_hfam_pbCut, hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Manifold

/-! ### Multiplicativity of the de Rham homomorphism -/

section Multiplicative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem wedge_zero_left_form {p q : ℕ} (β : DifferentialForm I M q) :
    DifferentialForm.wedge (0 : DifferentialForm I M p) β = 0 := by
  rw [← zero_smul ℝ (0 : DifferentialForm I M p), DifferentialForm.smul_wedge, zero_smul]

theorem wedge_zero_right_form {p q : ℕ} (α : DifferentialForm I M p) :
    DifferentialForm.wedge α (0 : DifferentialForm I M q) = 0 := by
  rw [← zero_smul ℝ (0 : DifferentialForm I M q), DifferentialForm.wedge_smul, zero_smul]

theorem reindex_zero_form {k l : ℕ} (e : Fin k ≃ Fin l) :
    DifferentialForm.reindex e (0 : DifferentialForm I M k) = 0 :=
  ContMDiffSection.ext fun _ => by
    ext v
    rfl

variable [BoundarylessManifold I M]

/-- The wedge product of closed forms is closed. -/
theorem exteriorDerivative_wedge_eq_zero {p q : ℕ} {α : DifferentialForm I M p}
    {β : DifferentialForm I M q} (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0) :
    DifferentialForm.exteriorDerivative (DifferentialForm.wedge α β) = 0 := by
  have e := DifferentialGeometry.DifferentialForm.exteriorDerivative_wedge α β
  rw [hα, hβ, wedge_zero_left_form, wedge_zero_right_form, reindex_zero_form, smul_zero,
    add_zero] at e
  have e' := congrArg (DifferentialForm.reindex (finCongr (Nat.add_assoc p q 1)).symm) e
  rw [DifferentialForm.reindex_symm_reindex, reindex_zero_form] at e'
  exact e'

/-- For closed forms, `I(α ∧ β)` and `I(α) ∪ I(β)` are cohomologous cocycles. -/
theorem smoothCocycleClass_wedgeForm_eq {n p q : ℕ} (h : p + q = n)
    {α : DifferentialForm I M p} {β : DifferentialForm I M q}
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0)
    (x y : (smoothCoboundary (I := I) (M := M) n).ker)
    (hx : (x : SmoothCochain I M n) = deRhamCochainMap n (wedgeForm h α β))
    (hy : (y : SmoothCochain I M n) =
      cupTo n h (deRhamCochainMap p α) (deRhamCochainMap q β)) :
    smoothCocycleClass n x = smoothCocycleClass n y := by
  cases n with
  | zero =>
    congr 1
    apply Subtype.ext
    have e := deRhamCochainMap_wedgeForm_sub_cupTo_zero h α β
    rw [hα, hβ, homotopyCochain_zero_left, homotopyCochain_zero_right, smul_zero,
      add_zero] at e
    rw [hx, hy]
    exact sub_eq_zero.1 e
  | succ N =>
    refine (smoothCocycleClass_eq_iff N x y).2 ⟨homotopyCochain N p q h α β, ?_⟩
    have e := deRhamCochainMap_wedgeForm_sub_cupTo_succ h α β
    rw [hα, hβ, homotopyCochain_zero_left, homotopyCochain_zero_right, smul_zero,
      add_zero, add_zero] at e
    rw [hx, hy]
    exact e.symm

/-- **Multiplicativity of the de Rham homomorphism**: for closed forms `α ∈ Ω^p(M)` and
`β ∈ Ω^q(M)`, the de Rham homomorphism sends the class of `α ∧ β` to the cup product of the
classes of `α` and `β`. -/
theorem deRhamHom_wedge {p q : ℕ} (α : DifferentialForm I M p) (β : DifferentialForm I M q)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0) :
    deRhamHom (p + q) (DifferentialForm.closedFormToDeRham (p + q)
        ⟨DifferentialForm.wedge α β,
          LinearMap.mem_ker.2 (exteriorDerivative_wedge_eq_zero hα hβ)⟩) =
      smoothCohomologyCup p q (p + q) rfl
        (deRhamHom p (DifferentialForm.closedFormToDeRham p ⟨α, LinearMap.mem_ker.2 hα⟩))
        (deRhamHom q (DifferentialForm.closedFormToDeRham q ⟨β, LinearMap.mem_ker.2 hβ⟩)) := by
  rw [deRhamHom_mk _ _ (exteriorDerivative_wedge_eq_zero hα hβ), deRhamHom_mk _ _ hα,
    deRhamHom_mk _ _ hβ, smoothCohomologyCup_smoothCocycleClass]
  exact smoothCocycleClass_wedgeForm_eq rfl hα hβ _ _ (by rw [wedgeForm_rfl]) rfl

end Multiplicative

section TwoTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The case `p = q = 2`: the de Rham homomorphism carries the wedge product of closed
`2`-forms to the cup product `H² × H² → H⁴`. -/
theorem deRhamHom_wedge_two_two (α β : DifferentialForm I M 2)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0) :
    deRhamHom 4 (DifferentialForm.closedFormToDeRham 4
        ⟨DifferentialForm.wedge α β,
          LinearMap.mem_ker.2 (exteriorDerivative_wedge_eq_zero hα hβ)⟩) =
      smoothCohomologyCupTwoTwo (I := I) (M := M)
        (deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨α, LinearMap.mem_ker.2 hα⟩))
        (deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨β, LinearMap.mem_ker.2 hβ⟩)) :=
  deRhamHom_wedge α β hα hβ

end TwoTwo

end IndexTheory.DeRham
