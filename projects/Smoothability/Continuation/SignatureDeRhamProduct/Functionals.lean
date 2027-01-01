import Continuation.SignatureDeRhamProduct.Model

/-! Stokes and the cup boundary applied to the two different simplex integrals. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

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

end IndexTheory.DeRham
