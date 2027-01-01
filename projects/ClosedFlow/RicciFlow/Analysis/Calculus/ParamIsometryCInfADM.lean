/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.IsometryDerivBoundsForms
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Space-time metrics with a shift vector

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4, with a parameter.

Coordinates are `(σ, z) ∈ ℝ × ℝⁿ`. For a coordinate metric `φ (σ, z, v, w)` (bilinear in
`(v, w)`) and mixed coefficients `ψ (σ, z, v)` (linear in `v`), the *shift* `β = paramIsoShift φ ψ`
solves `φ (σ, z, β, w) = ψ (σ, z, w)` where the form is invertible, and the space-time metric
`paramIsoADM φ ψ` on `ℝ × ℝⁿ` is
`((s, v), (s', w)) ↦ φ (σ, z, v + s β, w + s' β) + s s'`
(the ADM form with lapse `1`). The point of this construction (`paramIsoADM_pullback`): if
`f (σ, ·)` is an isometry from `b(σ)` to `a(σ)` and the time law
`t^b (v) = t^a (d_z f v) + a (∂_σ f, d_z f v)` holds, then `(σ, z) ↦ (σ, f (σ, z))` pulls
`paramIsoADM a t^a` back to `paramIsoADM b t^b`. This turns the parametrised isometry problem
into an ordinary isometry problem on `ℝ × ℝⁿ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The standard basis of `ℝⁿ`. -/
abbrev paramIsoBasis (n : ℕ) : Module.Basis (Fin n) ℝ 𝔼[n] :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- The entries `L (e i)` of a linear functional on `ℝⁿ`. -/
def paramIsoFunEntries (n : ℕ) : (𝔼[n] →L[ℝ] ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun L i := L (paramIsoBasis n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A linear functional is determined by its entries. -/
theorem paramIsoFunEntries_injective (n : ℕ) : Function.Injective (paramIsoFunEntries n) := by
  intro L L' h
  have hlin : L.toLinearMap = L'.toLinearMap :=
    (paramIsoBasis n).ext fun i => congrFun h i
  exact DFunLike.ext _ _ fun v => congrArg (fun f : 𝔼[n] →ₗ[ℝ] ℝ => f v) hlin

/-- A continuous left inverse of `paramIsoFunEntries`. -/
def paramIsoFunInv (n : ℕ) : (Fin n → ℝ) →L[ℝ] (𝔼[n] →L[ℝ] ℝ) :=
  (paramIsoFunEntries n).leftInverse.toContinuousLinearMap

/-- `paramIsoFunInv` inverts `paramIsoFunEntries`. -/
theorem paramIsoFunInv_entries (L : 𝔼[n] →L[ℝ] ℝ) :
    paramIsoFunInv n (paramIsoFunEntries n L) = L :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (paramIsoFunEntries_injective n)) L

/-- The bilinear form of a coordinate metric `φ` at `q = (σ, z)`, built from its entries. -/
def paramIsoForm (φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ) (q : ℝ × 𝔼[n]) :
    𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ :=
  formInv (paramIsoBasis n) fun p => φ (q.1, q.2, paramIsoBasis n p.1, paramIsoBasis n p.2)

/-- The linear functional of mixed coefficients `ψ` at `q = (σ, z)`, built from its entries. -/
def paramIsoFun (ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ) (q : ℝ × 𝔼[n]) : 𝔼[n] →L[ℝ] ℝ :=
  paramIsoFunInv n fun i => ψ (q.1, q.2, paramIsoBasis n i)

/-- The shift vector `β` with `φ (q, β, ·) = ψ (q, ·)` (where the form is invertible). -/
def paramIsoShift (φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ) (ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ)
    (q : ℝ × 𝔼[n]) : 𝔼[n] :=
  ContinuousLinearMap.inverse (paramIsoForm φ q) (paramIsoFun ψ q)

/-- **The space-time metric with shift `β` and lapse `1`:**
`(q, (s, v), (s', w)) ↦ φ (q, v + s β q, w + s' β q) + s s'`. -/
def paramIsoADM (φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ) (ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ) :
    (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) → ℝ := fun x =>
  φ (x.1.1, x.1.2, x.2.1.2 + x.2.1.1 • paramIsoShift φ ψ x.1,
    x.2.2.2 + x.2.2.1 • paramIsoShift φ ψ x.1) + x.2.1.1 * x.2.2.1

/-- For `φ (q, ·, ·)` bilinear, `paramIsoForm φ q` is that bilinear form. -/
theorem paramIsoForm_apply {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {q : ℝ × 𝔼[n]}
    (hB : ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, φ (q.1, q.2, v, w) = B v w) (v w : 𝔼[n]) :
    paramIsoForm φ q v w = φ (q.1, q.2, v, w) := by
  obtain ⟨B, hB⟩ := hB
  have he : (fun p : Fin n × Fin n =>
      φ (q.1, q.2, paramIsoBasis n p.1, paramIsoBasis n p.2)) =
      formEntries (paramIsoBasis n) B := by
    funext p
    exact hB _ _
  rw [paramIsoForm, he, formInv_formEntries, hB]

/-- For `ψ (q, ·)` linear, `paramIsoFun ψ q` is that functional. -/
theorem paramIsoFun_apply {ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ} {q : ℝ × 𝔼[n]}
    (hL : ∃ L : 𝔼[n] →L[ℝ] ℝ, ∀ v, ψ (q.1, q.2, v) = L v) (v : 𝔼[n]) :
    paramIsoFun ψ q v = ψ (q.1, q.2, v) := by
  obtain ⟨L, hL⟩ := hL
  have he : (fun i : Fin n => ψ (q.1, q.2, paramIsoBasis n i)) = paramIsoFunEntries n L := by
    funext i
    exact hL _
  rw [paramIsoFun, he, paramIsoFunInv_entries, hL]

/-- The form of a zero coordinate metric is zero. -/
theorem paramIsoFun_zero (q : ℝ × 𝔼[n]) :
    paramIsoFun (fun _ : ℝ × 𝔼[n] × 𝔼[n] => (0 : ℝ)) q = 0 := by
  rw [paramIsoFun]
  exact map_zero (paramIsoFunInv n)

/-- With zero mixed coefficients the shift vanishes. -/
theorem paramIsoShift_zero (φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ) (q : ℝ × 𝔼[n]) :
    paramIsoShift φ (fun _ => 0) q = 0 := by
  rw [paramIsoShift, paramIsoFun_zero, map_zero]

/-- With zero mixed coefficients the space-time metric is `φ (q, v, w) + s s'`. -/
theorem paramIsoADM_zero (φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n])) :
    paramIsoADM φ (fun _ => 0) x = φ (x.1.1, x.1.2, x.2.1.2, x.2.2.2) + x.2.1.1 * x.2.2.1 := by
  simp only [paramIsoADM, paramIsoShift_zero, smul_zero, add_zero]

/-- **The shift solves its equation:** if `φ (q, ·, ·)` is bilinear with invertible form and
`ψ (q, ·)` is linear, then `φ (q, β q, w) = ψ (q, w)`. -/
theorem paramIsoShift_spec {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ}
    {q : ℝ × 𝔼[n]}
    (hB : ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, φ (q.1, q.2, v, w) = B v w)
    (hL : ∃ L : 𝔼[n] →L[ℝ] ℝ, ∀ v, ψ (q.1, q.2, v) = L v)
    (hinv : ∃ e : 𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ), (e : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) = paramIsoForm φ q)
    (w : 𝔼[n]) : φ (q.1, q.2, paramIsoShift φ ψ q, w) = ψ (q.1, q.2, w) := by
  obtain ⟨e, he⟩ := hinv
  have h1 : paramIsoForm φ q (paramIsoShift φ ψ q) = paramIsoFun ψ q := by
    rw [paramIsoShift, ← he, inverse_equiv]
    simp
  rw [← paramIsoForm_apply hB, h1, paramIsoFun_apply hL]

/-- An injective form of a coordinate metric is invertible: if `φ (q, v, ·) = 0` forces
`v = 0`, then `paramIsoForm φ q` is a continuous linear isomorphism `ℝⁿ ≃L (ℝⁿ)*`. -/
theorem paramIsoForm_invertible {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {q : ℝ × 𝔼[n]}
    (hB : ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, φ (q.1, q.2, v, w) = B v w)
    (hpos : ∀ v : 𝔼[n], v ≠ 0 → 0 < φ (q.1, q.2, v, v)) :
    ∃ e : 𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ), (e : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) = paramIsoForm φ q :=
  exists_equiv_of_pos fun v hv => by
    rw [paramIsoForm_apply hB]
    exact hpos v hv

/-- `paramIsoForm φ` is smooth at `q` where `φ` is smooth at every `(q, v, w)`. -/
theorem contDiffAt_paramIsoForm {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {q : ℝ × 𝔼[n]}
    {k : WithTop ℕ∞} (h : ∀ v w, ContDiffAt ℝ k φ (q.1, q.2, v, w)) :
    ContDiffAt ℝ k (paramIsoForm φ) q := by
  have he : ContDiffAt ℝ k (fun q' : ℝ × 𝔼[n] => fun p : Fin n × Fin n =>
      φ (q'.1, q'.2, paramIsoBasis n p.1, paramIsoBasis n p.2)) q :=
    contDiffAt_pi.2 fun p => (h (paramIsoBasis n p.1) (paramIsoBasis n p.2)).comp q
      (f := fun q' : ℝ × 𝔼[n] => (q'.1, q'.2, paramIsoBasis n p.1, paramIsoBasis n p.2))
      (by fun_prop)
  exact (formInv (paramIsoBasis n)).contDiff.contDiffAt.comp q he

/-- `paramIsoFun ψ` is smooth at `q` where `ψ` is smooth at every `(q, v)`. -/
theorem contDiffAt_paramIsoFun {ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ} {q : ℝ × 𝔼[n]} {k : WithTop ℕ∞}
    (h : ∀ v, ContDiffAt ℝ k ψ (q.1, q.2, v)) : ContDiffAt ℝ k (paramIsoFun ψ) q := by
  have he : ContDiffAt ℝ k (fun q' : ℝ × 𝔼[n] => fun i : Fin n =>
      ψ (q'.1, q'.2, paramIsoBasis n i)) q :=
    contDiffAt_pi.2 fun i => (h (paramIsoBasis n i)).comp q
      (f := fun q' : ℝ × 𝔼[n] => (q'.1, q'.2, paramIsoBasis n i)) (by fun_prop)
  exact (paramIsoFunInv n).contDiff.contDiffAt.comp q he

/-- The shift is smooth where the data are smooth and the form is invertible. -/
theorem contDiffAt_paramIsoShift {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ}
    {q : ℝ × 𝔼[n]} (hφ : ∀ v w, ContDiffAt ℝ ∞ φ (q.1, q.2, v, w))
    (hψ : ∀ v, ContDiffAt ℝ ∞ ψ (q.1, q.2, v))
    (hinv : ∃ e : 𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ), (e : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) = paramIsoForm φ q) :
    ContDiffAt ℝ ∞ (paramIsoShift φ ψ) q := by
  obtain ⟨e, he⟩ := hinv
  have hI : ContDiffAt ℝ ∞ (fun q' => ContinuousLinearMap.inverse (paramIsoForm φ q')) q :=
    by
      have h0 := contDiffAt_map_inverse (n := ∞) e
      rw [he] at h0
      exact h0.comp q (contDiffAt_paramIsoForm hφ)
  exact hI.clm_apply (contDiffAt_paramIsoFun hψ)

/-- The space-time metric is smooth at `x = (q, X, Y)` where `φ` is smooth at every
`(q, v, w)`, `ψ` at every `(q, v)`, and the form is invertible at `q`. -/
theorem contDiffAt_paramIsoADM {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ}
    {x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n])}
    (hφ : ∀ v w, ContDiffAt ℝ ∞ φ (x.1.1, x.1.2, v, w))
    (hψ : ∀ v, ContDiffAt ℝ ∞ ψ (x.1.1, x.1.2, v))
    (hinv : ∃ e : 𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ),
      (e : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) = paramIsoForm φ x.1) :
    ContDiffAt ℝ ∞ (paramIsoADM φ ψ) x := by
  have hβ : ContDiffAt ℝ ∞ (fun y : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) =>
      paramIsoShift φ ψ y.1) x :=
    (contDiffAt_paramIsoShift hφ hψ hinv).comp x contDiffAt_fst
  have hin : ContDiffAt ℝ ∞ (fun y : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) =>
      (y.1.1, y.1.2, y.2.1.2 + y.2.1.1 • paramIsoShift φ ψ y.1,
        y.2.2.2 + y.2.2.1 • paramIsoShift φ ψ y.1)) x := by
    refine (contDiffAt_fst.fst).prodMk ((contDiffAt_fst.snd).prodMk
      ((contDiffAt_snd.fst.snd.add (contDiffAt_snd.fst.fst.smul hβ)).prodMk
      (contDiffAt_snd.snd.snd.add (contDiffAt_snd.snd.fst.smul hβ))))
  have hφx := hφ (x.2.1.2 + x.2.1.1 • paramIsoShift φ ψ x.1)
    (x.2.2.2 + x.2.2.1 • paramIsoShift φ ψ x.1)
  exact (hφx.comp x hin).add (contDiffAt_snd.fst.fst.mul contDiffAt_snd.snd.fst)

/-- The space-time metric is bilinear in its two vector slots where `φ` is. -/
theorem paramIsoADM_bilinear {φ : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} (ψ : ℝ × 𝔼[n] × 𝔼[n] → ℝ)
    {q : ℝ × 𝔼[n]}
    (hB : ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, φ (q.1, q.2, v, w) = B v w) :
    ∃ B : (ℝ × 𝔼[n]) →L[ℝ] (ℝ × 𝔼[n]) →L[ℝ] ℝ,
      ∀ X Y, paramIsoADM φ ψ (q, X, Y) = B X Y := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨β, hβ⟩ : ∃ β', paramIsoShift φ ψ q = β' := ⟨_, rfl⟩
  let L : (ℝ × 𝔼[n]) →L[ℝ] 𝔼[n] :=
    ContinuousLinearMap.snd ℝ ℝ 𝔼[n] + (ContinuousLinearMap.fst ℝ ℝ 𝔼[n]).smulRight β
  refine ⟨B.bilinearComp L L + (ContinuousLinearMap.fst ℝ ℝ 𝔼[n]).smulRight
    (ContinuousLinearMap.fst ℝ ℝ 𝔼[n]), fun X Y => ?_⟩
  simp [paramIsoADM, hβ, hB, L, smul_eq_mul]

/-- **The pullback identity.** Let `y = (σ, f)` and `x = (σ, z)`. Suppose `φ_a (y, ·, ·)` and
`φ_b (x, ·, ·)` are bilinear with invertible forms, `ψ_a (y, ·)`, `ψ_b (x, ·)` linear, and
`G : ℝⁿ → ℝⁿ`, `P ∈ ℝⁿ` satisfy the isometry equation `φ_b (x, v, w) = φ_a (y, G v, G w)` and
the time law `ψ_b (x, v) = ψ_a (y, G v) + φ_a (y, P, G v)`. Then for all `X = (s, v)`,
`Y = (s', w)`, `paramIsoADM φ_b ψ_b (x, X, Y) = paramIsoADM φ_a ψ_a (y, X', Y')` with
`X' = (s, s P + G v)`, `Y' = (s', s' P + G w)`: the map `(σ, z) ↦ (σ, f)` with differential
`(s, v) ↦ (s, s P + G v)` is an isometry of the space-time metrics. -/
theorem paramIsoADM_pullback {φa φb : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ}
    {ψa ψb : ℝ × 𝔼[n] × 𝔼[n] → ℝ} {x y : ℝ × 𝔼[n]}
    (haB : ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, φa (y.1, y.2, v, w) = B v w)
    (hbB : ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, φb (x.1, x.2, v, w) = B v w)
    (haL : ∃ L : 𝔼[n] →L[ℝ] ℝ, ∀ v, ψa (y.1, y.2, v) = L v)
    (hbL : ∃ L : 𝔼[n] →L[ℝ] ℝ, ∀ v, ψb (x.1, x.2, v) = L v)
    (hainv : ∃ e : 𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ),
      (e : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) = paramIsoForm φa y)
    (hbinv : ∃ e : 𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ),
      (e : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) = paramIsoForm φb x)
    (G : 𝔼[n] →L[ℝ] 𝔼[n]) (P : 𝔼[n])
    (hiso : ∀ v w, φb (x.1, x.2, v, w) = φa (y.1, y.2, G v, G w))
    (htime : ∀ v, ψb (x.1, x.2, v) = ψa (y.1, y.2, G v) + φa (y.1, y.2, P, G v))
    (X Y : ℝ × 𝔼[n]) :
    paramIsoADM φb ψb (x, X, Y) =
      paramIsoADM φa ψa (y, (X.1, X.1 • P + G X.2), (Y.1, Y.1 • P + G Y.2)) := by
  obtain ⟨A, hA⟩ := haB
  obtain ⟨B, hB⟩ := hbB
  have hsa : ∀ w, A (paramIsoShift φa ψa y) w = ψa (y.1, y.2, w) := fun w => by
    rw [← hA]
    exact paramIsoShift_spec ⟨A, hA⟩ haL hainv w
  have hsb : ∀ w, B (paramIsoShift φb ψb x) w = ψb (x.1, x.2, w) := fun w => by
    rw [← hB]
    exact paramIsoShift_spec ⟨B, hB⟩ hbL hbinv w
  obtain ⟨βa, hβa⟩ : ∃ β, paramIsoShift φa ψa y = β := ⟨_, rfl⟩
  obtain ⟨βb, hβb⟩ : ∃ β, paramIsoShift φb ψb x = β := ⟨_, rfl⟩
  rw [hβa] at hsa
  rw [hβb] at hsb
  have hiso' : ∀ v w, B v w = A (G v) (G w) := fun v w => by rw [← hA, ← hB, hiso]
  -- `G` is injective, hence surjective
  have hGinj : Function.Injective G := by
    obtain ⟨e, he⟩ := hbinv
    intro v₁ v₂ hv
    apply e.injective
    ext w
    have h1 : ∀ v, e v w = A (G v) (G w) := fun v => by
      rw [← hiso', ← hB, ← paramIsoForm_apply ⟨B, hB⟩]
      exact congrArg (fun L : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ => L v w) he
    rw [h1, h1, hv]
  have hGsurj : Function.Surjective G := LinearMap.injective_iff_surjective.mp hGinj
  -- the key identity `G βb = P + βa`
  have hkey : G βb = P + βa := by
    obtain ⟨e, he⟩ := hainv
    have hform : ∀ u, paramIsoForm φa y u = A u := fun u => by
      ext w
      rw [paramIsoForm_apply ⟨A, hA⟩, hA]
    have hzero : e (G βb - (P + βa)) = 0 := by
      have hcoe : ∀ u, e u = A u := fun u => by
        rw [← hform]
        exact congrArg (fun L : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ => L u) he
      rw [hcoe]
      ext q
      obtain ⟨w, rfl⟩ := hGsurj q
      have h1 := hsb w
      have h2 := htime w
      rw [hA] at h2
      rw [hiso'] at h1
      simp only [map_sub, map_add, sub_apply, add_apply, zero_apply, hsa]
      linarith
    have := e.injective (hzero.trans (map_zero e).symm)
    exact sub_eq_zero.mp this
  have hv : ∀ (s : ℝ) (v : 𝔼[n]), s • P + G v + s • βa = G (v + s • βb) := fun s v => by
    rw [map_add, map_smul, hkey, smul_add]
    abel
  simp only [paramIsoADM, hβa, hβb]
  rw [hv, hv, hA, hB, ← hiso']

end RicciFlow.Analysis
