/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CommutingFlowAction
import RicciFlow.Analysis.Manifold.TimeDependentFlowSmoothFD

/-! # Commuting complete vector fields generate a smooth action (proof over one child)

This file proves `CommutingFlowActionStatement` over one named child,
`FlowPreservesFieldStatement`: the flow of `X` preserves a field `Y` with `[X, Y] = 0`
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Prop. 9.41 and Thm. 9.42). The rest is
proved here.

* `IsFlowIn.add`: the flow of a field complete in `U` is a one-parameter group on `U`
  (uniqueness of integral curves).
* `IsFlowIn.contMDiffAt`: the global flow is jointly `C^∞` on `U × ℝ`. The set of times `t`
  at which `y ↦ φ y t` is smooth near `x` is clopen, by `exists_smooth_localFlow_fd` and the
  group law (Lee, Thm. 9.12).
* `IsFlowIn.comm`: over the child, the image under `φ^X_t` of an integral curve of `Y` is an
  integral curve of `Y`, so the flows commute.
* `commutingFlowAction`: `Φ x v = φ^{i₁}_{v i₁} (⋯ (φ^{iₙ}_{v iₙ} x))` is the required action.
-/

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

universe u

/-- **The flow of `X` preserves a field `Y` commuting with `X`** (Lee, *Introduction to Smooth
Manifolds*, 2nd ed., Prop. 9.41 and Thm. 9.42). Let `X`, `Y` be smooth vector fields on a
boundaryless Hausdorff manifold, `U` open with `[X, Y] = 0` on `U`, and `φ` a jointly smooth flow
of `X` on `U` that stays in `U`. Then `dφ_t (Y x) = Y (φ_t x)` for `x ∈ U`. Classically,
`d/dt (φ_{-t})_* Y_{φ_t x} = (φ_{-t})_* (L_X Y)_{φ_t x} = (φ_{-t})_* [X, Y]_{φ_t x} = 0`. -/
def FlowPreservesFieldStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (X Y : (x : M) → TangentSpace I x) (U : Set M) (φ : M → ℝ → M),
    IsOpen U →
    ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) →
    ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) →
    (∀ x ∈ U, VectorField.mlieBracket I X Y x = 0) →
    (∀ x ∈ U, φ x 0 = x) →
    (∀ x ∈ U, IsMIntegralCurve (φ x) X) →
    (∀ x ∈ U, ∀ t, φ x t ∈ U) →
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (U ×ˢ univ) →
    ∀ x ∈ U, ∀ t : ℝ, mfderiv I I (fun y => φ y t) x (Y x) = Y (φ x t)

namespace CommutingFlowActionProof

section Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {X : (x : M) → TangentSpace I x} {U : Set M} {φ : M → ℝ → M}

/-- `φ` is a global flow of `X` on `U`: the identity at time `0`, and through each point of `U`
a global integral curve of `X` staying in `U`. -/
structure IsFlowIn (X : (x : M) → TangentSpace I x) (U : Set M) (φ : M → ℝ → M) : Prop where
  zero : ∀ y, φ y 0 = y
  curve : ∀ y ∈ U, IsMIntegralCurve (φ y) X
  mem : ∀ y ∈ U, ∀ t, φ y t ∈ U

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The flow chosen from completeness in `U`, and the identity off `U`. -/
def flowOf (U : Set M) (X : (x : M) → TangentSpace I x) (y : M) : ℝ → M := by
  classical
  exact if h : y ∈ U ∧ ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurve γ X ∧ ∀ t, γ t ∈ U then
    h.2.choose else fun _ => y

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem isFlowIn_flowOf
    (hcomp : ∀ x ∈ U, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X ∧ ∀ t, γ t ∈ U) :
    IsFlowIn X U (flowOf U X) := by
  have key : ∀ y ∈ U, flowOf U X y 0 = y ∧ IsMIntegralCurve (flowOf U X y) X ∧
      ∀ t, flowOf U X y t ∈ U := by
    intro y hy
    unfold flowOf
    split
    next h => exact h.2.choose_spec
    next h => exact absurd ⟨hy, hcomp y hy⟩ h
  refine ⟨fun y => ?_, fun y hy => (key y hy).2.1, fun y hy => (key y hy).2.2⟩
  by_cases hy : y ∈ U
  · exact (key y hy).1
  · unfold flowOf
    split
    next h => exact absurd h.1 hy
    next => rfl

omit [FiniteDimensional ℝ E] in
/-- **Group law.** -/
theorem IsFlowIn.add (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hφ : IsFlowIn X U φ) {y : M} (hy : y ∈ U) (s t : ℝ) : φ (φ y s) t = φ y (s + t) := by
  have h1 := hφ.curve _ (hφ.mem y hy s)
  have h2 : IsMIntegralCurve (φ y ∘ (· + s)) X := (hφ.curve y hy).comp_add s
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp))
    h1 h2 (by simp [hφ.zero])
  simpa [add_comm] using congrFun h t

omit [FiniteDimensional ℝ E] in
/-- A local flow agrees with the global flow. -/
theorem IsFlowIn.eq_local
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hφ : IsFlowIn X U φ) {W : Set M} {ε : ℝ} (hε : 0 < ε) {Φ : M → ℝ → M}
    (hΦ0 : ∀ q ∈ W, Φ q 0 = q)
    (hΦ : ∀ q ∈ W, ∀ t ∈ Ioo (-ε) ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ q) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ q t))))
    {q : M} (hqW : q ∈ W) (hqU : q ∈ U) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    Φ q t = φ q t := by
  have h1 : IsMIntegralCurveOn (Φ q) X (Ioo (-ε) ε) :=
    fun s hs => (hΦ q hqW s hs).hasMFDerivWithinAt
  have h2 := (hφ.curve q hqU).isMIntegralCurveOn (Ioo (-ε) ε)
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    ⟨neg_lt_zero.mpr hε, hε⟩ (hX.of_le (by simp)) h1 h2 (by rw [hΦ0 q hqW, hφ.zero]) ht

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem contMDiffAt_slice {f : M × ℝ → M} {x : M} {t : ℝ}
    (h : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ f (x, t)) :
    ContMDiffAt I I ∞ (fun y => f (y, t)) x :=
  h.comp x (contMDiffAt_id.prodMk contMDiffAt_const)

omit [FiniteDimensional ℝ E] in
/-- **Propagation of smoothness along the flow.** If `y ↦ φ y t₁` is smooth at `x` and a smooth
local flow on `W × (-ε, ε)` contains `φ x t₁`, then `φ` is jointly smooth at `(x, t)` for
`|t - t₁| < ε`. -/
theorem IsFlowIn.contMDiffAt_of_local
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hUo : IsOpen U) (hφ : IsFlowIn X U φ) {W : Set M} (hWo : IsOpen W) {ε : ℝ} (hε : 0 < ε)
    {Φ : M → ℝ → M} (hΦ0 : ∀ q ∈ W, Φ q 0 = q)
    (hΦ : ∀ q ∈ W, ∀ t ∈ Ioo (-ε) ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ q) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ q t))))
    (hΦs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 z.2) (W ×ˢ Ioo (-ε) ε))
    {x : M} (hx : x ∈ U) {t₁ : ℝ} (hs : ContMDiffAt I I ∞ (fun y => φ y t₁) x)
    (hW : φ x t₁ ∈ W) {t : ℝ} (ht : |t - t₁| < ε) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (x, t) := by
  have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s - t₁) :=
    (contDiff_id.sub contDiff_const).contMDiff
  have hg : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : M × ℝ => (φ z.1 t₁, z.2 - t₁)) (x, t) :=
    (hs.comp (x, t) contMDiffAt_fst).prodMk (hsub.contMDiffAt.comp (x, t) contMDiffAt_snd)
  have hmem : (φ x t₁, t - t₁) ∈ W ×ˢ Ioo (-ε) ε := ⟨hW, abs_lt.mp ht⟩
  have hopen : W ×ˢ Ioo (-ε) ε ∈ 𝓝 (φ x t₁, t - t₁) := (hWo.prod isOpen_Ioo).mem_nhds hmem
  have hψ := (hΦs.contMDiffAt hopen).comp (x, t) hg
  refine hψ.congr_of_eventuallyEq ?_
  have hxU : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (x, t) :=
    (hUo.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩
  filter_upwards [hg.continuousAt.preimage_mem_nhds hopen, hxU] with z hz hzU
  change φ z.1 z.2 = Φ (φ z.1 t₁) (z.2 - t₁)
  rw [hφ.eq_local hX hε hΦ0 hΦ hz.1 (hφ.mem _ hzU.1 _) hz.2, hφ.add hX hzU.1]
  congr 1
  ring

/-- **The global flow is jointly smooth on `U × ℝ`** (Lee, Thm. 9.12). -/
theorem IsFlowIn.contMDiffAt
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hUo : IsOpen U) (hφ : IsFlowIn X U φ) {x : M} (hx : x ∈ U) (t : ℝ) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (x, t) := by
  have hloc : ∀ τ : ℝ, ∃ N ∈ 𝓝 τ, ∀ t₁ ∈ N, ContMDiffAt I I ∞ (fun y => φ y t₁) x →
      ∀ t' ∈ N, ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (x, t') := by
    intro τ
    obtain ⟨W, hWo, hpW, ε, hε, Φ, hΦ0, hΦ, hΦs⟩ :=
      exists_smooth_localFlow_fd hUo hX.contMDiffOn (hφ.mem x hx τ)
    have hcont : ContinuousAt (φ x) τ := (hφ.curve x hx).continuous.continuousAt
    refine ⟨φ x ⁻¹' W ∩ Ioo (τ - ε / 2) (τ + ε / 2),
      inter_mem (hcont.preimage_mem_nhds (hWo.mem_nhds hpW))
        (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    rintro t₁ ⟨ht₁W, ht₁⟩ hs t' ⟨-, ht'⟩
    refine hφ.contMDiffAt_of_local hX hUo hWo hε hΦ0 (fun q hq s hs => (hΦ q hq s hs).2) hΦs
      hx hs ht₁W ?_
    rw [abs_lt]
    constructor <;> linarith [ht₁.1, ht₁.2, ht'.1, ht'.2]
  set S := {t₁ : ℝ | ContMDiffAt I I ∞ (fun y => φ y t₁) x} with hSdef
  have hS : S = univ := by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨0, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro τ hτ
      obtain ⟨N, hN, hNs⟩ := hloc τ
      filter_upwards [hN] with t₁ ht₁ hs
      exact hτ (contMDiffAt_slice (hNs t₁ ht₁ hs τ (mem_of_mem_nhds hN)))
    · rw [isOpen_iff_mem_nhds]
      intro τ hτ
      obtain ⟨N, hN, hNs⟩ := hloc τ
      filter_upwards [hN] with t' ht'
      exact contMDiffAt_slice (hNs τ (mem_of_mem_nhds hN) hτ t' ht')
    · change ContMDiffAt I I ∞ (fun y => φ y 0) x
      simp only [hφ.zero]
      exact contMDiffAt_id
  have htS : t ∈ S := hS ▸ mem_univ t
  obtain ⟨N, hN, hNs⟩ := hloc t
  exact hNs t (mem_of_mem_nhds hN) htS t (mem_of_mem_nhds hN)

/-- **Flows of commuting fields commute** (Lee, Thm. 9.44), over the child: `t ↦ φ (ψ x s) t`
is mapped by `φ_t` to an integral curve of `Y`, so it equals `s ↦ ψ (φ x t) s`. -/
theorem IsFlowIn.comm (hchild : FlowPreservesFieldStatement.{u})
    {Y : (x : M) → TangentSpace I x} {ψ : M → ℝ → M}
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)))
    (hUo : IsOpen U) (hbr : ∀ x ∈ U, VectorField.mlieBracket I X Y x = 0)
    (hφ : IsFlowIn X U φ) (hψ : IsFlowIn Y U ψ) {x : M} (hx : x ∈ U) (s t : ℝ) :
    φ (ψ x s) t = ψ (φ x t) s := by
  have hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ z.1 z.2) (U ×ˢ univ) :=
    fun z hz => (hφ.contMDiffAt hX hUo hz.1 z.2).contMDiffWithinAt
  have hpres := hchild E H I M X Y U φ hUo hX hY hbr (fun y _ => hφ.zero y) hφ.curve hφ.mem hsm
  have hc : IsMIntegralCurve (fun s => φ (ψ x s) t) Y := by
    intro s'
    have hy := hψ.mem x hx s'
    have hg : HasMFDerivAt I I (fun y => φ y t) (ψ x s')
        (mfderiv I I (fun y => φ y t) (ψ x s')) :=
      ((contMDiffAt_slice (hφ.contMDiffAt hX hUo hy t)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    refine (hg.comp s' (hψ.curve x hx s')).congr_mfderiv ?_
    ext
    change mfderiv I I (fun y => φ y t) (ψ x s') ((1 : ℝ) • Y (ψ x s')) =
      (1 : ℝ) • Y (φ (ψ x s') t)
    rw [one_smul, one_smul]
    exact hpres _ hy t
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hY.of_le (by simp))
    hc (hψ.curve _ (hφ.mem x hx t)) (by simp [hψ.zero])
  exact congrFun h s

end Flow

section Fold

variable {M : Type u} {ι : Type} (φ : ι → M → ℝ → M)

/-- `foldFlow φ [i₁, …, iₙ] x v = φ i₁ (⋯ (φ iₙ x (v iₙ)) ⋯) (v i₁)`. -/
def foldFlow : List ι → M → (ι → ℝ) → M
  | [], x, _ => x
  | i :: l, x, v => φ i (foldFlow l x v) (v i)

theorem foldFlow_cons (i : ι) (l : List ι) (x : M) (v : ι → ℝ) :
    foldFlow φ (i :: l) x v = φ i (foldFlow φ l x v) (v i) := rfl

variable {φ} {U : Set M}

theorem foldFlow_mem (hφU : ∀ i, ∀ y ∈ U, ∀ t, φ i y t ∈ U) (v : ι → ℝ) :
    ∀ (l : List ι) {y : M}, y ∈ U → foldFlow φ l y v ∈ U
  | [], _, hy => hy
  | i :: l, _, hy => hφU i _ (foldFlow_mem hφU v l hy) _

theorem foldFlow_eq_self (hφ0 : ∀ i y, φ i y 0 = y) {v : ι → ℝ} :
    ∀ {l : List ι}, (∀ j ∈ l, v j = 0) → ∀ y, foldFlow φ l y v = y
  | [], _, _ => rfl
  | j :: l, hv, y => by
    rw [foldFlow_cons, hv j (by simp), hφ0,
      foldFlow_eq_self hφ0 (fun k hk => hv k (by simp [hk])) y]

theorem foldFlow_single (hφ0 : ∀ i y, φ i y 0 = y) {i : ι} :
    ∀ {l : List ι}, l.Nodup → i ∈ l → ∀ {v : ι → ℝ}, (∀ j, j ≠ i → v j = 0) →
      ∀ y, foldFlow φ l y v = φ i y (v i)
  | [], _, hi, _, _, _ => by simp at hi
  | j :: l, hl, hi, v, hv, y => by
    rw [List.nodup_cons] at hl
    rw [foldFlow_cons]
    by_cases hji : j = i
    · subst hji
      rw [foldFlow_eq_self hφ0 (fun k hk => hv k (fun h => hl.1 (h ▸ hk))) y]
    · have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [hv j hji, hφ0, foldFlow_single hφ0 hl.2 hi' hv y]

theorem foldFlow_comm (hφU : ∀ i, ∀ y ∈ U, ∀ t, φ i y t ∈ U)
    (hcomm : ∀ i j, ∀ y ∈ U, ∀ s t, φ i (φ j y s) t = φ j (φ i y t) s)
    (i : ι) (s : ℝ) (w : ι → ℝ) :
    ∀ (l : List ι) {y : M}, y ∈ U → φ i (foldFlow φ l y w) s = foldFlow φ l (φ i y s) w
  | [], _, _ => rfl
  | j :: l, _, hy => by
    rw [foldFlow_cons, foldFlow_cons, hcomm i j _ (foldFlow_mem hφU w l hy),
      foldFlow_comm hφU hcomm i s w l hy]

theorem foldFlow_add (hφU : ∀ i, ∀ y ∈ U, ∀ t, φ i y t ∈ U)
    (hcomm : ∀ i j, ∀ y ∈ U, ∀ s t, φ i (φ j y s) t = φ j (φ i y t) s)
    (hadd : ∀ i, ∀ y ∈ U, ∀ s t, φ i (φ i y s) t = φ i y (s + t)) (v w : ι → ℝ) :
    ∀ (l : List ι) {y : M}, y ∈ U → foldFlow φ l (foldFlow φ l y v) w = foldFlow φ l y (v + w)
  | [], _, _ => rfl
  | i :: l, _, hy => by
    simp only [foldFlow_cons]
    rw [← foldFlow_comm hφU hcomm i (v i) w l (foldFlow_mem hφU v l hy),
      foldFlow_add hφU hcomm hadd v w l hy, hadd i _ (foldFlow_mem hφU _ l hy), Pi.add_apply]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [Fintype ι]

theorem foldFlow_contMDiffAt (hφU : ∀ i, ∀ y ∈ U, ∀ t, φ i y t ∈ U)
    (hsm : ∀ i, ∀ y ∈ U, ∀ t,
      ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ i z.1 z.2) (y, t)) :
    ∀ (l : List ι) {p : M × (ι → ℝ)}, p.1 ∈ U →
      ContMDiffAt (I.prod 𝓘(ℝ, ι → ℝ)) I ∞ (fun q : M × (ι → ℝ) => foldFlow φ l q.1 q.2) p
  | [], _, _ => contMDiffAt_fst
  | i :: l, p, hp => by
    have hin := foldFlow_contMDiffAt hφU hsm l hp
    have hev : ContMDiffAt (I.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : M × (ι → ℝ) => q.2 i) p :=
      (contDiff_apply ℝ ℝ i).contMDiff.contMDiffAt.comp p contMDiffAt_snd
    exact (hsm i _ (foldFlow_mem hφU p.2 l hp) (p.2 i)).comp p (hin.prodMk hev)

end Fold

/-- **Commuting complete fields give a smooth action**, over `FlowPreservesFieldStatement`. -/
theorem commutingFlowAction (hchild : FlowPreservesFieldStatement.{u}) :
    CommutingFlowActionStatement.{u} := by
  intro E _ _ _ H _ I _ M _ _ _ _ ι _ V U hUo hV hbr hcomp
  classical
  set φ : ι → M → ℝ → M := fun i => flowOf U (V i) with hφdef
  have hφ : ∀ i, IsFlowIn (V i) U (φ i) := fun i => isFlowIn_flowOf (hcomp i)
  have hφU : ∀ i, ∀ y ∈ U, ∀ t, φ i y t ∈ U := fun i => (hφ i).mem
  have hφ0 : ∀ i y, φ i y 0 = y := fun i => (hφ i).zero
  have hcomm : ∀ i j, ∀ y ∈ U, ∀ s t, φ i (φ j y s) t = φ j (φ i y t) s :=
    fun i j y hy s t => (hφ i).comm hchild (hV i) (hV j) hUo (hbr i j) (hφ j) hy s t
  have hadd : ∀ i, ∀ y ∈ U, ∀ s t, φ i (φ i y s) t = φ i y (s + t) :=
    fun i y hy s t => (hφ i).add (hV i) hy s t
  have hsm : ∀ i, ∀ y ∈ U, ∀ t,
      ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => φ i z.1 z.2) (y, t) :=
    fun i y hy t => (hφ i).contMDiffAt (hV i) hUo hy t
  set l : List ι := Finset.univ.toList with hldef
  have hl : l.Nodup := Finset.nodup_toList _
  have hli : ∀ i, i ∈ l := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  refine ⟨fun x v => foldFlow φ l x v,
    fun x _ => foldFlow_eq_self hφ0 (fun j _ => Pi.zero_apply j) x,
    fun x hx v => foldFlow_mem hφU v l hx,
    fun x hx v w => foldFlow_add hφU hcomm hadd v w l hx,
    fun p hp => (foldFlow_contMDiffAt hφU hsm l hp.1).contMDiffWithinAt, ?_⟩
  intro x hx v b
  have hmd : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I (foldFlow φ l x) v :=
    ((foldFlow_contMDiffAt hφU hsm l (p := (x, v)) hx).comp v
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have key : ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I (foldFlow φ l x) v
      (fun j => if i = j then (1 : ℝ) else 0) = V i (foldFlow φ l x v) := by
    intro i
    obtain ⟨y, hydef⟩ : ∃ y, foldFlow φ l x v = y := ⟨_, rfl⟩
    have hy : y ∈ U := hydef ▸ foldFlow_mem hφU v l hx
    set e : ι → ℝ := fun j => if i = j then (1 : ℝ) else 0 with hedef
    have hcurve : ∀ s : ℝ, foldFlow φ l x (v + s • e) = φ i y s := by
      intro s
      rw [← foldFlow_add hφU hcomm hadd v (s • e) l hx, hydef,
        foldFlow_single hφ0 hl (hli i) (fun j hj => by simp [hedef, Ne.symm hj]) y]
      simp [hedef]
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) (fun s : ℝ => v + s • e) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight e) := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
      rw [one_smul] at h
      exact hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt
    have hf : HasMFDerivAt 𝓘(ℝ, ι → ℝ) I (foldFlow φ l x) ((fun s : ℝ => v + s • e) 0)
        (mfderiv 𝓘(ℝ, ι → ℝ) I (foldFlow φ l x) v) := by
      rw [show (fun s : ℝ => v + s • e) 0 = v by simp]
      exact hmd.hasMFDerivAt
    have h1 := hf.comp 0 hlin
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (foldFlow φ l x ∘ fun s : ℝ => v + s • e) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V i (φ i y 0))) :=
      ((hφ i).curve y hy 0).congr_of_eventuallyEq_abuse (Eventually.of_forall hcurve)
    have h3 := h1.mfderiv.symm.trans h2.mfderiv
    have h4 : mfderiv 𝓘(ℝ, ι → ℝ) I (foldFlow φ l x) v ((1 : ℝ) • e) =
        (1 : ℝ) • V i (φ i y 0) := congrArg (fun L => L (1 : ℝ)) h3
    rw [one_smul, one_smul, hφ0] at h4
    rw [hydef]
    exact h4
  have hb : b = ∑ i, b i • (fun j => if i = j then (1 : ℝ) else 0) := pi_eq_sum_univ b
  set L : (ι → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ι → ℝ) I (foldFlow φ l x) v with hL
  change L b = ∑ i, b i • V i (foldFlow φ l x v)
  conv_lhs => rw [hb]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (b i • ·) (key i)

/-- The frozen statement at universe `0`, over the child. -/
theorem commutingFlowAction₀ (hchild : FlowPreservesFieldStatement.{0}) :
    CommutingFlowActionStatement.{0} :=
  commutingFlowAction hchild

end CommutingFlowActionProof

end RicciFlow.Analysis.Manifold
