/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.ParamIsometryCInfADM
import RicciFlow.Analysis.Calculus.SolvedFieldCPConvergence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Convergence of the space-time metrics with shift

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4, with a parameter.

`paramIsoADM_tendsto`: if coordinate metrics `a_k → m` and mixed coefficients `t_k → 0` in `C^∞`
on compacta over the open `V ⊆ ℝ × ℝⁿ` (`m` smooth, positive definite), then the space-time
metrics `paramIsoADM a_k t_k` (`ParamIsometryCInfADM.lean`) tend to
`paramIsoADM m 0 = m (q, v, w) + s s'` in `C^∞` on `K × B₁ × B₁` for compacta `K ⊆ V`; they are
eventually smooth near compacta, and `a_k` is eventually positive definite on compacta.

The shift `β_k` with `a_k (q, β_k, ·) = t_k (q, ·)` tends to `0` in `C^∞` on compacta: this is the
generic `SolvedFieldCPConvergenceStatement` (Lane A, `SolvedFieldCPConvergence.lean`), taken here
as a hypothesis. The rest is composition: `paramIsoADM a_k t_k = a_k ∘ Ψ_k + s s'` with
`Ψ_k (q, (s, v), (s', w)) = (q, v + s β_k q, w + s' β_k q)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

section Shift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convergence of a tail of the sequence gives convergence of the sequence. -/
private theorem mapCP_of_shift {K : Set E} {p : ℕ} {f : ℕ → E → F} {g : E → F} (N : ℕ)
    (h : MapCPConvergenceOn K p (fun j => f (j + N)) g) : MapCPConvergenceOn K p f g := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0 + N, fun k hk r hr x hx => ?_⟩
  have h1 : mapDerivNorm r (f (k - N + N)) g x ≤ ε := hk0 (k - N) (by omega) r hr x hx
  rwa [Nat.sub_add_cancel (by omega : N ≤ k)] at h1

/-- Negation preserves convergence to `0`. -/
private theorem mapCInf_neg_zero {U : Set E} {f : ℕ → E → ℝ}
    (h : MapCInfConvergenceOnCompacts U f fun _ => 0) :
    MapCInfConvergenceOnCompacts U (fun k x => -f k x) fun _ => 0 := by
  intro K hK hKU p ε hε
  obtain ⟨k0, hk0⟩ := h K hK hKU p ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have h1 := hk0 k hk r hr x hx
  change ‖iteratedFDeriv ℝ r (fun y => -f k y - 0) x‖ ≤ ε
  have e1 : (fun y => -f k y - (0 : ℝ)) = -(fun y => f k y - 0) := by
    funext y
    simp
  rw [e1, iteratedFDeriv_neg_apply, norm_neg]
  exact h1

end Shift

variable {n : ℕ}

/-- The map `((q, (s, v), (s', w)), β) ↦ (q, v + s β, w + s' β)`. -/
private def thetaMap (n : ℕ) :
    ((ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n])) × 𝔼[n] → ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] := fun y =>
  (y.1.1.1, y.1.1.2, y.1.2.1.2 + y.1.2.1.1 • y.2, y.1.2.2.2 + y.1.2.2.1 • y.2)

private theorem contDiff_thetaMap : ContDiff ℝ ∞ (thetaMap n) := by
  unfold thetaMap
  fun_prop

/-- **Convergence of the space-time metrics with shift**, over the solved-field statement. See
the module docstring. -/
theorem paramIsoADM_tendsto (hsf : Calculus.SolvedFieldCPConvergenceStatement.{0})
    {V : Set (ℝ × 𝔼[n])} {a : ℕ → ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ}
    {m : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ} {ta : ℕ → ℝ × 𝔼[n] × 𝔼[n] → ℝ} (hV : IsOpen V)
    (hm : ∀ x : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n], (x.1, x.2.1) ∈ V → ContDiffAt ℝ ∞ m x)
    (hpos : ∀ q ∈ V, ∀ v : 𝔼[n], v ≠ 0 → 0 < m (q.1, q.2, v, v))
    (haB : ∀ k (q : ℝ × 𝔼[n]), ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, a k (q.1, q.2, v, w) = B v w)
    (htaL : ∀ k (q : ℝ × 𝔼[n]), ∃ L : 𝔼[n] →L[ℝ] ℝ, ∀ v, ta k (q.1, q.2, v) = L v)
    (ha : MapCInfConvergenceOnCompacts {x | (x.1, x.2.1) ∈ V} a m)
    (hta : MapCInfConvergenceOnCompacts {x | (x.1, x.2.1) ∈ V} ta (fun _ => 0))
    (hasm : ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (q.1, q.2, v, w))
    (htasm : ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v,
      ContDiffAt ℝ ∞ (ta k) (q.1, q.2, v)) :
    (∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v : 𝔼[n], v ≠ 0 →
      0 < a k (q.1, q.2, v, v)) ∧
    (∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ X Y,
      ContDiffAt ℝ ∞ (paramIsoADM (a k) (ta k)) (q, X, Y)) ∧
    (∀ K ⊆ V, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p
        (fun k => paramIsoADM (a k) (ta k)) (paramIsoADM m fun _ => 0)) := by
  -- the solved-field statement on a relatively compact open `O`
  have hS : ∀ O : Set (ℝ × 𝔼[n]), IsOpen O → closure O ⊆ V → IsCompact (closure O) →
      ∀ L ⊆ O, IsCompact L → ∀ (p : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop,
        ∃ W : Set (ℝ × 𝔼[n]), IsOpen W ∧ L ⊆ W ∧
          ContDiffOn ℝ ∞ (paramIsoShift (a k) (ta k)) W ∧
          (∀ q ∈ W, ∀ v : 𝔼[n], v ≠ 0 → 0 < a k (q.1, q.2, v, v)) ∧
          ∀ q ∈ L, ∀ r : ℕ, r ≤ p →
            ‖iteratedFDeriv ℝ r (paramIsoShift (a k) (ta k)) q‖ ≤ ε := by
    intro O hO hOV hOc
    have hsub : ∀ x : ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n], (x.1, x.2.1) ∈ O → (x.1, x.2.1) ∈ V :=
      fun x hx => hOV (subset_closure hx)
    have hsub' : ∀ x : ℝ × 𝔼[n] × 𝔼[n], (x.1, x.2.1) ∈ O → (x.1, x.2.1) ∈ V :=
      fun x hx => hOV (subset_closure hx)
    refine hsf (𝔼[n]) O a m (fun k x => -ta k x)
      (fun k => paramIsoShift (a k) (ta k)) hO haB
      (fun k q => by
        obtain ⟨L, hL⟩ := htaL k q
        exact ⟨-L, fun v => by simp [hL]⟩)
      (fun K hK hKU => ha K hK fun x hx => hsub x (hKU hx))
      (fun K hK hKU => mapCInf_neg_zero hta K hK fun x hx => hsub' x (hKU hx))
      (fun x hx => (hm x (hsub x hx)).contDiffWithinAt)
      (fun q hq => hpos q (hOV (subset_closure hq))) ?_
    filter_upwards [hasm _ hOV hOc, htasm _ hOV hOc] with k h1 h2
    refine ⟨fun x hx => (h1 (x.1, x.2.1) (subset_closure hx) x.2.2.1 x.2.2.2).contDiffWithinAt,
      fun x hx => (h2 (x.1, x.2.1) (subset_closure hx) x.2.2).neg.contDiffWithinAt,
      fun q _ hp u => ?_⟩
    rw [neg_neg]
    exact paramIsoShift_spec (haB k q) (htaL k q) (paramIsoForm_invertible (haB k q) hp) u
  -- eventual positivity
  have hP : ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v : 𝔼[n], v ≠ 0 →
      0 < a k (q.1, q.2, v, v) := by
    intro K hKV hK
    obtain ⟨O, hO, hKO, hOV, hOc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
    filter_upwards [hS O hO hOV hOc K hKO hK 0 1 one_pos] with k hk q hq
    obtain ⟨W, -, hKW, -, hWpos, -⟩ := hk
    exact hWpos q (hKW hq)
  refine ⟨hP, ?_, ?_⟩
  · intro K hKV hK
    filter_upwards [hP K hKV hK, hasm K hKV hK, htasm K hKV hK] with k h1 h2 h3 q hq X Y
    exact contDiffAt_paramIsoADM (x := (q, X, Y)) (h2 q hq) (h3 q hq)
      (paramIsoForm_invertible (haB k q) (h1 q hq))
  intro K hKV hK p
  obtain ⟨O, hO, hKO, hOV, hOc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨O₁, hO₁, hKO₁, hO₁O, hO₁c⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  have hO₁V : closure O₁ ⊆ V := hO₁O.trans (subset_closure.trans hOV)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hS O hO hOV hOc _ hO₁O hO₁c 0 1 one_pos).and
    (hasm _ hO₁V hO₁c))
  -- the shifts of the tail
  have hβc : ∀ j, ContDiffOn ℝ ∞ (paramIsoShift (a (j + N)) (ta (j + N))) O₁ := by
    intro j
    obtain ⟨⟨W, -, hW, hWc, -⟩, -⟩ := hN (j + N) (by omega)
    exact hWc.mono (subset_closure.trans hW)
  have hβ : MapCInfConvergenceOnCompacts O₁
      (fun j => paramIsoShift (a (j + N)) (ta (j + N))) fun _ => 0 := by
    intro L hL hLO p' ε hε
    obtain ⟨k0, hk0⟩ := eventually_atTop.1
      (hS O hO hOV hOc L (hLO.trans (subset_closure.trans hO₁O)) hL p' ε hε)
    refine ⟨k0, fun j hj r hr q hq => ?_⟩
    obtain ⟨W, -, -, -, -, hb⟩ := hk0 (j + N) (by omega)
    have e1 : (fun y => paramIsoShift (a (j + N)) (ta (j + N)) y - (fun _ => (0 : 𝔼[n])) y) =
        paramIsoShift (a (j + N)) (ta (j + N)) := by
      funext y
      simp
    simp only [mapDerivNorm]
    rw [e1]
    exact hb q hq r hr
  -- composition
  set Oset : Set ((ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n])) := {x | x.1 ∈ O₁} with hOsetdef
  have hOset : IsOpen Oset := hO₁.preimage continuous_fst
  set Aset : Set (ℝ × 𝔼[n] × 𝔼[n] × 𝔼[n]) := {y | (y.1, y.2.1) ∈ O₁} with hAsetdef
  have hAset : IsOpen Aset := hO₁.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hfst : MapsTo (fun x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) => x.1) Oset O₁ :=
    fun x hx => hx
  have hB1 := hβ.precomp hOset hO₁ contDiffOn_fst hfst hβc contDiffOn_const
  have hβfc : ∀ j, ContDiffOn ℝ ∞
      (fun x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) =>
        paramIsoShift (a (j + N)) (ta (j + N)) x.1) Oset :=
    fun j => (hβc j).comp contDiffOn_fst hfst
  have hpair := mapCInfConvergence_prodMk hOset
    (mapCInfConvergence_const (U := Oset)
      (fun x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) => x)) hB1
    (fun _ => contDiffOn_id) contDiffOn_id hβfc contDiffOn_const
  have hpc : ∀ j, ContDiffOn ℝ ∞ (fun x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) =>
      (x, paramIsoShift (a (j + N)) (ta (j + N)) x.1)) Oset :=
    fun j => contDiffOn_id.prodMk (hβfc j)
  have hΨ := MapCInfConvergenceOnCompacts.comp hOset isOpen_univ hpair
    (mapCInfConvergence_const (U := univ) (thetaMap n)) hpc
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ => contDiff_thetaMap.contDiffOn)
    contDiff_thetaMap.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  have hAsub : ∀ y ∈ Aset, (y.1, y.2.1) ∈ V := fun y hy => hO₁V (subset_closure hy)
  have hA : MapCInfConvergenceOnCompacts Aset (fun j => a (j + N)) m :=
    MapCInfConvergenceOnCompacts.comp_subseq
      (fun L hL hLA => ha L hL fun y hy => hAsub y (hLA hy))
      (φ := fun j => j + N) (strictMono_id.add_const N)
  have hAc : ∀ j, ContDiffOn ℝ ∞ (a (j + N)) Aset := fun j y hy =>
    ((hN (j + N) (by omega)).2 (y.1, y.2.1) (subset_closure hy) y.2.2.1
      y.2.2.2).contDiffWithinAt
  have hAinf : ContDiffOn ℝ ∞ m Aset := fun y hy => (hm y (hAsub y hy)).contDiffWithinAt
  have hcomp := MapCInfConvergenceOnCompacts.comp hOset hAset hΨ hA
    (fun j => contDiff_thetaMap.comp_contDiffOn (hpc j))
    (contDiff_thetaMap.comp_contDiffOn (contDiffOn_id.prodMk contDiffOn_const)) hAc hAinf
    (fun x hx => hx) (fun _ x hx => hx)
  have hKc : IsCompact (K ×ˢ (closedBall (0 : ℝ × 𝔼[n]) 1 ×ˢ closedBall (0 : ℝ × 𝔼[n]) 1)) :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hconv := hcomp _ hKc (fun x hx => hKO₁ hx.1) p
  refine mapCP_of_shift N ?_
  intro ε hε
  obtain ⟨k0, hk0⟩ := hconv ε hε
  refine ⟨k0, fun j hj r hr x hx => ?_⟩
  have h1 := hk0 j hj r hr x hx
  have e1 : (fun y => paramIsoADM (a (j + N)) (ta (j + N)) y - paramIsoADM m (fun _ => 0) y) =
      fun y => a (j + N) (thetaMap n (y, paramIsoShift (a (j + N)) (ta (j + N)) y.1)) -
        m (thetaMap n (y, 0)) := by
    funext y
    simp only [paramIsoADM, paramIsoShift_zero, thetaMap, smul_zero, add_zero]
    ring
  simp only [mapDerivNorm] at h1 ⊢
  rw [e1]
  exact h1

end RicciFlow.Analysis
