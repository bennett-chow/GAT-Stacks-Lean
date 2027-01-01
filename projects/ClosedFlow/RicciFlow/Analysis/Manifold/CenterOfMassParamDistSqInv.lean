/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqExp
import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

/-! # M3: the uniform inverse function theorem

`seqExpInverse` proves `SeqExpInverseStatement`. With parameters `z = (s, y, p)` and unknown
`w`, the equations are `F k (z, w) = Exp k (s, p, w) - y` and `FInf (z, w) = Expinf (s, p, w) - y`.
At `z₀ = (s₀, x₀, x₀)` the root is `w = 0` with `∂_w FInf = id`, so `exists_rootTube` gives a
compact root tube of the limit equation, and `CompactRootTube.exists_cInf_tail` gives the roots
`V k` of `F k`, `C^∞` and converging in `C^∞` to the limit branch `Vinf`. The tube keeps `V k`
inside the domain, so `‖V k‖ < ρ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

theorem isOpen_expBox {E : Type*} [NormedAddCommGroup E] (q₀ : ℝ × E) (ρ : ℝ) :
    IsOpen (expBox q₀ ρ) :=
  Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)

/-- **M3 holds.** -/
theorem seqExpInverse : SeqExpInverseStatement := by
  intro E _ _ _ q₀ ρ hρ Exp Expinf hEs hEi hconv hE0
  set ψ : (ℝ × E × E) × E → ℝ × E × E := fun u => (u.1.1, u.1.2.2, u.2) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  set D : Set ((ℝ × E × E) × E) := ψ ⁻¹' expBox q₀ ρ with hDdef
  have hDo : IsOpen D := (isOpen_expBox q₀ ρ).preimage hψ.continuous
  have hy : ContDiff ℝ ∞ fun u : (ℝ × E × E) × E => u.1.2.1 := by fun_prop
  set FInf : (ℝ × E × E) × E → E := fun u => Expinf (ψ u) - u.1.2.1 with hFInfdef
  set F : ℕ → (ℝ × E × E) × E → E := fun k u => Exp k (ψ u) - u.1.2.1 with hFdef
  have hFInf : ContDiffOn ℝ ∞ FInf D :=
    (hEi.comp hψ.contDiffOn fun _ hu => hu).sub hy.contDiffOn
  set z₀ : ℝ × E × E := (q₀.1, q₀.2, q₀.2) with hz₀def
  have hz₀D : ((z₀, (0 : E)) : (ℝ × E × E) × E) ∈ D :=
    ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  have hgraph : MapsTo (fun p => (p, (0 : E))) ({z₀} : Set (ℝ × E × E)) D := by
    rintro p rfl
    exact hz₀D
  have hroot : ∀ p ∈ ({z₀} : Set (ℝ × E × E)), FInf (p, 0) = 0 := by
    rintro p rfl
    simp only [hFInfdef, hψdef, hz₀def]
    rw [(hE0 q₀.1 (Metric.mem_ball_self hρ) q₀.2 (Metric.mem_ball_self hρ)).1, sub_self]
  have hinv : ∀ p ∈ ({z₀} : Set (ℝ × E × E)),
      (partialFDeriv₂ FInf p (0 : E)).IsInvertible := by
    rintro p rfl
    have hdiff : DifferentiableAt ℝ FInf (z₀, 0) :=
      (hFInf.contDiffAt (hDo.mem_nhds hz₀D)).differentiableAt (by simp)
    have hw : DifferentiableAt ℝ (fun w : E => Expinf (q₀.1, q₀.2, w)) 0 := by
      have h1 : ContDiffAt ℝ ∞ Expinf (q₀.1, q₀.2, 0) :=
        hEi.contDiffAt ((isOpen_expBox q₀ ρ).mem_nhds hz₀D)
      exact (h1.comp (0 : E) (by fun_prop : ContDiffAt ℝ ∞
        (fun w : E => ((q₀.1, q₀.2, w) : ℝ × E × E)) 0)).differentiableAt (by simp)
    have hL : HasFDerivAt (fun w => FInf (z₀, w)) (ContinuousLinearMap.id ℝ E) 0 := by
      have h2 := hw.hasFDerivAt.sub_const q₀.2
      rw [(hE0 q₀.1 (Metric.mem_ball_self hρ) q₀.2 (Metric.mem_ball_self hρ)).2] at h2
      exact h2
    rw [partialFDeriv₂_eq hdiff hL]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨W₀, PhiInf, -, ⟨T⟩⟩ := exists_rootTube hDo isCompact_singleton hFInf
    continuousOn_const hgraph hroot hinv
  -- the equations converge
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hEs
  set Exp' : ℕ → ℝ × E × E → E := fun k => if N₀ ≤ k then Exp k else Expinf with hExp'def
  have hExp'c : ∀ k, ContDiffOn ℝ ∞ (Exp' k) (expBox q₀ ρ) := by
    intro k
    by_cases hk : N₀ ≤ k
    · simp only [hExp'def, hk, ↓reduceIte]; exact hN₀ k hk
    · simp only [hExp'def, hk, ↓reduceIte]; exact hEi
  have hconv' : MapCInfConvergenceOnCompacts (expBox q₀ ρ) Exp' Expinf :=
    hconv.congr_eventually (isOpen_expBox q₀ ρ)
      (eventually_atTop.2 ⟨N₀, fun k hk q _ => by simp only [hExp'def, hk, ↓reduceIte]⟩)
      (fun _ _ => rfl)
  have hpre := hconv'.precomp hDo (isOpen_expBox q₀ ρ) hψ.contDiffOn (fun _ hu => hu) hExp'c hEi
  have hFconv : MapCInfConvergenceOnCompacts D F FInf := by
    have h3 : MapCInfConvergenceOnCompacts D (fun k u => Exp' k (ψ u) - u.1.2.1) FInf := by
      intro K hK hKD p ε hε
      obtain ⟨k0, hk0⟩ := hpre K hK hKD p ε hε
      refine ⟨k0, fun k hk r hr x hx => ?_⟩
      have h := hk0 k hk r hr x hx
      simpa only [mapDerivNorm, hFInfdef, sub_sub_sub_cancel_right] using h
    refine h3.congr_eventually hDo ?_ (fun _ _ => rfl)
    exact eventually_atTop.2 ⟨N₀, fun k hk u _ => by simp only [hFdef, hExp'def, hk,
      ↓reduceIte]⟩
  have hF_cd : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) D := by
    filter_upwards [hEs] with k hk
    exact (hk.comp hψ.contDiffOn fun _ hu => hu).sub hy.contDiffOn
  obtain ⟨N, Phi, hPhi, hPhiC, hspec, -⟩ := T.exists_cInf_tail hF_cd hFconv
  -- the box
  have hz₀T : z₀ ∈ T.parameterDomain := T.K_subset_parameterDomain rfl
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 T.isOpen_parameterDomain z₀ hz₀T
  set r := min ε ρ with hrdef
  have hr : 0 < r := lt_min hε hρ
  have hsub : distBox q₀ r ⊆ T.parameterDomain := by
    rintro ⟨s, y, p⟩ ⟨hs, hy', hp⟩
    apply hεT
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hs (min_le_left _ _))
      (max_lt (lt_of_lt_of_le hy' (min_le_left _ _)) (lt_of_lt_of_le hp (min_le_left _ _)))
  have hsubc : distBox q₀ r ⊆ closure T.parameterDomain := hsub.trans subset_closure
  refine ⟨r, hr, min_le_right _ _, Phi, PhiInf,
    Eventually.of_forall fun k => (hPhiC k).mono hsub,
    T.limit_branch_smooth.mono (hsubc.trans T.closure_parameterDomain_subset),
    fun K hK hKV => hPhi K hK (hKV.trans hsub), ?_, ?_⟩
  · refine eventually_atTop.2 ⟨N, fun k hk z hz => ?_⟩
    obtain ⟨hd, hF0, -⟩ := hspec k hk z (hsubc hz)
    have hmem : (z, Phi k z) ∈ D := T.tube_subset z (hsubc hz)
      (Metric.mem_closedBall.2 (hd.le.trans (half_le_self T.rho_pos.le)))
    refine ⟨mem_ball_zero_iff.1 hmem.2.2, ?_⟩
    exact sub_eq_zero.1 hF0
  · intro z hz
    have hmem : (z, PhiInf z) ∈ D := T.tube_subset z (hsubc hz)
      (Metric.mem_closedBall_self T.rho_pos.le)
    exact ⟨mem_ball_zero_iff.1 hmem.2.2, sub_eq_zero.1 (T.limit_root z (hsubc hz))⟩

end RicciFlow.Analysis.Manifold
