/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathed
import RicciFlow.Analysis.Heat.Evolving.TerminalPotentialCurveBound

/-! # The pole kernel along a static worldline (`DU-K`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4768–4870), the
uniform lower bound of the row pole densities along the worldline of `x_i`.

`limitRowStaticWorldlineKernelLower` proves `LimitRowStaticWorldlineKernelLowerStatement'`.
Write `n = dim`, `N = n²`, `A = N r⁻²`, `τ₁ = -t`:

* the time modulus of `r_Rm` (`curvatureRadius_sq_le_sq_add_time`) moves `r_Rm(zq) > e` from
  `T + t_q` to `r_Rm(zq) > r` at `T + t₁`, as `|t_q - t₁| ≤ η = (e² - r²) / (2(N + 1))`;
* hence `|Rm| ≤ r⁻²`, so `R ≤ A`, at `x` at the times `[T + t, T - s] ⊆ [T + t₁, T + t₁ + r²]`;
* Perelman's Harnack inequality along the constant curve `x` (`terminalPotential_curve_bound`)
  from `τ₀ = s` to `τ₁` and the floor `f(s, x) ≤ ρ⁻¹` give `f(τ₁, x) ≤ ρ⁻¹ + A B / 2`;
* `K = (4πτ₁)^{-n/2} e^{-f} ≥ (4πB)^{-n/2} e^{-(ρ⁻¹ + A B / 2)}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Perelman potential of a positive density, as `-log u - (n/2) log(4πτ)`. -/
theorem lrsduk_perelmanPotential_eq {X : Type*} (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (u : X → ℝ)
    (x : X) (hu : 0 < u x) :
    perelmanPotential n τ u x = -Real.log (u x) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
  have hpi := Real.pi_pos
  have hp := prefactor_pos n hτ
  unfold perelmanPotential
  rw [Real.log_div hu.ne' hp.ne']
  unfold perelmanDensityPrefactor
  rw [Real.rpow_eq_pow, Real.log_rpow (by positivity)]
  ring

/-- **`DU-K`: the pole kernel along a static worldline** (see the module docstring). -/
theorem limitRowStaticWorldlineKernelLower :
    LimitRowStaticWorldlineKernelLowerStatement'.{u} E := by
  intro _ ρ e r B hρ hr hre hB
  set n := Module.finrank ℝ E with hndef
  set N : ℝ := (n : ℝ) ^ 2 with hNdef
  set A : ℝ := N * r⁻¹ ^ 2 with hAdef
  have hN0 : 0 ≤ N := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hpi := Real.pi_pos
  have her : 0 < e ^ 2 - r ^ 2 := by nlinarith
  refine ⟨(4 * Real.pi * B) ^ (-(n : ℝ) / 2) * Real.exp (-(ρ⁻¹ + A / 2 * B)),
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _),
    (e ^ 2 - r ^ 2) / (2 * (N + 1)), by positivity, ?_⟩
  intro Y Zr x zq s t₁ tq t hfl hrad hd hη hst₁ hstq htq0 ht₁t hs0 hts hsr hBt
  have hstart := Zr.start_lt
  have hwin : ∀ τ, Zr.shiftStart ≤ τ → τ ≤ 0 → Zr.T + τ ∈ Zr.D.carrier := fun τ h1 h2 =>
    Zr.window ⟨by rw [LimitRow.shiftStart_eq] at h1; linarith, by linarith⟩
  have ha : Zr.T + t₁ ∈ Zr.D.carrier := hwin t₁ hst₁ (by linarith)
  have hb : Zr.T ∈ Zr.D.carrier := Zr.window ⟨hstart.le, le_rfl⟩
  have hab : Zr.T + t₁ < Zr.T := by linarith
  have hIcc : Icc (Zr.T + t₁) Zr.T ⊆ Zr.D.carrier := Zr.interval.out ha hb
  -- the curvature radius at `zq` at the time `T + t₁`
  have hrad₁ : ENNReal.ofReal r < curvatureRadius Zr.S zq (Zr.T + t₁) := by
    by_contra hcon
    have hle : curvatureRadius Zr.S zq (Zr.T + t₁) ≤ ENNReal.ofReal r := not_lt.1 hcon
    have htr := curvatureRadius_sq_le_sq_add_time Zr.S Zr.isSolutionOn Zr.interval Zr.regular
      ha (hwin tq hstq htq0) zq
    have hgap : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |Zr.T + t₁ - (Zr.T + tq)| ≤
        e ^ 2 - r ^ 2 := by
      have he : |Zr.T + t₁ - (Zr.T + tq)| = |tq - t₁| := by
        rw [abs_sub_comm]; congr 1; ring
      rw [he]
      have h2 : 0 < 2 * (N + 1) := by positivity
      have := (le_div_iff₀ h2).1 hη
      change 2 * (N + 1) * |tq - t₁| ≤ _
      linarith
    have h1 : curvatureRadius Zr.S zq (Zr.T + tq) ^ 2 ≤ ENNReal.ofReal e ^ 2 :=
      calc curvatureRadius Zr.S zq (Zr.T + tq) ^ 2
          ≤ curvatureRadius Zr.S zq (Zr.T + t₁) ^ 2 + ENNReal.ofReal
              (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |Zr.T + t₁ - (Zr.T + tq)|) := htr
        _ ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal (e ^ 2 - r ^ 2) := by
            refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hgap)
            rw [ENNReal.ofReal_pow hr.le]
            exact pow_le_pow_left₀ bot_le hle 2
        _ = ENNReal.ofReal e ^ 2 := by
            rw [← ENNReal.ofReal_add (by positivity) her.le,
              ← ENNReal.ofReal_pow (hr.trans hre).le]
            congr 1
            ring
    exact absurd h1 (not_le.2 (ENNReal.pow_lt_pow_left (by norm_num) hrad))
  have hrc : IsCurvatureRadius Zr.S zq (Zr.T + t₁) r := isCurvatureRadius_of_lt Zr.S hr hrad₁
  -- the kernel data on `[T + t₁, T]`
  have hS : IsSolutionOn Zr.S := Zr.isSolutionOn
  have hK : IsEvolvingHeatKernel Zr.S.base.metric (Zr.T + t₁) Zr.T Zr.K :=
    Zr.kernel _ _ hab hIcc
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn Zr.flow.metric_local_extension hIcc
  have hflow : Ioo (Zr.T + t₁) Zr.T ⊆ Zr.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hIcc)).trans Zr.regular
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hTI : Zr.T ∈ Ioc (Zr.T + t₁) Zr.T := ⟨hab, le_rfl⟩
  -- the scalar curvature at `x` at the times `T - σ`, `σ ∈ [s, -t]`
  have hscal : ∀ σ ∈ Icc s (-t), Zr.S.scalar (Zr.T - σ) x ≤ A := by
    intro σ hσ
    have hm : Zr.T - σ ∈ Zr.D.carrier :=
      hIcc ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hRm : Real.sqrt (normSq0S (Zr.S.base.metric (Zr.T - σ)) x 4
        (Zr.S.base.rm04 (Zr.T - σ) x)) ≤ r⁻¹ ^ 2 := by
      refine hrc.2 (Zr.T - σ) hm ?_ x hd
      rw [abs_le]
      constructor <;> nlinarith [hσ.1, hσ.2]
    have hab' := scalar_abs_le_rm (Zr.S.base.metric (Zr.T - σ)) x
    change |Zr.S.scalar (Zr.T - σ) x| ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 *
      Real.sqrt (normSq0S (Zr.S.base.metric (Zr.T - σ)) x 4
        (Zr.S.base.rm04 (Zr.T - σ) x)) at hab'
    exact (le_abs_self _).trans (hab'.trans (mul_le_mul_of_nonneg_left hRm hN0))
  have hbound : ∀ σ ∈ Icc s (-t), Zr.S.scalar (Zr.T - σ) ((fun _ : ℝ => x) σ) +
      (Zr.S.base.metric (Zr.T - σ)).inner ((fun _ : ℝ => x) σ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => x) σ 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => x) σ 1) ≤ A := by
    intro σ hσ
    simpa [mfderiv_const] using hscal σ hσ
  have hc := terminalPotential_curve_bound Zr.S hS hflow hg hK hEnt hTI (τ₀ := s) (τ₁ := -t)
    hs0 (by linarith) (by linarith) Zr.p (fun _ => x) contMDiff_const hA0 hbound
  have hτ₁ : 0 < -t := by linarith
  set F0 := terminalPotential n Zr.K Zr.p Zr.T s x with hF0def
  set F1 := terminalPotential n Zr.K Zr.p Zr.T (-t) x with hF1def
  have hc' : Real.sqrt (-t) * F1 ≤ Real.sqrt s * F0 + A / 2 * Real.sqrt (-t) * (-t - s) := hc
  -- the floor `f(s, x) ≤ ρ⁻¹`
  have hK0 : 0 < terminalDensity Zr.K Zr.p Zr.T s x :=
    terminalDensity_pos hK le_rfl ⟨hs0, by linarith⟩ Zr.p x
  have hF0 : F0 ≤ ρ⁻¹ := by
    have h := hfl.2
    unfold kernelPotential at h
    rw [show Zr.T - (Zr.T - s) = s by ring] at h
    rw [hF0def]
    unfold terminalPotential
    rw [lrsduk_perelmanPotential_eq n hs0 _ x hK0]
    exact h
  have hF0' : Real.sqrt s * F0 ≤ Real.sqrt (-t) * ρ⁻¹ := by
    rcases le_total F0 0 with h | h
    · calc Real.sqrt s * F0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h
        _ ≤ Real.sqrt (-t) * ρ⁻¹ := by positivity
    · calc Real.sqrt s * F0 ≤ Real.sqrt (-t) * F0 :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) h
        _ ≤ Real.sqrt (-t) * ρ⁻¹ := mul_le_mul_of_nonneg_left hF0 (Real.sqrt_nonneg _)
  -- the potential bound `f(τ₁, x) ≤ ρ⁻¹ + A B / 2`
  have hF1 : F1 ≤ ρ⁻¹ + A / 2 * B := by
    have hm := mul_le_mul_of_nonneg_left (show -t - s ≤ B by linarith)
      (by positivity : 0 ≤ A / 2 * Real.sqrt (-t))
    have h2 : Real.sqrt (-t) * F1 ≤ Real.sqrt (-t) * (ρ⁻¹ + A / 2 * B) := by
      have he : A / 2 * Real.sqrt (-t) * B = Real.sqrt (-t) * (A / 2 * B) := by ring
      nlinarith [hc', hF0', hm, he]
    exact le_of_mul_le_mul_left h2 (Real.sqrt_pos.2 hτ₁)
  -- the kernel value
  have hKeq : Zr.K Zr.p Zr.T x (Zr.T + t) = terminalDensity Zr.K Zr.p Zr.T (-t) x := by
    simp only [terminalDensity, sub_neg_eq_add]
  have he := congrFun (density_potential n (terminalDensity Zr.K Zr.p Zr.T (-t)) hτ₁
    (fun z => terminalDensity_pos hK le_rfl ⟨hτ₁, by linarith⟩ Zr.p z)) x
  change perelmanDensityPrefactor n (-t) * Real.exp (-F1) =
    terminalDensity Zr.K Zr.p Zr.T (-t) x at he
  rw [hKeq, ← he]
  have hpref : (4 * Real.pi * B) ^ (-(n : ℝ) / 2) ≤ perelmanDensityPrefactor n (-t) := by
    have hz : -(n : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    unfold perelmanDensityPrefactor
    rw [Real.rpow_eq_pow]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hz
  have hexp : Real.exp (-(ρ⁻¹ + A / 2 * B)) ≤ Real.exp (-F1) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (prefactor_pos n hτ₁).le

end RicciFlow.Bamler.Structure
